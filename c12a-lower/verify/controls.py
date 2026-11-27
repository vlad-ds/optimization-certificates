"""Negative controls: each mutated certificate must be REJECTED by both verifiers.
Usage: python controls.py CERT.json PYTHON_WITH_FLINT_AND_MPMATH
Exit 0 iff the genuine certificate passes both verifiers and every mutation fails both."""
import json, os, subprocess, sys, tempfile, copy
from fractions import Fraction

here = os.path.dirname(os.path.abspath(__file__))
cert_path, py = sys.argv[1], sys.argv[2]
base = json.load(open(cert_path))
verifiers = [os.path.join(here, "verify_flint.py"), os.path.join(here, "verify_mpmath.py")]


def first_cell(c, kind):
    return next(i for i, x in enumerate(c["cells"]) if x[2] == kind)


def m_claim_above_certified(c):
    c["claim"] = "643017/1000000"            # above the certified 0.6430164721..


def m_claim_above_true_value(c):
    c["claim"] = "6431/10000"                # above the true B(lambda) = 0.64301655..


def m_cell_bound_too_small(c):
    i = first_cell(c, "L11") + 37             # a listed bound below the true cell integral
    c["cells"][i][3] = str(Fraction(c["cells"][i][3]) * Fraction(99, 100))


def m_wrong_poisson_case(c):
    i = first_cell(c, "L11")                  # drop the Poisson weight of the 2nd point: case 11 -> 10
    c["cells"][i][2] = "L10"


def m_all_cases_dropped(c):
    for x in c["cells"]:                      # 'dual infeasible': pretend r2 is always at the far point
        x[2] = {"L10": "L00", "L11": "L00", "L01": "L00"}.get(x[2], x[2])


def m_missing_tail(c):
    c["cells"] = c["cells"][:-20]             # sigma near 1 not covered


def m_gap(c):
    del c["cells"][len(c["cells"]) // 2]


def m_straddle(c):
    i = first_cell(c, "L11")                  # merge the cell before the breakpoint 1-lambda with the next
    prev, cur = c["cells"][i - 1], c["cells"][i]
    c["cells"][i - 1:i + 1] = [[prev[0], cur[1], "L11", str(Fraction(prev[3]) + Fraction(cur[3]))]]


def m_lambda_changed(c):
    c["lambda"] = "14/25"                     # cells/bounds were made for another lambda


def m_lambda_out_of_range(c):
    c["lambda"] = "1"


controls = [m_claim_above_certified, m_claim_above_true_value, m_cell_bound_too_small,
            m_wrong_poisson_case, m_all_cases_dropped, m_missing_tail, m_gap, m_straddle,
            m_lambda_changed, m_lambda_out_of_range]


def run(path):
    res = []
    for v in verifiers:
        r = subprocess.run([py, "-I", v, path], capture_output=True, text=True)
        last = (r.stdout.strip().splitlines() or [""])[-1] or r.stderr.strip().splitlines()[-1]
        res.append((r.returncode, last))
    return res


ok = True
genuine = run(cert_path)
print("genuine:", genuine)
ok &= all(rc == 0 for rc, _ in genuine)
with tempfile.TemporaryDirectory() as td:
    for m in controls:
        c = copy.deepcopy(base); m(c)
        p = os.path.join(td, m.__name__ + ".json"); json.dump(c, open(p, "w"))
        res = run(p)
        rejected = all(rc != 0 for rc, _ in res)
        ok &= rejected
        print(f"{m.__name__:28s} {'REJECTED by both' if rejected else 'ACCEPTED (BAD)'}")
        for name, (rc, last) in zip(("flint", "mpmath"), res):
            print(f"    {name:6s} rc={rc} {last[:150]}")
print("ALL CONTROLS OK" if ok else "CONTROL FAILURE")
sys.exit(0 if ok else 1)
