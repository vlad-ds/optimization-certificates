"""Mutate independent proof inputs and require every indicated verifier to reject."""
import os, sys, tempfile, json, gzip, subprocess
from pathlib import Path

R = Path(__file__).resolve().parents[1]
python = sys.executable
part = R / "src/cert_t25_sub_000.json.gz"
os.environ.update(
    PYTHONDONTWRITEBYTECODE="1",
    OMP_NUM_THREADS="1",
    RAYON_NUM_THREADS="1",
    OPENBLAS_NUM_THREADS="1",
)


def contour(t, kind):
    if kind == "target":
        t["M"] = "73/50"
    if kind == "open polygon":
        t["edges"][0]["start"][0] = "4/5"
    if kind == "lambda":
        t["edges"][0]["lambda"] = "3"
    if kind == "reverse normal":
        from fractions import Fraction as F

        for key in ("cos", "sin"):
            t["edges"][0][key] = str(-F(t["edges"][0][key]))


def loop(t, kind):
    if kind == "target":
        t["M"] = "73/50"
    if kind == "even winding":
        t["tree"]["anchor"] = [[1, 0]] * len(t["tree"]["anchor"])
    if kind == "open polygon":
        t["tree"]["vertices"][0][0] += 1
    if kind == "negative dual":
        a = t["tree"]["arcs"]
        k = next(i for i, ray in enumerate(a) if isinstance(ray, list))
        a[k] = [0, -1]


def transfer(t, kind):
    if kind == "excess above local margin":
        t["M"] = "20000000003/15000000000"
    if kind == "target":
        t["M"] = "73/50"
    if kind == "wrong upstream hash":
        t["part_sha256"] = "0" * 64
    if kind == "missing current angle":
        t["current"][0].pop()
    if kind == "invalid cell count":
        next(v for v in t["tests"] if "K" in v)["K"][0] = 1
    if kind == "missing primary test":
        t["tests"].pop()


def bridge(t, kind):
    if kind == "undersized cap":
        t["M"] = "6/5"
    if kind == "negative width":
        t["width"] = "-1/10"


jobs = [
    ("contour.json", contour, ["target", "open polygon", "lambda", "reverse normal"], ["verify_arb", "verify_mpmath"], []),
    ("oddloops_1.28.json.gz", loop, ["target", "open polygon", "even winding", "negative dual"], ["loops_arb", "loops_mpmath"], []),
    ("bridge.json", bridge, ["undersized cap", "negative width"], ["bridge_arb", "bridge_mpmath"], []),
]
if part.exists():
    jobs.append(
        (
            "transfer.json.gz",
            transfer,
            ["target", "excess above local margin", "wrong upstream hash", "missing current angle", "invalid cell count", "missing primary test"],
            ["transfer_arb", "transfer_mpmath"],
            [part],
        )
    )
else:
    print("Note: src/cert_t25_sub_000.json.gz not present locally; running the 20 standalone controls only.", flush=True)

count = 0
with tempfile.TemporaryDirectory(dir=R / "verify") as temp:
    for name, mutate, cases, scripts, args in jobs:
        p = R / "results" / name
        op = gzip.open if p.suffix == ".gz" else open
        for case in cases:
            with op(p, "rt") as f:
                d = json.load(f)
            mutate(d, case)
            bad = Path(temp) / name
            with op(bad, "wt") as f:
                json.dump(d, f)
            for script in scripts:
                r = subprocess.run([python, R / "verify" / (script + ".py"), bad, *args], capture_output=True, text=True)
                if r.returncode == 0:
                    raise RuntimeError(f"unexpected acceptance {script} {case}")
                err = r.stderr.splitlines()[-1]
                print("REJECT", script, case, err, flush=True)
                count += 1
print("Passed", count, "of", count, "expected rejections")
