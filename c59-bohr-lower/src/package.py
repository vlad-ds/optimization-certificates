"""Assemble the local results index from completed checks. Run in the package root."""

import hashlib, json, re
from fractions import Fraction
from decimal import Decimal, getcontext, ROUND_FLOOR, ROUND_CEILING
from pathlib import Path

getcontext().prec = 50


def decimal(q):
    return str(Decimal(q.numerator) / Decimal(q.denominator))


def directed(q, digits, direction):
    return format(
        Decimal(decimal(Fraction(q))).quantize(
            Decimal(1).scaleb(-digits), rounding=direction
        ),
        "f",
    )


def require(test, msg):
    if not test:
        raise ValueError(msg)


names = [
    "calibration",
    "k5_0.3025697005refine",
    "k6_0.30274",
    "k6_0.30276",
    "k7_119-393from6",
    "k8_0.3028164from6",
    "k9_0.3028223from6",
    "k10_0.3028243from6",
    "k10_4192-13843from9",
]
root = Path("results")
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
frontier = Fraction("0.302825279490987594822")
baseline = Fraction("0.3024")
rows = []
for name in names:
    f = root / (name + ".json")
    d = json.loads(f.read_bytes())
    B = Fraction(d["B"])
    r = Fraction(d["r"])
    K = d["K"]
    report = {}
    for backend in ("stdlib", "flint"):
        log = (root / (name + "." + backend + ".log")).read_text().strip()
        match = re.fullmatch(
            r"PASS K=(\d+) r=(\S+) cubes=(\d+) mains=2 B=(\S+) tail<=(\S+) slack>=(\S+)(?: witness=(.+?))? elapsed=([\d.]+)s",
            log,
        )
        require(match is not None, f"{name} {backend} missing verifier pass")
        k, rad, cubes, b, t, s, w, elapsed = match.groups()
        require(
            int(k) == K
            and Fraction(rad) == r
            and Fraction(b) == B
            and int(cubes) == (K + 1) * (K + 2) - 6,
            name,
        )
        require(Fraction(s) == 1 - B - Fraction(t) > 0, "tail")
        report[backend] = {
            "elapsed_seconds": float(elapsed),
            "tail_upper": t,
            "slack_lower": s,
        }
        if w:
            report["witness_partial_ball"] = w
    require(
        report["stdlib"]["tail_upper"] == report["flint"]["tail_upper"],
        "divergent roundings",
    )
    report.update(
        run_id=name,
        degree=K,
        r=str(r),
        r_decimal=decimal(r),
        B=str(B),
        tail=d.get("tail", "elementary"),
        margin_over_403=str(r - baseline),
        gap_closed_percent=decimal(100 * (r - baseline) / (frontier - baseline)),
        distance_to_413=decimal(frontier - r),
        cert_sha256=sha(f),
        json_file=str(f),
    )
    bl = root / (name + ".bareiss.log")
    if bl.exists():
        full = bl.read_text().strip()
        require(full.startswith(f"PASS K={K} r={r} "), "missing unrounded run")
        report["bareiss_seconds"] = float(
            re.search(r"elapsed=([\d.]+)s", full).group(1)
        )
    rows.append(report)
(root / "verified.json").write_text(
    json.dumps(
        {"baseline": str(baseline), "frontier": str(frontier), "runs": rows}, indent=2
    )
    + "\n"
)
main = rows[-1]
canaries = (root / "canaries10-newman.log").read_text().splitlines()
require(
    len(canaries) == 12 and all(" REJECT ValueError:" in s for s in canaries),
    "missing negative controls",
)
table = [
    "| Degree | Tail | Radius (rounded down) | B (rounded up) | Tail upper bound | Witness partial sum (Arb) |",
    "|---:|---|---:|---:|---:|---|",
]
for x in rows:
    table.append(
        f"| {x['degree']} | {x['tail']} | [{directed(x['r'], 12, ROUND_FLOOR)}]({x['json_file']}) | {directed(x['B'], 12, ROUND_CEILING)} | {directed(x['stdlib']['tail_upper'], 16, ROUND_CEILING)} | {x['witness_partial_ball']} |"
    )
summary = f"""**Theorem.** The Bohr radius of the bidisc satisfies
\\[
K_2 \\ge \\frac{{4192}}{{13843}} = 0.302824532254569096294155891064\\ldots .
\\]
The degree-ten certificate closes {float(Decimal(main["gap_closed_percent"])):.8f}% of the interval between PR 403 and PR 413. Its truncation bound is exactly \\(B={main["B"]}\\), its tail is at most \\({main["stdlib"]["tail_upper"]}\\), and the remaining budget is at least \\({main["stdlib"]["slack_lower"]}\\). With the original elementary tail alone the verified radius is 0.3028243.

{chr(10).join(table)}

The exact values, run identifiers, file hashes and both verifier runtimes are in [the results index](results/verified.json). The [negative controls](results/canaries10-newman.log) rejected six mutations with both checkers. Degrees five and ten also have constructive lower bounds and witness obstructions within \\(7.57\\times10^{{-10}}\\) and \\(4.93\\times10^{{-9}}\\) respectively of each other, for the elementary and Newman tails respectively. See [the explicit rational witnesses](results/finite-witness.log).

### Replay

Run these commands in the directory containing this proof. The FLINT checker uses python-flint 0.9.0. Both commands read the same expanded JSON file.

```sh
f=results/k10_4192-13843from9.json
python3 -I verify/verify_stdlib.py "$f"
python3 -I verify/verify_flint.py "$f"
python3 -I verify/verify_stdlib.py "$f" --bareiss --jobs 3
python3 -I verify/canaries.py "$f" --flint-python python3
shasum -a 256 -c results/SHA256SUMS
```

The XZ files for degrees six, seven and ten decompress to the corresponding expanded certificate byte for byte. All validation is local. No solver invocation or download is required to replay the stdlib check.

"""
proof = Path("PROOF.md")
text = proof.read_text()
header = text.split("\n", 1)[0]
body = text.split("## From Schur functions", 1)[1]
proof.write_text(header + "\n\n" + summary + "## From Schur functions" + body)
files = [
    proof,
    *sorted(Path("src").glob("*.py")),
    *sorted(Path("verify").glob("*.py")),
    Path("src/reference.zip"),
    root / "verified.json",
    root / "canaries10-newman.log",
    root / "finite-witness.log",
    root / "method-ceilings.log",
    root / "family-ladder.log",
    root / "family-angle.log",
]
files += [root / (name + ".json") for name in names] + sorted(root.glob("*.json.xz"))
files += [p for name in names for p in sorted(root.glob(name + ".*.log"))]
(root / "SHA256SUMS").write_text("".join(f"{sha(path)}  {path}\n" for path in files))
