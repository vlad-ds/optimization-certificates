"""Run both theorem checkers against altered certificates. No success on crashes."""

import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


def alter(rows, i, j, v):
    out = [r.split() for r in rows]
    out[i][j] = str(v)
    return [" ".join(r) for r in out]


def cases():
    z = Path("zagier.cert").read_text().splitlines()
    r = Path("record.cert").read_text().splitlines()
    yield "inflated-record", alter(r, 1, 1, 2600000000000000), "bound"
    yield (
        "degree-budget-equality",
        alter(z, 2, 0, 10**16 - int(z[3].split()[0])),
        "budget",
    )
    yield "negative-weight", alter(z, 2, 0, -1), "weight"
    yield "zero-polynomial", alter(z, 2, 3, 0), "polynomial"
    yield "duplicate-factor", alter(z, 3, 2, 0), "polynomial"
    yield "nonprimitive-factor", alter(z, 2, 3, 2), "polynomial"
    yield "cut-off-left-end", alter(z, 1, 3, 1), "coverage"
    yield "cut-off-right-end", alter(z, 1, 4, 0), "coverage"
    yield "negative-mass", alter(r, 7, 0, -1), "mass"
    yield "trailing-moment", z + ["777"], "trailing"
    yield "missing-sixth-root-factor", alter(z[:3] + z[4:], 1, 5, 1), "bound"
    yield (
        "dip-between-grid-nodes",
        alter(alter(z, 1, 2, 6), 1, 1, 2406065000000000),
        "bound",
    )
    yield "negative-denominator", alter(z, 1, 0, -(10**16)), "denominator"


def main():
    expected = {
        "bound": ("bound", "bound"),
        "budget": ("budget", "budget"),
        "weight": ("weight", "weight"),
        "polynomial": ("polynomial", ("duplicate", "normalization")),
        "coverage": ("range", "coverage"),
        "mass": ("mass", "mass"),
        "trailing": ("trailing", "trailing"),
        "denominator": ("denominator", "denominator"),
    }
    cmds = [[sys.executable, "-I", "-B", "verify_arb.py"], [sys.argv[1]]]
    with TemporaryDirectory(dir=".", prefix=".controls-") as work:
        n = 0
        for name, rows, reason in cases():
            f = Path(work, name + ".cert")
            f.write_text("\n".join(rows) + "\n")
            for i, cmd in enumerate(cmds):
                result = subprocess.run(cmd + [str(f)], capture_output=True, text=True)
                msg = result.stderr
                checks = expected[reason][i]
                if isinstance(checks, str):
                    checks = (checks,)
                if (
                    result.returncode != 1
                    or "REJECT" not in msg
                    or not any(s in msg for s in checks)
                ):
                    raise SystemExit(
                        f"{name}: unexpected exit {result.returncode} {msg} {result.stdout}"
                    )
            n += 1
            print("Rejected by both", name, flush=True)
        print(f"Passed {n}/{n} negative controls in each verifier")


if __name__ == "__main__":
    main()
