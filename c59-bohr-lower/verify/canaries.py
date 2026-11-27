"""Replay six standalone mutations with both checker executables; require diagnostic rejection."""

import argparse, json, subprocess, sys, tempfile
from pathlib import Path

p = argparse.ArgumentParser()
p.add_argument("certificate", type=Path)
p.add_argument("--flint-python", required=True)
args = p.parse_args()
root = Path(__file__).resolve().parent
mutations = [
    ("radius", "0.30283"),
    ("negative P diagonal", None),
    ("shift symmetric Z0", None),
    ("deflated B", None),
    ("inflated B", None),
    ("corrupt swap", None),
]
with tempfile.TemporaryDirectory(dir=args.certificate.resolve().parent) as tmp:
    for kind, value in mutations:
        with args.certificate.open() as f:
            d = json.load(f)
        if kind == "radius":
            d["r"] = "30283/100000"
        elif kind == "negative P diagonal":
            d["P"][0][0][0][0] = -d["scale"]
            d["P"][1][2][0][0] = -d["scale"]
        elif kind == "shift symmetric Z0":
            d["Z0"][1][1] -= 4 * d["scale"]
            d["Z0"][2][2] -= 4 * d["scale"]
        elif kind == "deflated B":
            d["B"] = "19/20"
        elif kind == "inflated B":
            d["B"] = "1"
        else:
            d["P"][1][2][0][0] += 1
        path = Path(tmp) / "mutation.json"
        path.write_text(json.dumps(d, separators=(",", ":")))
        for py, script in [
            (sys.executable, "verify_stdlib.py"),
            (args.flint_python, "verify_flint.py"),
        ]:
            proc = subprocess.run(
                [py, "-I", str(root / script), str(path)],
                capture_output=True,
                text=True,
            )
            msg = proc.stderr.strip().splitlines()
            if proc.returncode != 1 or not msg or not msg[-1].startswith("ValueError:"):
                raise RuntimeError(
                    (kind, script, proc.returncode, proc.stdout, proc.stderr)
                )
            print(kind, script, "REJECT", msg[-1], flush=True)
