#!/usr/bin/env python3
"""Build and replay one deliberately false certificate for each condition."""
import argparse
from copy import deepcopy
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


def variants(original):
    negative = deepcopy(original)
    negative["a"]["80,80"] = "-1"
    yield "C1",negative

    obstacle = deepcopy(original)
    factor = Fraction(19,20)
    obstacle["c"] = str(Fraction(obstacle["c"])*factor)
    obstacle["a"] = {key:str(Fraction(value)*factor) for key,value in obstacle["a"].items()}
    yield "C2",obstacle

    mass = deepcopy(original)
    mass["bound"] = "359/100"
    yield "C3",mass

    generator = deepcopy(original)
    generator["a"]["2,1"] = str(Fraction(generator["a"].get("2,1","0"))+100)
    yield "C4",generator


def main():
    p=argparse.ArgumentParser()
    p.add_argument("certificate",type=Path)
    args=p.parse_args()
    directory=Path(__file__).resolve().parent
    original=json.loads(args.certificate.read_text())
    with TemporaryDirectory(dir=args.certificate.parent,prefix="controls-") as temp:
        for label,data in variants(original):
            path=Path(temp)/f"{label}.json"
            path.write_text(json.dumps(data)+"\n")
            for name in ("verify_arb.py","verify_mpmath.py"):
                result=subprocess.run([sys.executable,"-B",str(directory/name),str(path),"--check",label],
                                      text=True,capture_output=True,check=False)
                matching=[line for line in result.stdout.splitlines() if line.startswith(f"REJECT {label}")]
                if result.returncode!=1 or len(matching)!=1 or result.stderr:
                    print(result.stdout+result.stderr,end="")
                    raise SystemExit(f"Negative control {label} did not give the expected verdict in {name}")
                print(f"{name} rejected {label} | {matching[0]}",flush=True)
    print("CONTROLS PASS | eight expected rejections")


if __name__=="__main__":
    main()
