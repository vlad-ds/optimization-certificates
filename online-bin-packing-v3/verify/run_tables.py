"""Run independent command-line verifiers and compare all certified output."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from pathlib import Path
import os
import subprocess
import sys

def main():
    work, checker = map(Path, sys.argv[1:])
    table = [r.split() for r in Path("results/certificates").read_text().splitlines()]
    assert [r[0] for r in table] == ["2018", "2026", "v1", "v2", "new"]
    assert Fraction(table[-1][4]) < Fraction(table[-2][4])
    constants = dict(s.split() for s in Path("results/additive").read_text().splitlines())
    def run(job):
        row, engine = job
        tag, bounds, proportions, duals, target, bands = row
        output = work / (tag + "." + engine)
        env = {**os.environ, "VERIFY_TRACE": str(output)}
        env.pop("VERIFY_LOWER", None)
        if engine == "GMP":
            command = [str(checker), bounds, proportions, duals, target, bands]
            if tag in ("v1","v2"):
                env["VERIFY_LOWER"] = f"inputs/{tag}/fixed-table-lp"
            elif tag == "new":
                env["VERIFY_LOWER"] = "results/fixed-table-lp"
                env["VERIFY_NATURAL_LOWER"] = "1"
        else:
            command = [sys.executable, "verify/exact.py", bounds, proportions, duals, target]
            if bands != "-":
                command += ["--bands", bands]
        proc = subprocess.run(command, env=env, text=True, capture_output=True)
        if proc.returncode:
            raise RuntimeError(f"{tag} {engine}\n{proc.stdout}{proc.stderr}")
        additive = next(s for s in proc.stdout.splitlines() if s.startswith("additive constant "))
        assert additive == "additive constant " + constants[tag], (tag, additive)
        return proc.stdout.rstrip()
    jobs = [(r, engine) for r in table for engine in ("Fraction", "GMP")]
    with ThreadPoolExecutor(max_workers=min(8, os.cpu_count() or 1)) as pool:
        for (row, engine), message in zip(jobs, pool.map(run, jobs)):
            print(row[0], engine, message, flush=True)
    for tag, bounds, proportions, duals, target, bands in table:
        a = (work / (tag + ".Fraction")).read_bytes()
        assert a == (work / (tag + ".GMP")).read_bytes() == Path(f"results/{tag}.scenarios").read_bytes()
        lines = [s.split() for s in a.decode().splitlines()]
        assert [r[:2] for r in lines] == [s.split()[:2] for s in Path(duals).read_text().splitlines()]
        assert max(Fraction(r[2]) for r in lines) == Fraction(target)
        print(tag, len(lines), "scenario rows match byte for byte", flush=True)
        if tag in ("v1","v2"):
            subprocess.run([sys.executable, "verify/lp.py", f"inputs/{tag}/fixed-table-lp",
                            bounds, proportions, bands, duals, target], check=True)

if __name__ == "__main__":
    main()
