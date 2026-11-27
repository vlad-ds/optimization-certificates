"""Run independent command-line verifiers and compare all certified output."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from pathlib import Path
import os
import subprocess
import sys

def main():
    work, modern = map(Path, sys.argv[1:])
    table = [r.split() for r in Path("results/certificates").read_text().splitlines()]
    assert [r[0] for r in table] == ["2018", "2026", "v1", "v2", "v3", "new"]
    if not os.getenv("HISTORICAL_ONLY"):
        assert Fraction(table[-1][4]) < Fraction(3141, 2000) < Fraction(table[-2][4])
    constants = dict(s.split() for s in Path("results/additive").read_text().splitlines())
    summaries={}
    def run(job):
        row, engine = job
        tag, bounds, proportions, duals, target, bands = row
        output = work / (tag + "." + engine)
        env = {**os.environ, "VERIFY_TRACE": str(output)}
        env.pop("VERIFY_LOWER", None)
        if tag=="new":
            env["CLAIM_C"]=constants[tag]
            env["V4_REQUIRED"]="1"
        if engine == "GMP":
            command = [str(modern), bounds, proportions, duals, target, bands]
            if tag!="new":env["VERIFY_HISTORICAL"]="1"
            if tag in ("v1","v2","v3"):
                env["VERIFY_LOWER"] = f"inputs/{tag}/fixed-table-lp"
            elif tag == "new":
                env["VERIFY_LOWER"] = "results/fixed-table-lp"
                env["VERIFY_NATURAL_LOWER"] = "1"
        else:
            command = [sys.executable, "verify/exact.py", bounds, proportions, duals, target]
            if bands != "-":
                command += ["--bands", bands]
        proc = subprocess.run(command, env=env, capture_output=True)
        if proc.returncode:
            raise RuntimeError(f"{tag} {engine}\n{(proc.stdout+proc.stderr).decode()}")
        additive = next(s for s in proc.stdout.decode("ascii").splitlines() if s.startswith("additive constant "))
        assert additive == "additive constant " + constants[tag], (tag, additive)
        return proc.stdout
    if os.getenv("HISTORICAL_ONLY"):
        table=table[:-1]
    jobs = [(r, engine) for r in table for engine in ("Fraction", "GMP")]
    with ThreadPoolExecutor(max_workers=max(1,min(4,int(os.getenv("REPLAY_JOBS","4")), os.cpu_count() or 1))) as pool:
        for (row, engine), message in zip(jobs, pool.map(run, jobs)):
            summaries[row[0],engine]=message
            print(row[0], engine, message.decode("ascii"), end="", flush=True)
    for entry in table:
        tag=entry[0]
        assert summaries[tag,"Fraction"]==summaries[tag,"GMP"], "maxima or additive terms differ"
    for tag, bounds, proportions, duals, target, bands in table:
        a = (work / (tag + ".Fraction")).read_bytes()
        assert a == (work / (tag + ".GMP")).read_bytes() == Path(f"results/{tag}.scenarios").read_bytes()
        lines = [s.split() for s in a.decode().splitlines()]
        assert [r[:2] for r in lines] == [s.split()[:2] for s in Path(duals).read_text().splitlines()]
        assert max(Fraction(r[2]) for r in lines) == Fraction(target)
        print(tag, len(lines), "scenario rows match byte for byte", flush=True)
        if tag in ("v1","v2","v3"):
            subprocess.run([sys.executable, "verify/lp.py", f"inputs/{tag}/fixed-table-lp",
                            bounds, proportions, bands, duals, target], check=True)

if __name__ == "__main__":
    main()
