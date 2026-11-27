"""Exercise both verifiers as black boxes on false claims and altered data."""

from fractions import Fraction
from pathlib import Path
import struct
import subprocess
import sys
import tempfile


def check(filename, claim, valid):
    for command in ([sys.executable, "verify/exact.py"], ["work/ntt"]):
        result = subprocess.run(
            [*command, str(filename), str(claim)], text=True, capture_output=True
        )
        if valid:
            passed = result.returncode == 0
        else:
            passed = result.returncode != 0 and "REJECT fraction mismatch" in result.stderr
        if not passed:
            raise RuntimeError(f"unexpected verifier response: {result.stdout} {result.stderr}")
        verdict = "accepted" if valid else "rejected"
        print(f"{Path(command[-1]).name} {verdict} {filename.name} claim={claim}")


if __name__ == "__main__":
    record = Path(sys.argv[1])
    score = Fraction(sys.argv[2])
    with tempfile.TemporaryDirectory(dir="work") as directory:
        directory = Path(directory)
        check(record, score - Fraction(1, score.denominator), False)
        raw = bytearray(record.read_bytes())
        first_cell, = struct.unpack_from("<q", raw)
        struct.pack_into("<q", raw, 0, first_cell + 1)
        tamper = directory / "single-cell-tamper.bin"
        tamper.write_bytes(raw)
        check(tamper, score, False)

        # Autoconvolution coefficients 4, -12, 9. The positive peak gives 36.
        signed = directory / "negative-peak.bin"
        signed.write_bytes(struct.pack("<qq", 2, -3))
        check(signed, Fraction(36), False)
        check(signed, Fraction(48), True)
