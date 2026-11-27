# C12a upper bound: beta_2 < 0.845488771640

Certified upper bound for the Beardwood-Halton-Hammersley Euclidean TSP constant:

```
beta_2 <= 30461943335205903 / 2^55 = 30461943335205903 / 36028797018963968 < 0.845488771640
```

Full proof and construction details are in [PROOF.md](PROOF.md). The proof uses a 1-strand sliding-window Poisson MDP (`WINDOW-6`, strip width `W = 11/5 = 2.2`, `31,305,300` reflection-reduced canonical states) with exact Edmundson-Madansky edge discretization and a pointwise triangle-inequality tail bound, certified by dual independent verifiers (`verify/verify_c_gmp.c` in C/GMP and `verify/verify_python_arb.py` in Python/`flint.arb`), BHH `1959` calibration, finite `[0, 1]^2` tour validation (`mc_validate.c`), and `7` adversarial negative controls.

## Large Binary Witness

The potential vector `results/potential_h.bin` (`250,442,400` bytes) exceeds GitHub's 100 MiB file limit and is hosted on release [`c12a-upper-v1`](https://github.com/willk30/optimization-certificates/releases/tag/c12a-upper-v1):

- Asset: [`potential_h.bin`](https://github.com/willk30/optimization-certificates/releases/download/c12a-upper-v1/potential_h.bin)
- SHA-256: `293b3c9e7ea688c5e05224de03e339e12de4fbe77d6d643f0b262e0db1d7701b`

## Replay

```sh
DOWNLOAD_WITNESS=1 bash verify/replay.sh
```

Or pass an explicit Python interpreter with `numpy` and `python-flint==0.9.0`:

```sh
PYTHON=/path/to/python DOWNLOAD_WITNESS=1 bash verify/replay.sh
```

## Contents

| Path | Description |
| --- | --- |
| `PROOF.md` | Complete proof of Theorem 1 (Poissonization, strip slicing, `WINDOW-6`, E-M discretization, tail bound) |
| `solve_cert.c` | Untrusted policy/value-iteration solver that generates `results/potential_h.bin` |
| `calibrate.py` | BHH (1959) strip tour calibration (`W = sqrt(3)`) via `flint.arb` and Monte Carlo |
| `mc_validate.c` | Monte Carlo validator constructing explicit Hamiltonian tours on Poisson strips and `[0, 1]^2` |
| `verify/verify_c_gmp.c` | Independent Verifier 1 (pure C11 + GMP exact integer/rational verification) |
| `verify/verify_python_arb.py` | Independent Verifier 2 (Python + `python-flint` Arb 40-digit ball arithmetic) |
| `verify/test_negative_controls.py` | 7 adversarial negative controls checked against both verifiers |
| `verify/replay.sh` | End-to-end SHA-256, calibration, dual verification, tour validation, and negative-control suite |
| `results/` | Certificate metadata, exact integer distance table, and `SHA256SUMS` |
