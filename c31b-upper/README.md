# C31b upper bound: C_31b <= 0.678862

Certified upper bound for the four-letter (DNA) Chvatal-Sankoff constant:

```
C_31b <= 0.678861544257 < 0.678862
```

at `z = 79/500 = 0.158`, `lambda <= 258756234 / 10^9 = 0.258756234`, improving the previous best upper bound `0.679701*` ([J2026a], Lueker's `M_6`) by `0.000839`.

Full proof and construction details are in [PROOF.md](PROOF.md). Instead of Lueker's macro-step automaton `M_h` (whose out-degree explodes for `k = 4`), the proof uses the single-step untruncated mask-closed canonical-backtrack automaton `S**_{7,6}` quotiented by `S_4` alphabet symmetry (`282,744,268` canonical states, `261,585,638` non-padded, `1,751,235,917` transitions, average out-degree `6.19`). The exact integer witness `V in [7895899, 1073741824]` is verified by two independent implementations sharing zero code (`verify/verifier1_fe.c` using C11 IEEE-754 `FE_UPWARD`/`FE_DOWNWARD`, and `verify/verifier2_exact.cpp` + `verify/verifier2_arb.py` using exact 128-bit integer arithmetic + `flint.arb` 256-bit and `mpmath.iv` 80-digit intervals), together with Lueker Table II + `M_5` calibration, `100,000`-pair random string covering audit, and `17` negative controls.

## Large Binary Witnesses

The `S**_{7,6}` and `S**_{6,6}` binary witness vectors exceed GitHub's 100 MiB file limit and are hosted on release [`c31b-upper-v1`](https://github.com/willk30/optimization-certificates/releases/tag/c31b-upper-v1):

- [`s2_7_6_witness.u32`](https://github.com/willk30/optimization-certificates/releases/download/c31b-upper-v1/s2_7_6_witness.u32) (`1,130,977,072` bytes, SHA-256 `dca1bc5e4ba8e7a61e9c3f03fc793a1d8d28afb065ec2553414d9f8ae23da02b`) — required for `S**_{7,6}` replay
- [`s2_6_6_witness.u32`](https://github.com/willk30/optimization-certificates/releases/download/c31b-upper-v1/s2_6_6_witness.u32) (`213,538,276` bytes, SHA-256 `4b03dfca078f8e950d9895a42929d87f041b892e9728df6976e2d099b9c0c165`) — optional intermediate benchmark (`0.680314`)

The smaller `s2_5_5_witness.u32` (`7.9 MiB`, `0.683968`) is included directly in `results/` for fast local testing and negative controls.

## Replay

```sh
DOWNLOAD_WITNESS=1 bash verify/replay.sh
```

Or pass an explicit Python interpreter with `mpmath` and `python-flint==0.9.0`:

```sh
PYTHON=/path/to/python DOWNLOAD_WITNESS=1 bash verify/replay.sh
```

To regenerate `results/s2_7_6_witness.u32` from scratch (~10.4 min, <= 16.3 GiB RAM):

```sh
clang++ -O3 -std=c++20 -pthread src/solver_s2.cpp -o solver_s2
./solver_s2 7 6 29 79 500 results/s2_7_6
```

## Contents

| Path | Description |
| --- | --- |
| `PROOF.md` | Complete proof of Theorems 1-3 (`S**_{hx,hy}`, Lemma 2 `S_4` lumping, transfer-matrix bound) |
| `src/solver_s2.cpp` | Untrusted C++20 solver that builds `S**_{hx,hy}` and computes integer witness vectors |
| `src/calibrate_mh.cpp` | Lueker Table II (`k=2, h=2..6`), `S_4` equivalence (`k=4, h=2..4`), and `[J2026a]` `M_5`/`M_6` calibration |
| `verify/verifier1_fe.c` | Independent Verifier 1 (C11 with hardware `FE_UPWARD`/`FE_DOWNWARD` rounding self-tests) |
| `verify/verifier2_exact.cpp` | Independent Verifier 2 (`__int128` zero-float matrix check + `100,000`-pair covering audit) |
| `verify/verifier2_arb.py` | Pure-Python reference check (`S**_{3,3}` exact `Fraction`, `5,000`-state sample, `flint.arb` + `mpmath.iv`) |
| `verify/negative_controls.py` | 17 negative controls verified rejected by the verifiers |
| `verify/replay.sh` | End-to-end replay suite |
| `results/` | JSON certificates, `s2_5_5_witness.u32`, verification logs, and `SHA256SUMS` |
