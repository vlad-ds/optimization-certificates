# 1D Online Bin Packing Upper Bound v3: R_∞ ≤ 1.571839305182

Certified deterministic asymptotic competitive ratio for classic 1D online bin packing:

```
A(I) <= R * OPT(I) + 109,086

R = 9068528068176107775255162186501979509 / 5769373522015766266514729318500000000
  <= 1.571839305182
```

This improves on [`online-bin-packing-v2/`](../online-bin-packing-v2/) (`1.572926523027`) by `0.001087217845`, using tiny cutoff `1/160`, `9` independently balanced tiny pools with hybrid count/volume closure, `902` non-huge regular classes, actual-size reservations for large pairs, and a uniform threshold-class deficit bound (`Φ >= n - 14`).

Full proof and algorithm specification are in [PROOF.md](PROOF.md). Two independent exact verifiers ([`verify/exact.py`](verify/exact.py) in Python `Fraction` and [`verify/check.c`](verify/check.c) in C11 + GMP) agree byte-for-byte across all `2,481` scenarios, verify the zero-gap fixed-table LP lower bound (`results/fixed-table-lp`), reproduce `4` historical/prior calibrations (`[BBDEL2018]`, `[Mar2026]`, `v1`, `v2`), verify the local actual-size anchor discount, pass all `18` online stream tests, and reject `9` negative controls apiece.

## Replay

```sh
sh verify/replay.sh
```

Requires Python 3.9+, a C11 compiler, GMP (`libgmp`), and `shasum`. Pass `PYTHON=/path/to/python` if using a non-default interpreter.
