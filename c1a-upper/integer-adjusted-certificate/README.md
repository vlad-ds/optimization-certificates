# Two C1a upper-bound certificates

Let C1a be the infimum of the normalized autoconvolution peak
`sup_t (f*f)(t)/(∫ f)^2` for nonzero nonnegative functions supported
on `[-1/4, 1/4]`. Each construction below provides an exact upper bound.

Both start with Will Kirschenman’s 262,144-step witness from [registry PR #418](https://github.com/teorth/optimizationproblems/pull/418), which refined Josh Hurst’s [PR #408](https://github.com/teorth/optimizationproblems/pull/408).
The parent’s certified bound is
`24440309691768679463247675392/16264647129627086646956500225`,
or approximately `1.5026646134393598222960747`.

| Construction | Steps | Exact bound | Approximate bound |
| --- | ---: | --- | --- |
| Integer-adjusted parent | 262,144 | `61100774231930450263774180424925839360/40661617826143848414644608484322497929` | `1.50266461342433390322108273422629` |
| Dyadic skew of the original parent | 524,288 | `149171812083543102117065458037240418048/99271527890790323772927857818603515625` | `1.50266461343929971571153713289103` |

## Reproduce both results

The archive supplies a Python standard-library verifier, the adjustment data,
and separate receipts from an independent GMP replay. Use Python 3.9 or later.
Exact large-integer multiplication dominates runtime.

1. Save the [pinned parent JSON](https://raw.githubusercontent.com/willk30/optimization-certificates/c1ead4cfdde623a57d3a60f8b8abe56337095927/c1a-upper/results/witness_262144_v3.json).
2. Extract this archive and run `python3 verify.py --parent /path/to/witness_262144_v3.json`.
   To fetch the same pinned source on demand, run `python3 verify.py --download`.
   The verifier checks SHA-256 in both modes.

Parent SHA-256: `3d395c6a3ce7616d2ff4360b3e78484663a8a0f28bdf7ec641b4875ab6908775`.
Adjustment archive SHA-256: `bc90d9265c40b5d5757f9552d8e80b88405bb2cd24bbbac6386a93f6fe9717a5`.
The archive contains 262,144 consecutive signed little-endian 64-bit corrections
`D_i`. If the parent weight is `a_i`, the adjusted weight is `10000 a_i + D_i`.

## Why these are upper bounds

For `N` equal-width bins, let the heights be `a_i`, their sum be
`S`, and `c_k = sum_(i+j=k) a_i a_j`. The convolution of two
equal-width bin indicators is triangular. The peaks of those triangles lie
on the same grid, so the full convolution is linear between knots. The bin
width is `1/(2N)`, which gives the exact normalized peak
`2N max_k c_k / S²`. The integer-adjusted certificate applies this formula
to the adjusted weights and verifies every coefficient by carry-free
integer multiplication.

For the dyadic construction, split each original step in half and give the
first and second halves heights `a_i(1+ε)` and `a_i(1-ε)`, respectively.
The total integral stays the same. In the original coefficient units the
odd knots are `(1-ε²)c_k`. The even knots are
`[(1+ε)² c_k + (1-ε)² c_(k-1)]/2`, with zero coefficients outside the
original index range. If no two adjacent original coefficients equal the
original maximum, all even knots start strictly below the maximum at
`ε=0`. Finiteness and continuity keep them below for all sufficiently
small positive `ε`, while every odd knot decreases from its original
value or remains zero. The exact witness here takes `ε=1/5000000`, implemented
with the integer multipliers `5000001` and `4999999`. It uses the original
parent, and its coefficient scan certifies this specific skew.

## Lean 4 replay of the integer-adjusted bound

The archive also contains the Lean sources for the adjusted certificate. A
local Lean 4.33.1 kernel build verified both
`C1aUpper.c1a_upper_262144` and `C1aUpper.c1a_upper_lt_pr418`.
The first proves the exact rational upper bound against the unchanged
`Constant1a.C1a` definition. The second proves it is strictly below the
parent’s exact rational bound. Both axiom reports list only
`propext`, `Classical.choice`, and `Quot.sound`. The maximum check uses
`decide +kernel`. The dyadic witness has the two integer replays described
above.

The bundled source is adapted from Will Kirschenman’s
[pinned Lean certificate](https://github.com/willk30/optimization-certificates/tree/c1ead4cfdde623a57d3a60f8b8abe56337095927/c1a-upper/lean/C1aUpper).
The fixed-point weights are packed into 128-bit digits. The bundled
`lean/build-receipt.txt` records the build and axiom audit.

1. Prepare a dedicated checkout of [Formal Conjectures at commit
   `9097e2f90e66d2f6244209cb1c07f7120d17ec53`](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53).
2. Use [Lean 4.33.1, commit
   `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`](https://github.com/leanprover/lean4/tree/819816b2e0a3bf405af45ae5c7af2491d8f5bee6).
   A release binary is available from the [v4.33.1 release](https://github.com/leanprover/lean4/releases/tag/v4.33.1).
3. In the dedicated checkout, keep the checked-in Lake manifest. You can
   populate the Mathlib build cache with `lake exe cache get`. Run
   `sh lean/replay.sh /path/to/formal-conjectures` from the extracted
   archive. The script builds the pinned definition in the dedicated
   checkout and compiles the certificate in a temporary directory.

The mathematical proof lives in `lean/C1aUpper/`. The original MIT
license accompanies the adapted source.
