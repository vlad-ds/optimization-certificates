# C₁b (Erdős Minimum Overlap) Lower Bound Certificate

**Result:** `C₁b ≥ 0.38059`, certified across 92 boxes covering the symmetry-reduced domain (`88` Proposition 6 bound boxes and `4` Lemma 7 infeasibility boxes).

| Bound | Source |
| --- | --- |
| `0.379005` | White (2022, `arXiv:2201.05704`) |
| `0.37912` | Kim & Pilanci (2026, `arXiv:2606.31182`) |
| **`0.38059`** | **This certificate** (`cert_C1b_0p38059.json`, `N = 700`, `K = 24`) |
| `0.3808585504` | Atris (2026), upper bound |

## Contents

- `PROOF.md`: Self-contained proof (Lemmas 1–7, Proposition 6 master inequality, coverage theorem, and interval arithmetic enclosure schemes).
- `cert_C1b_0p38059.json`: Certified 92-box rational/decimal certificate bundle (SHA-256 `a20b2317089ab43921a564cbc4f8a4f7097e986ce38da00637d0126f0f78f544`).
- `certify/certify_arb.py`: Interval verifier 1 (`python-flint` Arb balls, 200-bit precision, mean-value enclosure). Minimum box bound: `0.38059129176`.
- `certify/verify_mpmath.py`: Interval verifier 2 (exact `fractions.Fraction` + `mpmath.iv` at 50 digits, quadratic + trig second-derivative bound). Minimum box bound: `0.38059112744`.
- `certify/check_coverage.py`: Exact rational check that the 92 boxes partition `[0, 1/2] × [0, a] × [-a, a]` with `a > 2/π`.
- `certify/infeas_check.py`: Lemma 7 infeasibility checker (Arb and `mpmath.iv` backends).
- `certify/negative_controls.py`: 14 negative-control checks (inflated targets, perturbed test functions/multipliers, missing boxes, corrupted infeasibility certificates).
- `logs/`: Recorded verifier, negative-control, and 7-witness sanity logs (`sanity_0p38059.log`).

## Reproduction

```sh
OMP_NUM_THREADS=1 python3 certify/certify_all.py cert_C1b_0p38059.json --verifier arb --procs 4
OMP_NUM_THREADS=1 python3 certify/certify_all.py cert_C1b_0p38059.json --verifier iv --procs 4
python3 certify/negative_controls.py cert_C1b_0p38059.json
```

## Companion Lean 4 Formalization (`0.3800`)

`lean/Erdos36Lower/` proves the unconditional discrete lower bound `Erdos36.MinOverlapQuotient n ≥ 19/50 = 0.3800` for every `n ≥ 1` (and hence `0.379005 < 19/50 ≤ Filter.atTop.liminf Erdos36.MinOverlapQuotient`) in Lean 4.33.1 against unmodified `google-deepmind/formal-conjectures` (`commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53`).

- `Erdos36Lower/Main.lean`: Theorems `Erdos36Lower.minOverlap_ge_03800`, `Erdos36Lower.white_2022_proved`, and `Erdos36Lower.beats_white_2022` across 28 boxes (`N = 96`, `K = 14`), with zero `sorry` or `native_decide`.
- `Erdos36Lower/Axioms.lean`: `#print axioms` confirms all three theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
- `Erdos36Lower/mk.sh`: Direct per-module `lean` build helper inside a built `formal-conjectures` checkout at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
