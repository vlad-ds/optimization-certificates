# C13b (Lebesgue's universal covering problem): certified lower bound **0.83645**

**Result.** Every convex set that contains a congruent copy of every planar set of diameter 1 has area
**> 0.83645** (= 16729/20000).

| | value | source |
|---|---|---|
| previous lower bound | 0.832 | Brass–Sharifi 2005 (disc, triangle, pentagon) |
| previous lower bound | 0.8344 | Mishra, arXiv:2608.30538 (2026; disc, Reuleaux triangle, Reuleaux pentagon) |
| **this work** | **0.83645** | disc + Reuleaux triangle, pentagon, heptagon; full proof in `PROOF.md` |
| best upper bound (unchanged) | 0.8440935944 | Gibbs 2018 |

This improves the lower bound by 0.00205 and narrows the open interval to [0.83645, 0.8440936].

## Method in one paragraph

The cover contains copies of the disc D and the Reuleaux 3-, 5- and 7-gons, all of diameter 1, so it
contains the convex hull of their placement. After normalising, a placement is a point in an
8-dimensional box. A placement's hull area is bounded below by the shoelace area of any *star polygon*
whose vertices are points of the bodies. The bound holds for a whole box of placements once the
polygon's cross products stay positive on the box. Near the optimum the hull area has kinks (a corner of
one body lies on a supporting segment of the others), so we take an LP-chosen *convex combination* of
several such polygons. Its gradient nearly cancels, and a rigorous *second-order Taylor bound* with
interval Hessian enclosures then gives a loss that is quadratic in the box size. A branch and bound over
the box closes the proof with **444,667 leaves**. Mishra's zero-order erosion method used about
2.5·10⁸ leaves for 0.8344 with one fewer body.

## Verification

Two independent verifiers share no code. Each re-derives every leaf inequality with outward rounding:

* **Verifier A** (`verify/verify_arb.py`): Arb ball arithmetic at 128 bits, via python-flint.
* **Verifier B** (`verify/verify_mpfr.c`): C with MPFR endpoint intervals at 160 bits and directed rounding.

Both also check the geometric side conditions: the grid points lie in the Reuleaux polygons, the rotation
ranges cover [0, 2π/n], the translation cut-off lemma holds, and the tree parses completely.

| certificate | leaves | verifier A | verifier B | smallest leaf bound |
|---|---|---|---|---|
| **D+B3+B5+B7, τ = 0.83645** | 444,667 | PASS | PASS | 0.8364502000 |

### Literature calibration (`results/calibration/`)

Each of these certificates passes both verifiers.

| family | τ certified | literature value |
|---|---|---|
| D + triangle | 0.8257 | 0.8257 (π/8+√3/4 = 0.825712, Pál/Elekes) |
| D + triangle + pentagon | 0.832 | 0.832 (Brass–Sharifi) |
| D + triangle + pentagon | 0.8335 | at most 0.8336 for this family (Mishra) |
| D + B3 + B5 | 0.8344 | 0.8344 (Mishra; 3,374 leaves here vs 2.45·10⁸) |
| D + B3 + B5 | 0.8347 | numerical optimum 0.834781 |

The numerical optimum for D+B3+B5+B7 is 0.836491 (placement in `results/near_optimal_placement.json`).
So the certified 0.83645 is within 4.1·10⁻⁵ of what these four bodies can give.

### Negative controls (`results/negative_controls.txt`)

Eleven tampered inputs are run. **Each is rejected by both verifiers:**

1. raised threshold τ = 0.8366
2. two sibling leaves merged into a coarse box
3. witness orientation reversed
4. a weight λ set to 2
5. a disc arc lengthened so that sectors overlap
6. heptagon rotation range cut below 2π/7
7. translation cut-off T = 1/8
8. a triangle corner swapped for a heptagon corner
9. truncated file
10. a split coordinate altered
11. the D+B3+B5 certificate offered for the heptagon-family threshold (dropped body)

## Replay (offline)

```
PYTHON=/path/to/python-with-python-flint ./verify/replay.sh            # checksums + both verifiers, all certificates
PYTHON=/path/to/python-with-python-flint ./verify/replay.sh --controls # also re-runs the 11 negative controls
```

The script exits 0 only if every check passes. Run time on 30 cores is about 2 minutes, or about
20 minutes with `--controls`. It needs python-flint, a C compiler, GMP and MPFR.

## Files

* `PROOF.md`: self-contained proof. Every lemma is proved from first principles, and the certificate
  format and checks are specified exactly.
* `results/cert_c357_083645.bin.gz`, `results/cert_c357_083645.hdr.json`: the main certificate and its
  exact header (rationals as strings).
* `results/*.log`: verifier outputs for the main certificate.
* `results/calibration/`: the calibration certificates with headers and logs.
* `results/negative_controls.txt`, `results/near_optimal_placement.json`, `results/SHA256SUMS`.
* `search/c13b_search.c`: the branch-and-bound search that produced the certificates. It is untrusted;
  only the verifiers matter. `search/make_header.py` writes headers.
* `verify/`: the two verifiers, the negative-control harness and `replay.sh`.
* `explore/`: the numerical-optimisation scripts used to locate the optima.

## Regenerating the certificate (optional)

```
cc -O3 -o search/c13b_search search/c13b_search.c -lm -lpthread
search/c13b_search 3,5,7 64 0.83645 0.25 12 28 cert.bin 2e-7 > cert.json   # about 1.5 min on 28 threads
python3 search/make_header.py cert.json cert.hdr.json 0.83645
```

## Scope and limits

* The argument is computer-assisted. Its correctness rests on the lemmas in `PROOF.md` and on the
  verifiers, which are short and independent. The search code is not trusted.
* Five bodies (adding B9) have numerical optimum 0.837296. An 11-dimensional certificate for it was not
  attempted to completion.
* The upper-bound direction (improving Gibbs's 0.8440935944) was not pursued. It needs a covering proof
  for every set of constant width 1, which is much harder to make airtight.
