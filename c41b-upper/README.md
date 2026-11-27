# C₄₁b ≤ 433/250 = 1.732 — ambidextrous moving sofa, certified upper bound

The new bound is **C₄₁b ≤ 1.732**. The previous best was 2√2 − 1 ≈ 1.8284271 [Pat2026]; the best
lower bound is 1.64495521 [Romik2016]. The proof is in [`PROOF.md`](PROOF.md).

It is a Kallus–Romik-style relaxation with two angles per turn, θ ∈ {arcsin 3/5, arccos 3/5} ≈ {36.87°, 53.13°}.
These angles have rational cosine and sine, so all the geometry is rational. A Brunn–Minkowski
tangent bound on the convex arm pieces closes the branch-and-bound. Two independent verifiers
check the certificate in exact rational arithmetic.

## Layout

| Path | What it is |
|---|---|
| `PROOF.md` | Self-contained proof, including unrestricted continuous motions (arbitrary, partial, and non-monotone rotation covered) |
| `results/cert.json` | Certificate: T = 433/250, the four corridors (type, cos, sin), the root box, and the tree hash |
| `results/tree.bin.gz` | Bisection tree in preorder (7,186,931 nodes, 3,593,466 leaves) |
| `results/SHA256SUMS` | Checksums of the result files |
| `results/*.log` | Verifier, calibration and negative-control logs from the reference run |
| `verify/verifier1.py` | Verifier 1: Python + python-flint `fmpq` (exact); U_fat by convex splitting |
| `verify/verifier2.c` | Verifier 2: C + GMP `mpq_t` (exact); U_fat by inclusion–exclusion; own SHA-256/JSON/gzip code |
| `verify/negative_controls.sh`, `verify/mutate.py` | Corrupted certificates that both verifiers must reject |
| `verify/replay.sh` | End-to-end replay (checksums, calibration, both verifiers, controls) |
| `calibration/calibrate.py` | Reproduces 2√2 − 1 for the 45° relaxation; near-optimal configurations; Romik's constant |
| `src/bnb2.c`, `src/bnb3.c` | Search engine (double precision) that produced the tree; `bnb3` is the parallel driver |
| `src/bnb.c`, `src/rsearch.c` | First-version engine; random-restart maximiser of the relaxation |
| `search/` | Exploration scripts (angle-set search, spec and certificate writers) |

## Replay

```bash
PYTHON=/path/to/python JOBS=4 bash verify/replay.sh   # python with python-flint, mpmath, numpy; GMP + zlib for verifier 2
```

The reference run takes about 7 minutes for verifier 2 and about 30–60 minutes for verifier 1
on 4 cores.

## Regenerating the tree

```bash
cc -O2 -o src/bnb3 src/bnb3.c -lm
src/bnb3 results/engine_spec.txt tree.bin 20 4
python3 search/mkcert.py 1.732 tree.bin outdir L:3/4/5 R:4/3/5 L:4/3/5 R:3/4/5
```

The engine is deterministic, so this reproduces the same tree on the same platform. Soundness
does not depend on the engine: the verifiers recompute every bound exactly.
