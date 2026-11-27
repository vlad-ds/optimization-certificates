# Certified upper bounds on the signed third autoconvolution constant

## Certificate

| Certificate | Cells | Upward-rounded bound | Improvement on PR #411 | Gzip bytes |
|---|---:|---:|---:|---:|
| [record](results/record.i64le.gz) | 1,638,400 | 1.451304858253017 | 6.170395727767E-7 | 7,123,163 |
| [compact-full](results/compact-full.i64le.gz) | 204,800 | 1.451304858388282 | 6.169043076271E-7 | 1,469,346 |
| [compact](results/compact.i64le.gz) | 204,800 | 1.451305325981448 | 1.493111416524E-7 | 662,197 |

### Record

The exact ratio is `19291150480085680495421615589274176716800/13292279957849158449339313585182370853769` and its decimal expansion begins `1.45130485825301615805178395884763725…`. The heights sum to `115292150460684696387`. The compressed certificate has SHA-256 `5c518363c8897f908e9127389c195f7e7134606aced9c7f3fc55c7b2a2c1dd3a`.

The finer grid improves on the full-precision 204,800-cell witness by 1.352651495470E-10. All 819,200 of its 819,200 successive nonoverlapping pairs of integer heights differ.

### Compact-full

The exact ratio is `4709753535616128585913454464929740800/3245185536584267192171086465938227641` and its decimal expansion begins `1.45130485838828130759876438707641629…`. The heights sum to `14411518807585587032`. The compressed certificate has SHA-256 `c3c62b53e1fbea854964666231cced9b68c03253c69f757fe98407b6a6ada413`.

### Compact

The exact ratio is `261443925128509030400/180143985175350476809` and its decimal expansion begins `1.45130532598144728225986586878177094…`. The heights sum to `13421772803`. The compressed certificate has SHA-256 `6025faefb92b6bee61158afb920a260c9eaa515663573b084e8596489d516f07`.

Verification outputs, extrema and runtimes are recorded in [the replay transcript](verify/replay-output.txt). All certificate fractions beat both the published main table and the exact PR #411 fraction by rational comparison. Repository and public PR searches on November 26, 2026 found no better published certificate. Third-party replay and archival priority remain separate from the numerical proof. [Problem table](https://github.com/teorth/optimizationproblems/blob/main/constants/1d.md) · [PR #411](https://github.com/teorth/optimizationproblems/pull/411)

The heights in each certificate are consecutive signed, little-endian 64-bit integers with no header, compressed with gzip. Reading through end of file determines the cell count. Each accompanying `.fraction` contains the exact reduced rational. The manifest authenticates the distributed files.

## Why the certificate proves an upper bound

Partition the interval from −1/4 to 1/4 into $N$ equal cells of width $h=1/(2N)$. Give cell $i$ height $v_i$, starting at $i=0$, and extend the function by zero. Its integral is $h S$, where $S=\sum_i v_i\ne0$. Convolving the indicators of two cells gives a triangular tent of height $h$ centered at $-1/2+(i+j+1)h$. Every tent is affine between adjacent grid knots. Consequently the convolution at the interior knot $-1/2+(k+1)h$ equals $h c_k$, where

$$
c_k=\sum_{i+j=k}v_i v_j,\qquad 0\le k\le 2N-2.
$$

Both exterior endpoint values vanish. On each knot interval, the triangle inequality bounds the absolute value of a linear interpolant by the larger of its two endpoint magnitudes. Thus the following is the exact ratio for this function, and an upper bound on the infimum over all admissible functions.

$$
\frac{\|f*f\|_\infty}{(\int f)^2}
=\frac{2N\max\{\max_k c_k,-\min_k c_k\}}{S^2}.
$$

## Exact checks

The Python verifier constructs the integer polynomial with coefficient sequence $v$, squares it in FLINT and scans all $2N-1$ coefficients. The independent C verifier zero-pads to the next power of two, performs a forward transform, a pointwise square and an inverse transform in each of four 64-bit prime fields, and uses Garner reconstruction at every index. The two programs independently parse the binary input, sum its heights, take both extrema and reduce the answer.

Each C modulus $p=k2^{32}+1$ has a supplied base $a$ checked by modular exponentiation to satisfy $a^{(p-1)/2}=-1\pmod p$. This gives the Fermat congruence and the coprimality test for the prime factor 2 in Pocklington's criterion, with the known divisor $2^{32}>\sqrt p$ of $p-1$. For transform length $L$ dividing $2^{32}$, $a^{(p-1)/L}$ has exact order $L$. The supported input sizes ensure $L\le 2^{31}$. The code computes the product of the four primes and checks that its centered residue interval contains every possible coefficient, since Cauchy–Schwarz gives $|c_k|\le\sum_i v_i^2$. GMP performs the final mixed-radix reconstruction, signed comparison and fraction reduction.

The calibration input is the published 819,200-cell PR #411 file, with SHA-256 `d6cad1be8a0d898be77a51ea0e27267770ab8f34f7db8f88702349dbaf4dd7a4`. Both programs reproduce its exact fraction. Three negative controls cover a tighter numerator, a one-unit edit to one height, and a signed lower overshoot. For the last control, heights $[2,-3]$ have coefficients $[4,-12,9]$; the one-sided score 36 fails and the true score 48 passes. [PR #411](https://github.com/teorth/optimizationproblems/pull/411)

## Replaying

Run `./verify/replay.sh` from this directory. The script checks the manifest, compiles the C program, decompresses the witnesses, verifies calibration and every new fraction, compares each to PR #411 exactly, and runs the controls. It needs Python with python-flint (tested with 0.9.0), an LP64 C environment with Clang and GMP headers and library, gzip and shasum. The script accepts `PYTHON` and `GMP_PREFIX` overrides. Replay works offline.

## Numerical search

We used the exact height vector from PR #411 as the warm start. All search and verification programs here were written independently. To refine a grid by an integral factor, repeat each height. To coarsen it by an integral factor, average the heights in each block. L-BFGS minimized a log-sum-exp of all signed knot magnitudes at fixed mass. Both gradient convolutions and trial squares used zero-padded FFTs. A Fourier multiplier conditioned the search directions. Successive stages lowered the smoothing temperature, and checkpoints retained the best directly evaluated two-sided peak.

The nine coarse trials in `work/coarse.log` combined three starts with 512, 2,048 and 4,096 cells. The best scores for those grid sizes were approximately 1.4550000, 1.4528861 and 1.4526592. Each grid used a coarsened warm start, a random signed start, and a repeated random pattern. None of the nine reached 1.4513. The numerical search is finite and supplies no lower bound on the infimum.

The restoration of a 409,600-cell warm start after coarsening, followed by a longer moderate-temperature restart, made the largest gains. The main continuation logs are `work/hot409.log`, `work/cold409.log` and `work/final409.log`. Further coarsening and optimization at 204,800 cells are logged in `work/deep204.log` and `work/final204.log`. The 1,638,400-cell runs include a direct refinement of PR #411 and refinements of the improved smaller-grid witnesses. Full-resolution candidates were also combined along one-dimensional search directions. The final high-resolution refinement began with the 204,800-cell result of `final204`, lifted each height into eight cells, fit directions from four other search runs by active-knot linear programs (`work/spacefine.log`), then cooled the full FFT minimax objective at three smaller temperatures (`work/closefine.log`). For any two arrays on a common grid, the autoconvolution of their affine combination is quadratic in the mixing coefficient, so its entire knot envelope can be evaluated by precomputing three convolutions. Fixed-point rounding and both exact verifiers determined the final comparisons. Full-precision finalists scale the mean-one heights by 2^46 before nearest-integer rounding. The compact encoding uses 2^16, the first successful power-of-two scale tested from 2^10 upwards for those 204,800 heights. The most compact refers to the candidates delivered by this search.

### Continuous piecewise-linear trial

Besides the zero-endpoint hat basis, we tested unrestricted nodal values on the closed support interval, with zero extension outside it. On each input cell let $a_i$ and $b_i$ be the left and right heights. Put $A=a*a$, $B=a*b$, $C=b*b$ for their discrete convolutions and $D=(A+4B+C)/6$. Integrating two affine pieces on their overlap gives the following cubic Bernstein ordinates for output cell $k$, in units of the cell width.

$$
D_{k-1},\quad
(A_k+C_{k-1}+B_{k-1})/3,\quad
(A_k+B_k+C_{k-1})/3,\quad
D_k.
$$

Indices outside the convolution range have value zero. The Bernstein basis is nonnegative and sums to one, so the largest absolute ordinate bounds the cubic's absolute value throughout a cell. We minimized a smooth approximation to the largest absolute ordinate. At 102,400 cells the unrestricted-endpoint trial had a knot ratio about 1.452055465. The zero-endpoint trial with 102,400 interior hats had a knot ratio about 1.451323477. Both knot evaluations already exceeded the comparison score. These are floating-point search diagnostics. The certified bounds above come from integer step functions.
