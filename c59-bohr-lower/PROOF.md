# A certified lower bound for the Bohr radius of the bidisc

**Theorem.** The Bohr radius of the bidisc satisfies
\[
K_2 \ge \frac{4192}{13843} = 0.302824532254569096294155891064\ldots .
\]
The degree-ten certificate closes 99.82429521% of the interval between PR 403 and PR 413. Its truncation bound is exactly \(B=140734806867031/140737488355328\), its tail is at most \(47598637133/2500000000000000\), and the remaining budget is at least \(293463334041110889/21474836480000000000000000\). With the original elementary tail alone the verified radius is 0.3028243.

| Degree | Tail | Radius (rounded down) | B (rounded up) | Tail upper bound | Witness partial sum (Arb) |
|---:|---|---:|---:|---:|---|
| 5 | elementary | [0.302400000000](results/calibration.json) | 0.993156050729 | 0.0059697978953631 | [0.9931320300 +/- 4.50e-11] |
| 5 | elementary | [0.302569700500](results/k5_0.3025697005refine.json) | 0.994008479338 | 0.0059915178427328 | [0.9940084505 +/- 8.34e-11] |
| 6 | elementary | [0.302740000000](results/k6_0.30274.json) | 0.998034476357 | 0.0019396002452709 | [0.9980344667 +/- 7.42e-11] |
| 6 | newman | [0.302760000000](results/k6_0.30276.json) | 0.998139232259 | 0.0018213906111072 | [0.9981390977 +/- 8.31e-11] |
| 7 | elementary | [0.302798982188](results/k7_119-393from6.json) | 0.999377551895 | 0.0006221755993302 | [0.9993775342 +/- 8.57e-11] |
| 8 | elementary | [0.302816400000](results/k8_0.3028164from6.json) | 0.999800976936 | 0.0001982632972650 | [0.9998009704 +/- 8.32e-11] |
| 9 | elementary | [0.302822300000](results/k9_0.3028223from6.json) | 0.999936385337 | 0.0000628680464854 | [0.9999363716 +/- 4.96e-11] |
| 10 | elementary | [0.302824300000](results/k10_0.3028243from6.json) | 0.999979721539 | 0.0000198560399220 | [0.9999797106 +/- 7.33e-11] |
| 10 | newman | [0.302824532254](results/k10_4192-13843from9.json) | 0.999980946880 | 0.0000190394548532 | [0.9999809346 +/- 6.63e-11] |

The exact values, run identifiers, file hashes and both verifier runtimes are in [the results index](results/verified.json). The [negative controls](results/canaries10-newman.log) rejected six mutations with both checkers. Degrees five and ten also have constructive lower bounds and witness obstructions within \(7.57\times10^{-10}\) and \(4.93\times10^{-9}\) respectively of each other, for the elementary and Newman tails respectively. See [the explicit rational witnesses](results/finite-witness.log).

### Replay

Run these commands in the directory containing this proof. The FLINT checker uses python-flint 0.9.0. Both commands read the same expanded JSON file.

```sh
f=results/k10_4192-13843from9.json
python3 -I verify/verify_stdlib.py "$f"
python3 -I verify/verify_flint.py "$f"
python3 -I verify/verify_stdlib.py "$f" --bareiss --jobs 3
python3 -I verify/canaries.py "$f" --flint-python python3
shasum -a 256 -c results/SHA256SUMS
```

The XZ files for degrees six, seven and ten decompress to the corresponding expanded certificate byte for byte. All validation is local. No solver invocation or download is required to replay the stdlib check.

## From Schur functions to positive real part

Write a holomorphic Schur function on the bidisc as \(f(z)=\sum_\alpha f_\alpha z^\alpha\), with \(|f|\le1\). Multiplication by a unimodular constant makes \(a=f(0)\) real and nonnegative without changing any coefficient modulus. If \(a=1\), the maximum principle gives a constant. Otherwise \(H=(1-f)/(1-a)\) has positive real part, \(H(0)=1\), and \(H_\alpha=-f_\alpha/(1-a)\) for \(|\alpha|>0\). Therefore
\[
\sum_\alpha |f_\alpha|r^{|\alpha|}=a+(1-a)\sum_{n\ge1}r^n\|H_n\|_1.
\]
Here \(H_n\) is the homogeneous part of degree \(n\), with coefficient norm \(\|H_n\|_1=\sum_{|\alpha|=n}|H_\alpha|\). It suffices to bound the latter weighted series by one for every such \(H\).

## A finite sufficient condition

We use the bidisc Agler decomposition theorem, as stated in [Knese, Kernel decompositions for Schur functions on the polydisk](https://arxiv.org/abs/0909.1828). For a holomorphic Schur function \(g\) on the bidisc there exist positive kernels \(K_i(z,w)\), holomorphic in \(z\) and antiholomorphic in \(w\), such that \(1-g(z)\overline{g(w)}=\sum_{i=1}^2(1-z_i\bar w_i)K_i(z,w)\). Apply this theorem to \(g=(H-1)/(H+1)\). Multiplying each kernel by \(2/[(1-g(z))(1-\overline{g(w)})]\) preserves positivity and gives kernels \(\Gamma_i\) with
\[
H(z)+\overline{H(w)}=\sum_i (1-z_i\bar w_i)\Gamma_i(z,w).
\]
Their coefficient matrices on \(I=\{(a,b):a+b\le K\}\) are positive semidefinite. For example, integrate each kernel against finite trigonometric polynomials on two copies of a torus of radius \(s<1\). Positivity of the integral follows from positive finite Riemann sums. Fourier orthogonality extracts the required coefficient quadratic form up to positive diagonal scaling by \(s^{|\alpha|}\).

Let \(J_i e_\alpha=e_{\alpha+e_i}\) when that monomial is retained and zero otherwise. Let \(G_i\) be the two coefficient matrices. Comparing coefficients on \(I\times I\) shows that \(E=\sum_i(G_i-J_iG_iJ_i^*)\) has \(E_{00}=2\), \(E_{\alpha0}=H_\alpha\), their Hermitian counterparts, and zeros elsewhere. This uses only lower-degree coefficients and so has no boundary correction. Write \(D_i(Z)=J_i^*ZJ_i-Z\). If \(Z=Z^*\), \(Z_{00}=-B/2\), \(Z_{\alpha0}=\lambda_\alpha/2\), and both \(D_i(Z)\succeq0\), trace duality gives
\[
\sum_{\alpha\ne0}\operatorname{Re}(\bar\lambda_\alpha H_\alpha)-B
=\operatorname{tr}(ZE)=-\sum_i\operatorname{tr}(D_i(Z)G_i)\le0.
\]

Independent rotations of the two variables let both linear coefficients of \(H\) be nonnegative. Take \(c_m=r^{|m|}\), with \(m\) ranging over the remaining indices \(2\le|m|\le K\). The base matrix \(Z_0\) has \((0,0)\) entry \(-B/2\), linear entries \(r/2\) in the first column and row and zeros elsewhere in that border. Each \(Z_m\) has first column \(e_m/2\) and zero first row. The verifiers check positive definiteness of every matrix
\[
C_{mi}=\begin{pmatrix}P_{mi}&c_mD_i(Z_m)\\c_mD_i(Z_m)^*&Q_{mi}\end{pmatrix},
\qquad M_i=D_i(Z_0)-\sum_m(P_{mi}+Q_{mi}).
\]
For \(|u_m|=1\), compress \(C_{mi}\) to vectors \((x,u_m x)\). The result gives \(P_{mi}+Q_{mi}+c_m(u_mD_i(Z_m)+\bar u_mD_i(Z_m)^*)\succeq0\). Convexity extends this to the closed unit disc. Adding the compressions to \(M_i\) proves both desired inequalities for
\[
Z=Z_0+\sum_m c_m(u_m Z_m+\bar u_m Z_m^*).
\]
Its first column has \(\lambda_m=c_m u_m\). Choosing the phase of each nonzero coefficient gives \(\sum_{n=1}^K r^n\|H_n\|_1\le B\). Strict definiteness even gives a strict inequality since \(\sum_i(G_i)_{00}=2\).

Complex conjugation preserves all feasibility constraints at real \(r,B\), so averaging with the conjugate gives real coefficient matrices. These still test complex vectors. Exchanging the two variables acts by a permutation on monomials, phases and directions, and also preserves feasibility. Averaging with the exchanged certificate gives the swap symmetry used in the search. Both verifiers reconstruct or read every block for both directions and check the symmetry by entrywise equality. Neither uses symmetry to skip a definiteness test.

## The tails

For a torus point \(\zeta\), apply the one-variable coefficient bound to the slice \(t\mapsto H(t\zeta)\). Indeed its positive real part on the circle \(|t|=s\) has mean one. The modulus of each Fourier coefficient is bounded by this mean. The positive-frequency coefficient of order \(n\) is \(s^n H_n(\zeta)/2\). Letting \(s\uparrow1\) gives \(\|H_n\|_\infty\le2\). For \(q(x)=H_n(x,1)\), ordinary Parseval and Cauchy–Schwarz now give \(\|H_n\|_1\le2\sqrt{n+1}\).

A sharper elementary version, the classical Newman estimate, gives \(2\sqrt n\). Write \(q(x)=\sum_{j=0}^n a_j x^j\) and choose \(|v|=1\) so \(a_0\) and \(a_n v^n\) have the same argument. Discrete Parseval on the \(n\) points \(v e^{2\pi i k/n}\) yields
\[
(|a_0|+|a_n|)^2+\sum_{j=1}^{n-1}|a_j|^2\le\|q\|_\infty^2.
\]
Cauchy–Schwarz on these \(n\) summands gives the result, including the cases of a vanishing endpoint.

Each checker independently bounds \(T=2\sum_{n>K}\sqrt{n+d}\,r^n\), with \(d=1\) for the elementary tail and \(d=0\) for Newman. The stdlib checker rounds square roots up on a rational grid and uses \(\sqrt{n+d}\le n+1\) from degree 52 onward. The FLINT checker uses Arb outward enclosures and bounds the remainder from \(J=K+41\) by
\[
2\frac{r^J}{1-r}\sqrt{J+d+\frac{r}{1-r}},
\]
by Jensen's inequality under the geometric probability weights. Both round the tail upwards to a multiple of \(10^{-16}\) before checking \(B+T<1\).

## Arithmetic, reproducibility and scope

The certificate is JSON. The ordering within each total degree is descending first exponent. Each stored integer matrix has a single common denominator given by `scale`. The reserved row and column in `Z0` are zero placeholders for the exact rational border determined by `r` and `B`. Matrices in `Z` include their full prescribed borders. Both direction arrays for `P` and `Q` are stored explicitly, including entries determined by swapping. The verifiers check dimensions, integer entries, borders, symmetry and every strict inequality.

The stdlib verifier proves positivity of every exact rational LDL pivot using outward interval bounds with integer numerators and a common power-of-two denominator. For a pivot with grid midpoint \(p\) and error \(e<p\), the update subtracts \(q=\lfloor ab/p\rfloor\). Errors \(f,g\) on the grid entries \(a,b\) give an enclosure radius for the quotient by rounding up \((ab-qp+|a|g+|b|f+fg+|q|e)/(p-e)\). Grid units cancel correctly because a Schur-complement update is homogeneous of degree one. The `--bareiss` mode computes all leading principal minors directly by fraction-free integer elimination after a positive diagonal congruence and a positive scalar clearing denominators. It recovers each exact Bareiss quotient by removing the power of two in the previous pivot and multiplying by the inverse of its odd part modulo a power of two. The bit-length bound in the checker makes the signed representative unique. Independent blocks can run on separate CPU cores. The FLINT verifier clears exact positive scalar denominators, computes each integer characteristic polynomial and checks strict alternating signs. Real symmetry makes every root real. After substituting \(-x\), all coefficients have the same strict sign, excluding all nonpositive eigenvalues.

The numerical search used SCS with cone-specific scaling, real coefficients and swap symmetry. A small positive diagonal padding makes each rounded cube block strictly definite. Shifting \(Z_0\) by \(-\tau\,\mathrm{diag}(K+1-|\alpha|)\), including the associated increase of \(B\), adds \(\tau I\) to both main inequalities. Solver stopping tests, floating-point eigenvalues, and extremizer identification play no role in accepting certificates.

For a separate sanity check, the FLINT verifier encloses the degree-limited majorant of the family reported in issue 390, including the factor two from its normalization, throughout the reported numerical neighborhood \(\theta=0.683834403631\pm2\cdot10^{-11}\). It then proves that the partial sum stays strictly below \(B\) for **every real angle**. Start with \([-4,4]\), which contains a full period. On an interval with midpoint \(m\) and half-width \(w\), bound the majorant by its midpoint value plus \(w\) times an upper bound on the magnitude of its derivative throughout the interval. The program differentiates the coefficient recurrence. For each coefficient \(h\), it uses \(\operatorname{Re}(\bar h h')/|h|\) away from zero and the Lipschitz bound \(\pm|h'|\) otherwise. Finite sums of these moduli are absolutely continuous, so the bound applies across zeros as well. Bisect until the outward upper bound is strictly below \(B\) in every subinterval. This covers any maximizing angle without an assumption about its location.

The method-ceiling calculation uses the single explicitly rational parameter pair from PR 413. With \(U=(1+z)(1-w), V=1+zw\), its witness is \(H=(LU+iTV)/(LV+iTU)\). The identity
\[
2\operatorname{Re}(\overline{LV+iTU}(LU+iTV))=(L^2+T^2)\big[(1-|z|^2)|1-w|^2+(1-|w|^2)|1+z|^2\big]
\]
proves positivity and excludes denominator zeros. At a listed ceiling, exact-coefficient ball arithmetic shows its partial sum through degree \(K\) plus even the terms through degree 60 of the specified universal tail exceeds one. Monotonicity then rules out certificates at that radius or larger *using that truncation and that tail estimate*. These are ceilings on the proof method.

Historical comparisons use [Knese](https://arxiv.org/abs/2410.21693), [Tomar's preprint](https://www.mefyi.com/papers/bidisc-bohr-radius/), [Abi-Farah's PR 403](https://github.com/teorth/optimizationproblems/pull/403), [the witness family in issue 390](https://github.com/teorth/optimizationproblems/issues/390) and [the upper bound in PR 413](https://github.com/teorth/optimizationproblems/pull/413). The degree-five calibration starts from [Abi-Farah's archived certificate](https://doi.org/10.5281/zenodo.24530633). Its SHA-256 hash is `5531cbcbd4bc3b8f3c6103ed5f9748020aaf2a17bf8d1d6114c8f2431f698ec6`. The new certificates are local computational results.

### Reproducing the numerical search

The generator requires NumPy, SciPy and SCS (the CVXPY environment supplied for this run includes them). To reproduce the strongest search using the checked degree-nine JSON as an initial point, run

```sh
python3 -B src/solve.py 10 4192/13843 \
  --lift results/k9_0.3028223from6.json --tag from9 --tail newman \
  --iters 2500 --eps 3e-11
```

The initialization copies the lower-degree matrices into the corresponding coordinates. On the dual side it uses the rank-one kernels with factors proportional to \((1-w)/Q\) and \((1+z)/Q\) from the explicit witness, averaging the variable exchange and the real parts. The numerical finite-degree angle is used only in that initialization. Cone scaling and positive definiteness are checked against the original monomial basis after extraction. A different numerical solver version can produce different rational matrices, which should be passed through both checkers.

The [finite-degree ceiling script](src/finite_witness.py) selects small integer parameter pairs numerically and then recomputes each obstruction with 180-bit interval arithmetic. Its result needs only one admissible explicit witness per ceiling. For comparison the [fixed-parameter ceiling script](src/ceiling.py) uses the single pair in PR 413 for every degree.
