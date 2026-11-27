# A lower bound for the Schur–Siegel–Smyth trace constant

The certificate in `record.cert` proves **C₈₆ ≥ 225278083/125000000 = 1.802224664**, an improvement of 0.000000064 over Giraudin’s 1.8022246. The requested 1.80230 remains open. The certificate gives 14 primitive integer polynomials, positive rational multipliers and 8,678 rational hat masses on 8,680 rational nodes. The discovery starts with Giraudin’s published hats and polynomials, reweights the polynomials and groups of hats, and keeps the node positions fixed. Arb accepted 80,651 terminal panels in 152,214 interval checks. The standalone C verifier accepted 28,093 terminal panels in 56,185 interval checks. Both additionally checked the two analytic tails. The certificate SHA-256 is `a7eb09434fafb53c65852b77a10052e379179ac4434e48644fd7b9a0b5d16e5c`. Section 7 gives a rigorous obstruction to reaching 1.80230 with the 128 polynomials tested there.

## 1. The arithmetic and energy inequality

Write \(I(\rho,\tau)=\iint\log|z-w|\,d\rho(z)d\tau(w)\), \(I(\rho)=I(\rho,\rho)\) and \(U_\rho(z)=\int\log|z-w|\,d\rho(w)\). All signed measures used below are real, compactly supported, and have absolutely integrable logarithmic singularities against the products in question.

If \(\tau\) has total mass zero, then \(I(\tau)\le0\). Indeed,
\[
 -2\log r=\int_0^\infty(e^{-sr^2}-e^{-s})\,ds/s,\quad r>0.
\]
This follows by differentiation in \(r\) and evaluation at one. On a truncated range of \(s\) the absolute value of this integral is at most \(2|\log r|\), since the integrand has constant sign. The constant kernel integrates to zero. For each fixed \(s>0\), the Gaussian kernel on the plane is positive definite. Completing the square gives
\[
 e^{-s|z-w|^2}=\frac{4s}{\pi}\int_{\mathbb R^2}
 e^{-2s|z-v|^2}e^{-2s|w-v|^2}\,dv.
\]
The resulting integral of a real square against \(dv\) is nonnegative. Dominated convergence proves the claim.

For a totally positive algebraic integer of degree \(d\), let \(P\) be its monic minimal polynomial with roots \(x_i>0\). Multiplication by \(Q\) on the free integral module \(\mathbb Z[x]/(P)\) has determinant \(\prod_i Q(x_i)\), by diagonalizing over the complex numbers. If \(P\nmid Q\), this is a nonzero integer. The same argument with \(Q=P'\) gives, up to sign, the discriminant \(\prod_{i<j}(x_i-x_j)^2\), also a nonzero integer since \(P\) is separable. Consequently
\[
 d^{-1}\sum_i\log|Q(x_i)|\ge0,\qquad
 d^{-2}\sum_{i\ne j}\log|x_i-x_j|\ge0.
\]

To treat the diagonal, replace each root by the uniform probability measure on its complex circle of radius \(\epsilon\), and give the circles weights \(1/d\). Call this measure \(\sigma\). The angular average of \(\log|z-r e^{it}|\) is \(\log\max(|z|,r)\). For unequal radii this follows by taking the real part of the integrated power series for \(\log(1-u)\) after extracting the larger radius. At equal radii the logarithmic singularity is integrable and the formula follows by radial convergence, or by integration of \(\log(2|\sin(t/2)|)\). Applying this identity twice bounds each off-diagonal interaction from below by the original log distance. A circle's self-interaction is \(\log\epsilon\). Thus \(I(\sigma)\ge(\log\epsilon)/d\).

Let \(\nu\) have mass one. For our hat and Fourier measures there are finite \(K,\beta>0\) with \(|\nu|([x-r,x+r])\le Kr^\beta\) uniformly for \(0<r\le1\). For hats take \(K=2\|g\|_\infty/s,\beta=1\). For the Fourier measure below one may take \(K=4(1+2\sum|t_k|),\beta=1/2\), by integrating the inverse square root at each endpoint of the support. This also gives the required absolute log-integrability, including for a circle crossing the real axis. The circle average differs from \(d^{-1}\sum U_\nu(x_i)\) by at most
\[
 \sup_x\int_{|x-y|<\epsilon}\log(\epsilon/|x-y|)\,d|\nu|(y)
 \le\int_0^\epsilon Kr^{\beta-1}\,dr=K\epsilon^\beta/\beta .
\]
Applying \(I(\sigma-\nu)\le0\) now gives
\[
 2d^{-1}\sum_i U_\nu(x_i)-I(\nu)
 \ge (\log\epsilon)/d-2K\epsilon^\beta/\beta .
\]
Therefore a uniform lower bound \(m+\delta\) on
\[
 F(x)=x-\sum c_Q\log|Q(x)|-2L U_\nu(x)+L I(\nu)
\]
gives mean trace at least \(m+\delta-L\log(d)/d-2LKd^{-\beta}/\beta\) on choosing \(\epsilon=1/d\). The finitely many irreducible factors of the auxiliary polynomials are exceptions. Both checkers require strict positive margins on finitely many panels and both tails, so a common \(\delta>0\) exists. In each bounded degree, bounded positive trace bounds every elementary symmetric function of the roots and hence leaves finitely many monic integer polynomials. These observations imply the asserted liminf and leave finitely many exceptions to the numerical target.

## 2. The rational hat certificate

The marker `SSSH1` is followed by the target, left endpoint, right endpoint, number of auxiliary polynomials, and their records. Each record gives a weight, degree, descending integer coefficients, then one ordered rational isolating interval for each root. A singleton must be an exact root. The remaining fields give the node count, declared mass \(s\), the nodes in increasing order, and one hat mass for each interior node. Every rational has an explicit positive denominator. Both programs reject trailing tokens, invalid root brackets, nonprimitive or duplicate polynomials, missing \(x\), and inconsistent or nonpositive total mass. Exact endpoint signs on the disjoint brackets exhaust the degree.

On \([e_{i-1},e_{i+1}]\) the unit-mass hat is linear from zero to \(2/(e_{i+1}-e_{i-1})\) and back to zero. Let \(g\) be the sum of the hats multiplied by the supplied nonnegative masses, \(s=\int g\), \(\nu=g\,dx/s\), and \(L=s\). The resulting energy term is \(I(g)/s\). If \(C_i\) is the slope jump of the continuous density extended by zero, two integrations by parts give
\[
 U_g(x)=\sum_i C_i G(x-e_i),\qquad I(g)=\sum_{i,j} C_i C_j\Psi(e_i-e_j),
\]
where
\[
 G(t)=t^2\log|t|/2-3t^2/4,\qquad
 \Psi(t)=t^4\log|t|/24-25t^4/288 .
\]
Set both values at zero to zero. The identities follow from \(G''=\Psi^{(4)}=\log|t|\) in the locally integrable sense. There are no boundary terms for the compactly supported density on the full line. In particular \(\sum C_i=\sum e_i C_i=0\), \(\sum e_i^2 C_i=2s\), and the quartic part of the self-energy is \(-25s^2/12\). Both checkers enclose the full self-energy including this contribution.

For \(0<x\le a=1/100\), replace \(\log x\) by \(\log a\), bound each nonzero root distance by the root, and use \(U_g(x)\le U_g(0)\), since the support starts above \(a\). This gives a checked constant lower bound. The multiplier of \(x\) is positive, hence \(F(x)\to+\infty\) at zero. For \(x\ge b=8\) every root and the support lie in \([0,x]\). With \(B=2s+\sum c_Q\deg Q\) we have
\[
 F(x)\ge x-B\log x+I(g)/s-\sum c_Q\log\operatorname{lc}(Q).
\]
The checkers verify \(b>B\) and that the right side at \(b\) exceeds the target. Its derivative is \(1-B/x>0\) throughout the tail, and its limit is positive infinity.

## 3. Arb interior enclosure

The hat implementation in `hat_arb.py` is adapted from Giraudin’s ancillary checker. Its input validation, precision, exact selection of distant nodes and curvature safeguards are documented in the source. All constants and endpoints start as exact rationals. The checker uses 256-bit Arb balls and accepts a leaf only when its lower bound is strictly positive after subtracting the target.

It cuts at every node, every auxiliary-root enclosure endpoint and each block boundary. On a block of center \(c\) and radius \(h\), every source with \(d=|c-e|>4h\) contributes a Taylor polynomial of degree 24 for \(G(x-e)\). The absolute remainder per source before multiplication by its coefficient is at most
\[
 d^2(h/d)^{25}\big/\{25\cdot24\cdot23(1-h/d)\}.
\]
Indeed the coefficient of \(u^k\) for \(k\ge3\) at \(t=c-e\) is \((-1)^{k-3}t^{2-k}/[k(k-1)(k-2)]\). The omitted remainders are summed in absolute value. Only the Taylor polynomial is differentiated.

For the smooth remainder on a leaf of midpoint \(m_0\) and radius \(r\), its value is at least its midpoint tangent minus \(r^2\max(0,-\inf F'')/2\). The second derivative is interval-enclosed on the entire leaf. Singular endpoint terms take a tangent if convex and an endpoint chord if concave. For a slope jump the curvature is \(-2C\log|x-e|\), so its sign on an endpoint cell of width below one is known. Inside a root bracket the checker uses an upper bound on the root distance in the negative logarithm. The minimum of the resulting affine bound occurs at an endpoint. Inconclusive leaves are bisected. Float conversions only format diagnostics. The top-level cover checks both ends of every initial cell.

## 4. Independent GMP/MPFR interior enclosure

The standalone C99 program reads the certificate directly. It uses exact GMP rationals for slopes, root signs, endpoints and masses, 256-bit MPFR with directed rounding for logarithms and interval algebra, and GMP integers for lower polynomials scaled by \(2^{256}\). Its subdivision starts with \([0,8]\). Its decisions use exact integer arithmetic or outward bounds. The floating-point coordinate printed for a rejected leaf is diagnostic.

On each panel write \(x=c+hy\), \(|y|\le1\). The checker keeps a polynomial lower bound for all already expanded sources. For a newly distant source, \(|t|=|c-e|>4h\), it expands either \(G(t+hy)\) or \(\log|t+hy|\). For the latter the coefficients beyond the constant are \((-1)^{k+1}(h/t)^k/k\). The \(G\) coefficients are given in Section 3 with the additional factor \(h^k\). For either series the absolute remaining sum is bounded by twice the absolute first omitted term. The implementation pays that bound even when it cuts the series early at a bound below \(2^{-69}\). At order 42 it always pays the tail beginning at degree 43.

For a coefficient known to lie between \(l/2^{256}\) and \(u/2^{256}\), it adds the lower endpoint and subtracts \((u-l)/2^{256}\) from the constant when the power is nonconstant. This is valid for either sign of \(y\). The child substitution \(y=(z\pm1)/2\) uses integer binomial sums with a common power-of-two denominator. After rounding each new coefficient down on the fixed-point grid, it subtracts a further \((d+1)2^{-256}\) for degree \(d\). Discarded high-degree terms are charged to the constant by their full absolute coefficients. Each error is thus included in the computed lower bound.

The remaining logarithmic root terms use convex midpoint tangents off a root-containing panel and a uniform upper distance inside it. A nearby \(G\) source disjoint from the panel contributes a midpoint tangent with a lower curvature correction over the full interval. For a source on or inside a panel, put \(v=(x-e)/h\). The checker verifies \(|v|\le3\) and splits
\[
 G(x-e)=(x-e)^2(\tfrac12\log h-\tfrac34)
                  +\tfrac12h^2v^2\log|v|.
\]
It treats the quadratic part by its exact coefficients with interval rounding, and bounds \(v^2\log|v|\) in \([-1,10]\), including its zero limit. These contributions and all affine terms are combined before the absolute slope is subtracted. A failed leaf is bisected or the checker rejects. This algorithm shares no parsing, numerical evaluation, root isolation, error-bound code or partition with the Arb implementation.

## 5. Fourier calibrations

For `SSS1`, the first row after the marker gives the common denominator \(D\), target numerator, left endpoint numerator and denominator, and right endpoint 16. The next row contains the numerator of \(L\), Fourier order \(n\) and mass numerator \(D\), followed by \(n\) moment numerators. The final counted records give the positive weight numerator, degree and descending coefficients of each polynomial.

Put \(x=8+8\cos\theta\) and give \([0,\pi]\) the signed density \((1+2\sum t_k\cos k\theta)d\theta/\pi\). It has total mass one. The cosine expansion of the logarithmic kernel on the interval gives
\[
 U_\nu(x)=\log4-2\sum t_k\cos(k\theta)/k,\qquad
 I(\nu)=\log4-2\sum t_k^2/k .
\]
To obtain the expansion, factor \(|\cos\theta-\cos\phi|\) into the two sine factors and expand \(\log|1-re^{it}|=-\sum r^k\cos(kt)/k\), then let \(r\uparrow1\). Convergence in the angular integrals follows from integrability of the log singularity, or the Fourier coefficients of the integrable limit. Orthogonality leaves precisely the finite sums above. Outside the support put \(z=(x-8)/8\) and choose \(w+w^{-1}=2z\) with \(|w|<1\). The potential is \(\log(4/|w|)-2\sum t_k w^k/k\), by factoring the same logarithm. On the right \(4/|w|\le x\).

On the left the verifiers bound each \(|Q|\) by the sum of its absolute coefficients times the corresponding powers of the left cutoff and bound each cosine by one. On the right they use \(|Q(x)|\le(\sum|Q_i|)x^{\deg Q}\), \(|w|\le1\), and check the increasing lower bound at 16, as in Section 2. These estimates also prove the endpoint divergence. In the interior Arb bounds the smooth cosine sum by its midpoint tangent and the global second derivative bound \(\sum k^2|a_k|\) for its cosine coefficients, using shifted Horner ball enclosures for the auxiliary polynomials. C independently converts the smooth polynomial and the signed polynomial bounds for \(Q,-Q\) to Bernstein coefficients on \([0,16]\) using exact rationals. The Bernstein convex hull property and directed de Casteljau subdivision give its leaf bounds, including at polynomial zeros.

The four files reproduce threshold values with independently fitted certificates. The Schur calibration uses only \(Q=x\), the Siegel calibration uses \(x,x-1\), and the Smyth calibration uses only polynomial multipliers with \(L=0\). The Flammang-level calibration tests the energy implementation at 1.7928. These are new certificates for the numerical benchmarks. For comparison, Schur’s exact \(\sqrt e\) also follows analytically. On \([0,4a]\) with \(a=\sqrt e\), take \(x=2a+2a\cos\theta\) and density \((1-\cos\theta)d\theta/\pi\). Its energy is \(\log a-1/2=0\), and \(U=-1/2+x/(2a)\) on the support. Taking \(L=a\) gives the constant \(a\) there. For \(x>4a\), the exterior formula gives \(2a U'=1-\sqrt{1-4a/x}\), so the auxiliary function increases.

## 6. Search and replay

The two verifiers use only the exact certificate when deciding its theorem. The numerical search screens candidate polynomial factors, then fits rational perturbations of the active polynomial weights and the original hat weights. For groups with subdensities \(g_j\), mass \(s_j\), the first derivative of the energy constant under \(g\mapsto g+\delta g_j\) is \(2I(g,g_j)/s-I(g)s_j/s^2\). The discovery LP uses this derivative and adds mesh points around low local minima in successive solves. The final energy, including all quadratic effects, is recomputed by each exact certificate checker. The proof places no reliance on a quadrature tolerance or LP optimality. The principal replay runs 500 weighted lattice reductions (seed 86, degrees through 22) and then optimizes 128 groups of nonnegative hat weights. Further runs used 1,200 lattice reductions through degree 36 (seed 173) and 1,800 with weights based on products of active factors through degree 34 (seed 8604), giving 39,173 and 60,448 distinct nonbaseline factors, respectively. The exploratory product run (seed 8603) drew 200,000 pairs and screened 202,154 distinct new irreducible factors through degree 30. None of these numerical screens found a new violated constraint. Counts are per run, with possible overlap. Run these extensions with `discovery/lattice.py --rounds 1200 --degree 36 --seed 173`, `discovery/lattice.py --rounds 1800 --degree 34 --recursive --seed 8604`, and `discovery/products.py` under the single-thread environment used by the replay.

Run `./replay.sh` with a Python environment containing python-flint, NumPy, SciPy and CVXPY, and a C compiler with GMP and MPFR available to pkg-config. The script builds in a fresh temporary directory, compares the regenerated certificate byte-for-byte, checks the record and calibrations in both verifiers, tests the negative controls, checks the family obstruction and verifies the manifest. The targets and measured panel counts appear in the replay output.

## 7. A ceiling for 128 auxiliary polynomials

The union of McKee’s 70 Table 1 polynomials and Liang–Wu’s 85 Table 1 polynomials has 128 distinct members. It contains the fourteen active record polynomials. A second rational hat density gives a feasible primal witness for this entire family. Its certificate is `discovery/family-weights.json` together with the original nodes and masses from `discovery/giraudin.json`. With original hat masses \(r_i\), total \(s\), assign each hat to the group numbered \(\min(95,\lfloor 96(\sum_{j<i}r_j+r_i/2)/s\rfloor)\). Multiply its mass by one plus the group's signed integer divided by \(10^{11}\), then normalize by the exact new total mass. Each unit hat has mean the average of its three nodes.

The separate 256-bit Arb calculation in `discovery/check_family.py` encloses the mean below 1.802224705451, verifies self-energy above 0.000000001993, and bounds every one of the 128 log integrals strictly above 0.0000000019999. For a nonreal root \(z\) the hat integral uses \(\Re[(z-e)^2(\log(z-e)/2-3/4)]\) in the slope-jump sum, since its second derivative along the real integration direction is \(\log|z-e|\). For real roots it uses \(G\). Certified root enclosures and multiplicities exhaust the degree.

Integrating any proposed auxiliary inequality drawn from this family against \(\mu\) gives
\[
 m\le\int x\,d\mu-\sum c_Q\int\log|Q|\,d\mu
        +L\{I(\mu-\nu)-I(\mu)\}\le\int x\,d\mu .
\]
This proves the family obstruction for every admissible finite-energy reference measure, including signed ones when the interactions exist. It gives no upper bound on the trace constant itself. The broader lattice and product screens are numerical searches and carry no exhaustiveness claim.

## Sources and attribution

- Orloski, Talebizadeh Sardari and Smith, *New Lower Bounds for the Schur–Siegel–Smyth Trace Problem*. [Paper](https://arxiv.org/abs/2401.03252)
- D. N. Giraudin, *The Schur–Siegel–Smyth trace problem: the lower bound 1.8022246*. The base data and the adapted Arb hat routine come from the ancillary archive, licensed CC BY 4.0. [Paper](https://hexagonmath.org/2611.00275v1) · [Ancillary archive](https://hexagonmath.org/src/2611.00275v1) · [License](https://creativecommons.org/licenses/by/4.0/)
- T. S. Tomar, *Upper and lower bounds for the Schur–Siegel–Smyth trace problem*, version 4. The lattice search uses his published L4 density. [Paper](https://hexagonmath.org/2611.00471v1) · [Exact L4 input](https://github.com/tejasvi/schur-siegel-smyth-trace-bounds-v4/blob/main/lean/data/cert_L4_1802222_915a52c7.json)
- Y. Liang and Q. Wu, *The trace problem for totally positive algebraic integers*, Table 1. [Paper](https://doi.org/10.1017/S1446788711001030)
- J. McKee, *Computing totally positive algebraic integers of small trace*, Table 1. [Paper](https://doi.org/10.1090/S0025-5718-2010-02424-X)
