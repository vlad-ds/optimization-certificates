# A rigorous bound for the centered square maximal operator

Let \(c_2\) be the weak-type \((1,1)\) constant of the centered Hardy–Littlewood maximal operator over axis-parallel squares in \(\mathbb R^2\). The certificate proves

\[
 c_2 < \frac{3590869}{1000000}=3.590869.
\]

The bound is \(361/10^6\) below \(3.59123\). The certified half mass is \(3.59086883149213462394370759474114\ldots\), also below the previous half mass \(3.59122432750645234527\ldots\). The improvement comes from rescaling Tejasvi Singh Tomar's kernel by the exact factor \(1000000/1000099\). Both verifiers take the rescaled rational coefficients and establish all the inequalities from those data.

Run [verify/replay.sh](verify/replay.sh) to check the SHA-256 manifest, run both continuum verifiers, compare the formula with direct quadrature, and run the negative controls. The exact coefficients are in [results/C47-upper.json](results/C47-upper.json).

## Comparison principle and kernel

Write \(r=|u|+|v|\) and \(D=\{r\le1\}\). The linear map \(T(u,v)=(u+v,u-v)\) has determinant of absolute value 2 and takes \(D\) onto \([-1,1]^2\). The Jacobian cancels in the weak-type ratio. Use the normalization
\[
 Af(x)=\sum_{j=1}^2\int_{\mathbb R}
       \big(f(x+t e_j)+f(x-t e_j)-2f(x)\big)|t|^{-1-\alpha}\,dt.
\]
Lin's comparison principle gives \(c_2\le\tfrac12\int K\) for an even \(K\in L^1\) with \(K\ge0\), \(K\ge1\) on \(D\), and \(AK\ge0\) distributionally away from 0. The symbol of \(A\) is a positive multiple of \(-(|\xi_1|^\alpha+|\xi_2|^\alpha)\). [Tomar, Theorem 2.2 and Appendix A, following Lin](https://github.com/tejasvi/square-maximal-weak-type/blob/main/paper/main.tex).

Set \(\alpha=47/40\), \(R=33/20\), \(h=1/32\) and \(\Psi(r)=(r^{-\alpha}-R^{-\alpha})_+\). The centered cubic B-spline is \(B(s)=(4-6s^2+3|s|^3)/6\) for \(|s|\le1\) and \(B(s)=(2-|s|)_+^3/6\) for \(|s|>1\). Expand each index \((i,j)\) with \(i\ge j\ge0\) into distinct pairs by changing signs and exchanging coordinates. Missing coefficients are zero. The kernel off the axes is
\[
 K_0(u,v)=c\Psi(r)+S(u,v),\qquad
 S(u,v)=\sum_{i,j}a_{ij} B(u/h-i)B(v/h-j).
\]
Here \(c>0\) and all coefficients are rational. The spline sum has compact support, and \(r^{-\alpha}\) is locally integrable in two dimensions. Since \(\int_{\mathbb R} B=1\) and the diamond of radius \(r\) has area \(2r^2\), the exact half mass is
\[
 \tfrac12\int K_0=\frac{c\alpha R^{2-\alpha}}{2-\alpha}
             +\frac{h^2}{2}\sum_{i,j}a_{ij}.
\]
Both implementations compute the multiplicities and check the strict bound.

## Generator formulas

For the one-dimensional version \(L_\alpha\) of \(A\),
\[
 L_\alpha B(s)=\frac{2}{\alpha(\alpha-1)(2-\alpha)(3-\alpha)}
                  \sum_{k=-2}^2 w_k |s-k|^{3-\alpha},
 \qquad (w_{-2},\ldots,w_2)=(1,-4,6,-4,1).
\]
The identity follows from the Fourier transforms of the centered B-spline and of the homogeneous distribution \(|s|^{3-\alpha}\). The fourth difference removes the singularity of the latter transform at frequency zero. Applying the identity to each coordinate and multiplying by \(h^{-\alpha}\) gives \(AS\). On a knot cell it is a sum of products of powers \(|u/h-m|^{3-\alpha}\) with cubics in \(v/h\), and the transposed products. [Tomar, Section 3](https://github.com/tejasvi/square-maximal-weak-type/blob/main/paper/main.tex).

For \(u,v>0\) with \(u+v<R\),
\[
 A\Psi(u+v)=C_\alpha(u+v)^{-2\alpha}
           +4I(R-u-v)+2I(R+u-v)+2I(R+v-u),
\]
\[
 C_\alpha=-\frac{8\,\Gamma(1-\alpha)\Gamma(2\alpha)
                            \cos^2(\pi\alpha/2)}{\Gamma(1+\alpha)},\qquad
 I(d)=\int_0^\infty (R+s)^{-1-\alpha}(d+s)^{-\alpha}\,ds.
\]
The Laplace representation of \(r^{-s}\) gives the Fourier transform \(k_s(|\xi_1|^s-|\xi_2|^s)/(\xi_1^2-\xi_2^2)\), where \(k_s=2\pi/(\Gamma(s)\sin(\pi s/2))\). Pairing against a test function supported away from 0 permits analytic continuation across \(s=2\). Applying the generator then gives \(C_\alpha r^{-2\alpha}\). The other terms integrate the tails after writing \(\Psi=r^{-\alpha}-R^{-\alpha}+(R^{-\alpha}-r^{-\alpha})_+\) and integrating by parts. In particular
\[
 I^{(k)}(d)=(-1)^k(\alpha)_k \int_0^\infty (R+s)^{-1-\alpha}(d+s)^{-\alpha-k}\,ds.
\]
[Tomar, Lemmas 3.4–3.6](https://github.com/tejasvi/square-maximal-weak-type/blob/main/paper/main.tex).

For \(u,v>0\) with \(u+v>R\), write \(F(u,v)=2(J(u,v)+J(v,u))\), where \(J(x,y)=0\) if \(y\ge R\) and otherwise
\[
 J(x,y)=\int_y^R\Psi(z)\big[(x+y-z)^{-1-\alpha}+(x-y+z)^{-1-\alpha}\big]\,dz.
\]
Then \(A\Psi=F\). In the moving axis coordinate \(s\), the denominator is \(x-s>0\) and the numerator is \(\Psi(y+|s|)\) on \(|s|<R-y\). Thus \(J\), \(-J_x\), and \(-J_y\) are nonnegative and decrease in each coordinate across exterior rectangles. For \(-J_y\) the numerator is \(\alpha(y+|s|)^{-1-\alpha}\) on that shrinking support. The first derivative in \(y\) is continuous at \(y=R\). One-sided bounds suffice for the second derivative there.

Arb integrates power products with hypergeometric primitives and subtracts the constant term's elementary integral. The mpmath implementation integrates by parts first, which cancels the elementary boundary terms. Write
\[
 G_-(p,q)=\int_y^R z^{-p}(x+y-z)^{-q}\,dz,\qquad
 G_+(p,q)=\int_y^R z^{-p}(x-y+z)^{-q}\,dz.
\]
Then \(J=G_-(\alpha+1,\alpha)-G_+(\alpha+1,\alpha)\). At exponents \((\alpha+1,\alpha+1)\), the difference and sum multiplied by \(-\alpha\) give \(J_x\) and \(J_y\), respectively.

## Continuum coverage

Symmetry reduces the checks to \(0\le v\le u\). Both programs cover the square containing the supports with closed knot cells. Outside the supports \(K_0=0\), so the defining generator integrand is nonnegative by (C1). The lattice checks include the knot lines. The numerical obstacle proof establishes the stronger statement \(K_0\ge1+\delta\) on \(0<r\le1+\delta\), where \(\delta=2^{-28}\).

The Arb program uses 96-bit ball arithmetic. It bounds the spline in the kernel tests with cubic Bernstein polynomials and adds a supporting tangent of \(c\Psi\) or uses \(c\Psi\ge0\). In cells clipped by the obstacle boundary, it bounds the gradient of this polynomial minorant with differences of Bernstein coefficients. The resulting lower bound is a sum of the center value and minima of affine functions. A minimum on the clipped polygon occurs at a vertex.

For (C4), Arb uses cubic Taylor polynomials with Lagrange remainders for powers away from a knot, and secants near knots. With \(p=3-\alpha\) and width \(w\), the secant error on one side of a knot is between zero and \((p-1)p^{-p/(p-1)}w^p\). Moving the interval toward the knot increases the second derivative, hence the concavity gap. Maximizing the gap on \([0,w]\) gives this formula. In an interior box the radial lower polynomial uses a tangent and lower curvature bound for each term. A tangent at the far radial corner also handles the center singularity. In a strictly exterior box the tensor linear interpolant of \(F\) minus \(w_x^2\sup F_{xx}/8+w_y^2\sup F_{yy}/8\) is a lower bound. For \(b=1+\alpha\), \(J_{xx}\) has numerator \(b(b+1)\Psi(y+|s|)\) and denominator \((x-s)^{b+2}\) in the original axis coordinate. The bulk of \(J_{yy}\) has numerator \(\alpha(\alpha+1)(y+|s|)^{-\alpha-2}\) and denominator \((x-s)^b\). Both bulk integrals decrease with either coordinate. The moving endpoints of \(J_{yy}\) contribute \(\alpha R^{-1-\alpha}\big[(x+y-R)^{-b}+(x+R-y)^{-b}\big]\). The second term is bounded using the upper end of the \(y\) interval, capped at \(R\), and the lower end of the \(x\) interval. The spline and radial polynomials are joined before testing Bernstein coefficients. Failed boxes are quartered.

The mpmath program uses independent binary subdivision and interval mean-value bounds. It uses `mpmath.iv` for powers and gamma values and outward-rounded integer interval endpoints in units of \(2^{-172}\) for the hot loop. Hypergeometric coefficients are formed as exact rationals. Each series has argument in \([0,1/2]\), so the absolute term ratio after index \(n_0\) is at most
\((n_0+|a|)(n_0+|b|)/(2(n_0-|c|)n_0)\) for parameters \((a,b;c)\). This bounds the tail geometrically. The connection formula handles evaluation close to 1. For interior (C4) the program builds a centered power-basis model of the combined generator. Cubic Taylor polynomials have fourth-derivative error bounds. At a power knot the program substitutes a tangent for the affected power and subtracts a certified error for a negative coefficient. It sums coefficients before bounding the residual variation and uses the nonnegativity of even monomials. For exterior boxes the mpmath verifier uses a tensor secant model with an error bounded by the width times the variation of each partial derivative divided by four. The monotonicity of those derivatives bounds their variation by values at opposite corners.

Boxes meeting the axes, origin, or cut-off can instead use monotone bounds on the singular contribution. A box cut by \(r=R\) uses the smaller of the bounds on the interior and exterior portions. Interior bounds evaluate the decreasing radial term at a positive upper radius even when the box contains 0. Exterior bounds use \(F\) at the upper corner. Both programs reject a certificate if any box remains unresolved at the allowed depth.

## Pointwise and distributional positivity

Specify the representative \(K=K_0\) off the axes and \(K(u,0)=K(0,u)=b(|u|)\). Here \(b=1\) on \([0,1]\), \(b=0\) on \([1+\delta,\infty)\), and on \([1,1+\delta]\),
\[
 b(s)=(1-z)^3(1+3z+6z^2),\qquad z=(s-1)/\delta.
\]
This \(C^2\) taper stays in \([0,1]\) and assigns 1 at the origin. It gives (C1) and (C2) on the axes and preserves the mass. At a nonzero axis point where \(b>0\), the parallel direction sees the \(C^2\) function \(b\), whose second-difference integral converges absolutely. The perpendicular second difference tends to \(2(K_0(u,0)-b(|u|))\ge2\delta\) by the extended obstacle check, so this directional integral is \(+\infty\) with finite negative part. Where \(b=0\), the defining integrand is nonnegative. At a point off the axes the replacement changes values at at most isolated integration points. On \(r=R\) off the axes, the upward corner gives the second difference \(c\alpha R^{-1-\alpha}|t|+O(t^2)\) in each direction. Thus \(AK=+\infty\) there with finite negative part. This proves the pointwise inequality everywhere off 0 in the extended-real sense. The generator is finite off the axes and the cut-off.

For the distributional application, \(K=K_0\) almost everywhere. Truncating the jump integral away from \(t=0\) gives the operator pairing by Fubini. On a compact set away from 0, choose the small-jump threshold below half the distance to 0. The second difference is \(O(t^2)\) while the segment avoids the axes and \(r=R\), and \(O(|t|)\) otherwise by local Lipschitz continuity. At distance \(d\) from those lines the resulting integral is bounded by \(O(1+d^{1-\alpha})\), locally integrable because \(1-\alpha>-1\). Large jumps are integrable after integrating in the base point by \(K_0\in L^1\). Dominated convergence identifies the distribution on the punctured plane with the computed almost-everywhere nonnegative density, including across the axes and cut-off. Lin's principle applies.

## Provenance and diagnostics

`search/scale.py` reproduces the rescaling from the archived original coefficients. Exploratory LPs considered \(h=1/24,1/32,1/40,1/48\), two exponents, and alternative cut-off radii. Some finer sampled objectives were smaller, with violations between sample points or solver failures during refinement. A trial subtraction of a narrow origin spline also gave a sampled improvement. The delivered certificate uses exact rescaling.

The quadrature check integrates the defining second difference, splitting at knots, axis crossings and cut-off crossings. It evaluates the near-zero integrand in a stable binomial form and integrates the constant far tail explicitly. The two continuum runs supply the proof. [Tomar's certificate repository](https://github.com/tejasvi/square-maximal-weak-type)

The diagonal-ray probe added the two directions \((1,1)\), \((1,-1)\) to the certified kernel's generator in `search/test_directions.py`. Their combined contribution was approximately \(-1.1442\) at the exterior near-minimum \((1.541724,0.132603)\), where the original generator is approximately \(0.00028032\). Even a diagonal-ray weight of \(0.01\) gives a negative sample for this kernel. This tests a perturbation of the delivered kernel. A new optimization for the mixed generator is a separate problem.

For each negative control, the replay runs the targeted condition in both verifiers. The (C1) mutation gives \(K(5/2,5/2)=-4/9\). The (C2) mutation gives \(K(19/32,13/32)<0.951\). The (C3) mutation lowers the claimed bound to \(359/100\), below the measured half mass. The (C4) mutation gives \(AK(1/16,1/32)<-36662\). Both programs reject each corresponding control.
