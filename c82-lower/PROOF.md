# A lower bound for the essential minimum of the Zhang–Zagier height

**Theorem.** For every real number $H<19518/78125=0.2498304$, only finitely many algebraic numbers satisfy $h(\alpha)+h(1-\alpha)\le H$. In particular $C_{82}\ge 19518/78125$.

The certificate uses five integer polynomials and a signed trigonometric polynomial of degree 1000. The two verifiers read the same integers. All decimal constants in the statement are exact. Run `./replay.sh` in this directory with Python, python-flint 0.9.0, a C99 compiler, GMP and MPFR available. Set `PYTHON` to select an interpreter. The proof and replay need no network access.

## 1. Heights and integer products

Let $P(X)=a\prod_{i=1}^d(X-\alpha_i)$ be a primitive irreducible integer polynomial with $a>0$. Its roots are distinct because its derivative is nonzero of smaller degree, and a common root would force the irreducible $P$ to divide the derivative in $\mathbb Q[X]$. Substitution $X\mapsto1-X$ is an involution of the integer polynomial ring. It preserves primitivity and irreducibility, and changes the leading coefficient by a sign. Put $g(z)=\log\max(1,|z|)+\log\max(1,|1-z|)$, $l=(\log a)/d$, and let $\mu=d^{-1}\sum_i\delta_{\alpha_i}$. The two height definitions give

$$
  h_Z(\alpha)=2l+\int g\,d\mu .
$$


For any integer polynomial $R$ of degree $e$, consider the linear map
$(A,B)\mapsto AP+BR$ from polynomials of degrees $<e,<d$ to those of degree $<d+e$. Its determinant in monomial bases is an integer. In the target use the basis $P,XP,\ldots,X^{e-1}P,1,X,\ldots,X^{d-1}$. Its change-of-basis determinant has absolute value $a^e$ by the leading terms. In this basis the map has an identity block and multiplication by $R$ modulo $P$ on the diagonal. Evaluation at the $d$ distinct roots identifies the quotient over $\mathbb C$ with $\mathbb C^d$ by interpolation. Thus the original determinant has absolute value $a^e\prod_i|R(\alpha_i)|$. If $P$ does not divide $R$, this positive integer is at least one. Consequently

$$
  \int\log|R|\,d\mu\ge-e l. \tag{1}
$$


Apply the same determinant to $P,P'$. In its coefficient matrix the row of highest-degree coefficients is divisible by $a$, as the leading coefficients of $P,P'$ are $a,da$. Division of the nonzero determinant by $a$ still gives a nonzero integer. This also works in degree one, with a constant derivative. Since $P'(\alpha_i)=a\prod_{j\ne i}(\alpha_i-\alpha_j)$, we obtain

$$
  \frac1{d^2}\sum_{i\ne j}\log|\alpha_i-\alpha_j|
  \ge -2(1-1/d)l . \tag{2}
$$


## 2. The signed reference measure

Set $T(z)=z(1-z)$ and $S(z)=1-z$. The certificate supplies numbers $L=a_0>0,a_1,\ldots,a_K$. On the unit circle take the real signed measure

$$
  d\rho(e^{it})=D(t)\,dt/(2\pi),\qquad
  D(t)=L+2\sum_{j=1}^K a_j\cos jt.
$$

It has mass $L$. Set $\nu=(\rho+S_*\rho)/(2L)$, of mass one, invariant under $S$ and complex conjugation. For measures supported on finitely many circles with bounded densities, write $U_\eta(z)=\int\log|z-y|\,d\eta(y)$ and $I(\eta,\xi)=\int U_\eta\,d\xi$, with $I(\eta)=I(\eta,\eta)$.

Here are the integrability details used below. On a circle of radius $r_0$, a disk of radius $r<r_0$ cuts out at most a semicircle, of arc length at most $2r_0\arcsin(r/r_0)\le\pi r$. Indeed a longer arc would contain two antipodes, and the chord between the ends of the arc has length at most $2r$. For each finite collection of circles with bounded densities its total variation therefore satisfies $|\eta|(B(z,r))\le C r$ for sufficiently small $r$, uniformly in $z$. Integrating this estimate gives

$$
 \int_{|z-y|<\epsilon}\log(\epsilon/|z-y|)\,d|\eta|(y)
 =\int_0^\epsilon |\eta|(B(z,r))\,dr/r\le C\epsilon. \tag{3}
$$

Thus the potentials are continuous, being uniform limits of continuous truncated potentials. All energy integrals here are absolutely integrable against the respective total variations on their compact supports. For our fixed $\nu$ the estimate holds for $0<\epsilon<1$.

For every such signed measure $\delta$ of mass zero, $I(\delta)\le0$. To prove this, use

$$
  \log u=\tfrac12\int_0^\infty(e^{-t}-e^{-u^2t})\,dt/t\qquad(u>0).
$$

This follows by integrating $e^{-vt}$ first in $v$ between $1$ and $u^2$, then in $t$. A truncation of the integral is bounded in magnitude by $|\log u|$, since the integrand has fixed sign for fixed $u$. The constant term integrates to zero against $\delta\otimes\delta$. The double integral of $e^{-t|x-y|^2}$ is nonnegative. In real coordinates, expand the two factors $e^{2t x_1 y_1}, e^{2t x_2 y_2}$ into their power series after factoring out $e^{-t|x|^2}e^{-t|y|^2}$. Every resulting double integral is a positive coefficient times a squared real moment. Absolute uniform convergence on the compact support justifies the expansion. Removing the truncation by dominated convergence proves the sign.

The average of $\log|z-y|$ on a uniform probability circle of centre $c$ and radius $r$, in the variable $y$, equals $\log\max(|z-c|,r)$. Inside or outside the circle, factor out the larger modulus and integrate the real part of $-\sum_{k\ge1}w^k/k$ for $|w|<1$. All nonconstant Fourier modes integrate to zero. At equality one may pass to a radial limit. For a radius ratio $u\in[1/2,1]$, $|1-ue^{it}|^2=(1-u)^2+2u(1-\cos t)\ge 2t^2/\pi^2$ on $[-\pi,\pi]$, which gives an integrable logarithmic majorant.

Replace each atom of $\mu$ by its uniform probability circle of radius $\epsilon$ and denote the resulting average by $\sigma$. The circle formula gives self-energy $\log\epsilon$. For two different circles, first averaging replaces one logarithm by its maximum with $\log\epsilon$, and a second averaging bounds their mutual energy below by the logarithm of the distance between centres. Therefore

$$
  I(\sigma)\ge d^{-2}\sum_{i\ne j}\log|\alpha_i-\alpha_j|+
                      d^{-1}\log\epsilon .
$$

On the other hand $I(\sigma-\nu)\le0$ implies $I(\sigma)\le 2I(\sigma,\nu)-I(\nu)$. The circle formula and (3) imply

$$
 |I(\sigma,\nu)-\int U_\nu\,d\mu|\le C\epsilon
$$

even for a signed density. For $d\ge2$ take $\epsilon=1/d$ and apply (2) to obtain

$$
  2\int U_\nu\,d\mu-I(\nu)
  \ge -2(1-1/d)l-(\log d+2C)/d. \tag{4}
$$


## 3. Passing from the complex plane to the essential minimum

For certificate polynomials $Q_j(w)$ and positive weights $c_j$ let $R_j=Q_j\circ T$, of degree $2\deg Q_j$. Define

$$
 F(z)=g(z)-\sum_j c_j\log|R_j(z)|-2L U_\nu(z)+L I(\nu).
$$

At polynomial zeros $F=+\infty$. For the calibration files $K=L=0$, simply omit both measure terms. The integer check is $B=L+\sum_j c_j\deg Q_j<1$. For the record its exact value is $1020452680151177/2000000000000000$. In particular the weighted degrees of the composed polynomials sum to less than two.

Away from the two circles and the finitely many zeros, $F$ is harmonic. For a sufficiently small disk about any such point each constituent logarithm equals its circle average by the formula above, and the branch of each maximum in $g$ is fixed. Integration gives the same property for the signed potential, whose support is confined to the two circles. At a zero the negative polynomial logarithm has a positive infinite singularity. Thus $F$ is superharmonic on the complementary regions in the local circle-mean sense. At infinity, $U_\nu(z)=\log|z|+o(1)$ by mass one and uniform convergence of $\log|1-y/z|\to0$ on the support. The polynomial leading terms consequently give

$$
 F(z)=2(1-B)\log|z|+O(1)\longrightarrow+\infty.
$$

These facts give the minimum principle needed here directly. If there were a value below the lower bound on the two circles, take a large enclosing disk with larger boundary values. Subtract $\delta|z|^2$ for a sufficiently small positive $\delta$ to preserve the strict gap between that point and the three boundary circles. Lower semicontinuity on the compact disk gives a finite minimum in the interior away from the circles and zeros. On a sufficiently small circle about this minimum the average of the modified function is its central value minus $\delta r^2$, a contradiction. Reflection by $S$ interchanges the two boundary circles and preserves $F$. Conjugation also preserves $F$. It suffices to bound $F(e^{it})$ for $0\le t\le\pi$.

Suppose this bound is $m$. For all $\alpha$ outside the finite union of the zeros of $R_j$, integrating $F\ge m$, then using (1), (4) and $l\ge0$, gives

$$
 h_Z(\alpha)\ge m+[2-2\sum_j c_j\deg Q_j-2L(1-1/d)]l
                  - L(\log d+2C)/d .
$$

For every $H<m$ the right side exceeds $H$ for all sufficiently large $d$. For bounded $d$ and $h_Z\le H$, expansion of $P=a\prod(X-\alpha_i)$ bounds each coefficient in magnitude by $2^d a\prod_i\max(1,|\alpha_i|)\le 2^d e^{dH}$. There are only finitely many such integer polynomials and roots. This proves the theorem once the circle bound is established.

## 4. A finite formula on the circle

Let $z=e^{it}$, $s=|1-z|^2=2-2\cos t$, $f=\tfrac12\log\max(1,s)$, and $p(v)=\sum_{j=1}^K (a_j/j)v^j$. Put $v=1-z$ for $t\le\pi/3$ and $v=(1-z)^{-1}$ otherwise. Both branches have modulus at most one. The real parts agree at the join since the branches are conjugates there. Applying the Fourier series of the logarithm from section 2 and integrating $D$ term by term gives

$$
 V(t)=2L U_\nu(z)= Lf-\Re p(z)-\Re p(v).
$$

Indeed integration against the even real density retains exactly $a_j$ in mode $j$. For the outside branch the constant is $L\log|1-z|$. The radial limiting argument in section 2 also applies to the bounded density at a circle point. By symmetry $\int U_\nu\,d\nu=L^{-1}\int U_\nu\,d\rho$. Therefore

$$
 E=L I(\nu)=\frac1{2L\pi}\int_0^\pi D(t)V(t)\,dt,\qquad
 F(z)=f-V+E-\tfrac12\sum_j c_j\log A_j(s),
 \quad A_j(s)=|Q_j(z-z^2)|^2 . \tag{5}
$$

In the zero-mass calibration mode take $V=E=0$.

The $A_j$ are ordinary integer polynomials. Indeed for $R(z)=\sum r_hz^h$ its modulus squared is a symmetric Laurent polynomial. The powers $z^h+z^{-h}$ start with $2,2-s$ and satisfy the recurrence $X_{h+1}=(2-s)X_h-X_{h-1}$. This also bounds the degree of $A_j$ by $2\deg Q_j$. Verifier A uses this recurrence. Verifier B evaluates $A_j$ at consecutive integers using $z^2=(2-s)z-1$. Writing $Q_j(z-z^2)=u+vz$ there gives the integer norm $u^2+(2-s)uv+v^2$. These are formal polynomial identities even outside $[0,4]$. Interpolation with forward differences recovers the polynomial uniquely since a polynomial of degree $n$ with $n+1$ different zeros vanishes identically.

## 5. Rigorous integration and coverage

The grid $t_i=i\pi/N$ uses $N=49152$ for the record. Its Simpson blocks of length $2h$, with $h=\pi/N$, end at the join $\pi/3$ since $6\mid N$. The following bounds hold separately on each closed branch for all derivative orders $r=0,\ldots,4$.

$$
 H_r=\mathbf1_{r=0}L+2\sum_{j=1}^K|a_j|j^r,\quad
 W_r=L(2r+1)^r+\sum_{j=1}^K\frac{|a_j|}{j}
                     [j^r+(j+2r)^r].
$$

They bound $|D^{(r)}|$ and $|V^{(r)}|$. For the middle factor $v^j=(1-z)^j$, differentiate terms $z^b(1-z)^{j-b}$. The sum of the absolute multipliers at each step is $j$ and both factors have modulus at most one. For $v^j=(1-z)^{-j}$ the terms are $z^b(1-z)^{-j-b}$. The corresponding sum is at most $j+2r$ through order $r$ and the denominator has modulus at least one. For $f$ on the outer branch the first derivative is the real part of $-iz/(1-z)$. Subsequent derivatives obey the same multiplier estimate, giving $|f^{(r)}|\le (2r+1)^r$. Also $0\le f\le\log 2<1$ and $|f''|=1/(4\sin^2(t/2))\le1$ there. The constant inner branch obeys the same bounds.

By the product rule $M_4=\sum_{r=0}^4\binom4rH_rW_{4-r}$ bounds the fourth derivative of $DV$. On each Simpson block the cubic Taylor polynomial about its midpoint has error at most $M_4 h^4/24$, by integrating the fourth derivative four times. The Simpson weighted mean with normalized weights $(1,4,1)/6$ gives the exact block mean for each monomial through degree three by direct integration. These weights and the true mean both have norm one, so their difference on $DV$ is at most $M_4h^4/12$. Subtracting this error from the composite mean before division by $2L$ supplies a lower bound for $E$.

Let $B_0=f-V$. The smooth part $B_0+E$ exceeds the chord of its endpoint lower enclosures minus $(4+W_2)h^2/8$. Indeed a function with $|b''|\le M$ lies above its chord minus $M(t-t_0)(t_1-t)/2$ by concavity after subtraction of $Mt^2/2$. The subtracted quantity is at most $M(t_1-t_0)^2/8$. The checkers store this affine lower bound and bisect it as needed. In the calibration mode they can recompute $f$ on smaller panels using $|f''|\le4$.

On each panel the range of $s$ lies between its endpoint values. The checkers translate each exact norm polynomial to a nearby rational centre and enclose its value and derivatives by interval Horner evaluation. If $U_j$ is an upper endpoint for $A_j$, the term $-c_j\log U_j/2$ gives a lower bound everywhere, including at any zero. Alternatively, on panels with positive lower enclosures for every $A=A_j$, use the chord of the full endpoint lower bounds and sum the curvature allowances. With primes on $A$ denoting $s$-derivatives, the following bounds the absolute $t$-second derivative of $\log A$.

$$
 4|A''|/A+2|A'|/A+4(|A'|/A)^2.
$$

This follows from $|s'|\le2, |s''|\le2$. The first test or the chord test proves a panel. Otherwise both closed halves must be certified. Failure to enclose or to resolve a panel at the allowed depth rejects the file. The initial grid enumerates every $i=0,\ldots,N-1$, and inclusive endpoints are covered. No sample minimum is accepted as a global bound.

## 6. Arithmetic and reproducibility

The header `C82F1` is followed by the common positive denominator, target numerator, grid size, required endpoints $0,1$ in units of $\pi$, polynomial count and highest Fourier mode. Each polynomial has a positive weight numerator, degree and ascending integer coefficients. The remaining $K+1$ signed integers are $a_0,\ldots,a_K$ multiplied by the common denominator. Both programs check positive leading coefficients, primitivity by the integer gcd, distinct coefficient vectors, a strict budget and absence of trailing data. Symmetry is built into composition with $T$. The record denominator is $10^{16}$. The allowable exceptional set is finite for arbitrary nonzero auxiliary polynomials, even if a composition factors.

Verifier A uses 256-bit Arb real and complex balls, the discrete Fourier transform for the two direct cosine series, and polynomials evaluated in blocks for the cross term. Verifier B uses C99, GMP integers and rationals, and 256-bit MPFR directed endpoints. It computes the series independently through real cosines and integer arithmetic with scale $J=2^{48}$. Here are the error bounds for this second evaluation.

At grid index $i$, $1-e^{it}=r\exp(i(t/2-\pi/2))$. Both cross branches therefore have real $j$-th power $\min(r,r^{-1})^j\cos(j(t/2-\pi/2))$, with the limiting value zero at $r=0$. MPFR encloses each cosine, moment, coefficient $a_j/j$, and radius before quantization. Each chosen grid integer differs from the scaled real value by at most two units, verified at both endpoints. Projection of the radius to $[0,J]$ preserves that error. For exact integers $x,y$ the program computes the signed truncation of $xy/J$ by splitting each magnitude into its high and low base-$2^{24}$ digits. The integer error in a product is less than one unit. With $K\le4096, \sum_{j\ge1}|a_j|\le4$, the digit multiplications, cross terms and accumulated sums all fit in 64 bits. For example each coefficient magnitude is at most $4J+2$, each trigonometric magnitude at most $J+2$, and a direct sum has magnitude below $5J$.

The C verifier projects the cosine table to $[-J,J]$ without increasing the error. With that projection, the density and direct potential sums before scaling the density by two each have error at most $3K+8$ units. Coefficient error contributes $2K$, product truncation $K$, and cosine error at most $2\sum|a_j|\le8$. Starting from $J$, the error of the $j$-th radius power is at most $3j$ units by induction. The product of this power and a table cosine incurs at most $3j+3$ units, including its final truncation. Weighting it by $a_j/j$, allowing coefficient quantization and a further truncation, gives total cross-sum error at most $3K+4(3K+3)$ units. The code uses the larger radii $4K+10$ and $17K+25$. Subsequent calculations use outward MPFR endpoints. No host trigonometric approximation or solver tolerance enters a success decision. A floating-point choice of the centre for a polynomial shift only selects an exact identity.

## 7. Calibration and provenance

For Zagier's exact value use $w=T(z)$, $Q_1=w, Q_2=w-1$, with $b=1/(2\sqrt5)$ on the second factor and $a=1/2-b$ on the first. On the unit circle their moduli are $\sqrt{s}$ and $|1-s|$. The pure auxiliary function is

$$
  \tfrac12\log\max(1,s)-\tfrac a2\log s-b\log|1-s|.
$$

It is invariant under $s\mapsto1/s$. On $(0,1)$ its second derivative is positive and its stationary point is $s=a/(a+2b)=\varphi^{-2}$, where $1-s=\varphi^{-1}$ and $\varphi=(1+\sqrt5)/2$. Its minimum is $(a+b)\log\varphi=\tfrac12\log\varphi$. Both programs separately certify the rational threshold 0.2406059 using rationalized weights in `zagier.cert`. With the first factor alone the function vanishes at $e^{i\pi/3}$.

The file `doche.cert` reproduces Doche's benchmark using ten polynomials from Flammang's library with reoptimized rational weights. Its threshold 0.248247397 also exceeds $\log(1.281777)$. The file `flammang.cert` uses Flammang's 24 tabulated polynomials and their printed decimal weights. Its threshold 0.248745799 exceeds $\log(1.282416)$. These three calibrations run through exactly the same two entry points as the record. The transcription of Flammang's Table 1 is from the cited repository. [Doche](https://doi.org/10.1090/S0025-5718-00-01183-2) · [Flammang](https://hal.science/hal-03295880) · [Table transcription](https://github.com/Neehan/zhang-zagier-82a/blob/73e2929/certificate/flammang_table1.py)

Tomar previously reported 0.24982933 using the same five polynomials and logarithmic energy. Giraudin reported 0.2497815 with a different reference measure. The record here improves Tomar's stated bound by 0.00000107. Its starting Fourier moments were computed from Tomar's piecewise linear density (source certificate SHA-256 `825ab2837911747b022b49f447b7decc63bc911476f46acded4bd262367eaca5`). The first 60 moments and the five polynomial weights were reoptimized by a sampled quadratic program with successively added violated constraints. The optional script `discovery/search.py` reconstructs the candidate from the included source data and writes it to standard output. It uses NumPy, SciPy, CVXPY and Clarabel. Sections 1–6 certify the rational data independently of the optimization. [Tomar, preprint and data](https://www.mefyi.com/papers/zhang-zagier-essential-minimum/) · [Giraudin, Theorem 1.1](https://hexagonmath.org/pdf/2611.00063v1)

The file `discovery/tomar.json` is Tejasvi Singh Tomar’s unmodified 2026 certificate, distributed under CC BY 4.0. The new certificate changes the density representation and the weights. [Original data](https://github.com/tejasvi/zhang-zagier-lower-bound-v3/blob/main/certificate/zz_certificate_D2401.json) · [License](https://creativecommons.org/licenses/by/4.0/)

The replay also generates thirteen altered certificates in a temporary subdirectory. It demands exit status one and a diagnostic matching the expected reason from each checker. The cases include a raised record target, equality in the degree budget, a removed sixth-root factor, and a coarse six-panel Zagier grid with a false threshold between its nodes. The remaining cases exercise the exact data and coverage checks.
