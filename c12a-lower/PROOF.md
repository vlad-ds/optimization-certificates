# A lower bound β₂ ≥ 0.643016 for the Beardwood–Halton–Hammersley constant

**Theorem.** The Beardwood–Halton–Hammersley constant of the Euclidean travelling salesman problem in the plane satisfies

$$\beta_2 \;\ge\; \frac{80377}{125000} \;=\; 0.643016 .$$

| Lower bound | Source | Method |
|---|---|---|
| 0.625 | BHH 1959 | each point pays half its two nearest-neighbour distances |
| 0.6268 | Steinerberger 2015, corrected by Gaudio–Jaillet 2020 | triangle correction of the above |
| 0.6277 | Gaudio–Jaillet 2020 | sharper triangle correction |
| **0.6303** | this note, λ = 1/2 | Lagrangian dual of the degree constraints, u = r₂/2 |
| **0.643016** | this note, λ = 1113/2000 | the same dual, u = λ r₂ |

The proof has two parts. The first is a short argument that reduces the bound to a single integral of elementary functions over [0,1]. The second is a computer-assisted upper bound on that integral, checked by two verifiers that share no code. One uses Arb ball arithmetic through python-flint, the other mpmath interval arithmetic with exact rationals. Nothing in the proof uses Monte Carlo, and nothing assumes the value of β₂.

Notation: |·| is the Euclidean norm, B(x,r) is the closed disc, a⁺ = max(a,0), and Φ is a Poisson point process of intensity 1 on ℝ². For a locally finite set X ∋ x, r_k(x;X) is the k-th smallest distance from x to a point of X∖{x}.

## 1. A deterministic bound: Lagrangian relaxation of the degree constraints

**Lemma 1.** Let X ⊂ ℝ² be finite with |X| ≥ 3, and let u : X → ℝ be arbitrary. Then
$$\mathrm{TSP}(X)\;\ge\;2\sum_{x\in X}u_x-\sum_{\{x,y\}\subset X}\big(u_x+u_y-|x-y|\big)^+ .$$

*Proof.* Let T be an optimal tour and x_e ∈ {0,1} its edge indicator. Every vertex has degree 2, so Σ_{e∋x} x_e = 2 for each x. Hence
$$\mathrm{TSP}(X)=\sum_e |e|\,x_e=2\sum_x u_x+\sum_{e=\{x,y\}}\big(|x-y|-u_x-u_y\big)x_e\ \ge\ 2\sum_x u_x-\sum_e\big(u_x+u_y-|x-y|\big)^+ ,$$
because 0 ≤ x_e ≤ 1 and c·x_e ≥ −(−c)⁺ for every real c. ∎

No feasibility condition on u is needed: every u gives a valid bound. The right side is the Lagrangian dual of the fractional 2-matching relaxation (degree 2, 0 ≤ x ≤ 1). The bound of BHH is a weakening of it.

**Remark (BHH is contained).** Take u_x = r₂(x;X)/2. Then (u_x+u_y−d)⁺ ≤ ½(r₂(x)−d)⁺ + ½(r₂(y)−d)⁺, and Σ_{y≠x}(r₂(x)−|x−y|)⁺ = r₂(x) − r₁(x). So the bound of Lemma 1 is at least ½Σ_x (r₁(x)+r₂(x)), which is the BHH count.

## 2. From the finite problem to a Palm expectation

Fix λ ∈ [1/2,1). For x ∈ Φ put u_x = λ r₂(x;Φ). Distances in Φ are almost surely distinct. Define the score
$$g(x,\Phi)=2u_x-\tfrac12\sum_{y\in\Phi\setminus\{x\}}\big(u_x+u_y-|x-y|\big)^+ .$$
Write E₀ for expectation with Φ replaced by Φ ∪ {0} (Palm version), so that E₀ g = E g(0, Φ∪{0}).

**Lemma 2 (boundary-free window argument).** If E₀|g| < ∞, then β₂ ≥ E₀ g.

*Proof.* Let W = [0,L]², X = Φ ∩ W and N = |X|.

On {N ≥ 3}, apply Lemma 1 to X with the numbers u_x defined from the whole process Φ. Lemma 1 holds for arbitrary reals, so it does not matter that u_x looks outside W. Adding the nonnegative penalty terms with y ∈ Φ∖W only decreases the right side, so
$$\mathrm{TSP}(X)\ \ge\ \sum_{x\in X}\Big[2u_x-\tfrac12\sum_{y\in X\setminus\{x\}}(\cdots)^+\Big]\ \ge\ \sum_{x\in X}g(x,\Phi).$$
This is where boundary effects disappear. Points near ∂W lose nothing, because their scores are computed in the infinite process and the comparison has the right sign.

On {N ≤ 2}, TSP(X) ≥ 0 ≥ Σ_{x∈X} g(x,Φ) − Σ_{x∈X} 2u_x. In both cases
$$\mathrm{TSP}(X)\ \ge\ \sum_{x\in \Phi\cap W}g(x,\Phi)\;-\;\mathbf 1\{N\le2\}\sum_{x\in X}2u_x .$$

By the Mecke formula and stationarity, E Σ_{x∈Φ∩W} g(x,Φ) = ∫_W E g(x,Φ∪{x}) dx = L² E₀ g. The same formula and Cauchy–Schwarz give
$$\mathbb E\Big[\mathbf 1\{N\le 2\}\sum_{x\in X}2u_x\Big]=2\lambda\int_W\mathbb E\big[r_2(x;\Phi\cup\{x\})\mathbf 1\{\Phi(W)\le1\}\big]dx\le 2\lambda L^2\,(\mathbb E_0r_2^2)^{1/2}\,\big((1+L^2)e^{-L^2}\big)^{1/2}=o(L^2).$$
Hence E TSP(Φ∩[0,L]²) ≥ L² E₀ g − o(L²).

It remains to show E TSP(Φ∩[0,L]²)/L² → β₂. Given N = n, the points are n independent uniform points of W, so TSP(X) has the law of L·T_n, where T_n is the tour length of n independent uniform points in [0,1]². By [BHH1959] (see also [GJ2020, Lemma 1]), a_n := E T_n/√n → β₂. Moreover T_n ≤ √(2n) + 1.75 ≤ 4√n for all n ≥ 1 [F1955], so sup a_n < ∞. Then
$$\Big|\tfrac{\mathbb E\,\mathrm{TSP}(X)}{L^2}-\beta_2\Big|=\Big|\mathbb E\big[a_N\tfrac{\sqrt N}{L}\big]-\beta_2\Big|\le \mathbb E\big[|a_N-\beta_2|\tfrac{\sqrt N}{L}\big]+\beta_2\Big|\tfrac{\mathbb E\sqrt N}{L}-1\Big| .$$
The last term tends to 0, since E√N ≤ L and E√N ≥ L − Var(N)/(2L³) = L − 1/(2L). The lower bound uses √x ≥ 1 + (x−1)/2 − (x−1)²/2 for x ≥ 0, with x = N/L². Split the first term at N = L²/2. Below the split it is at most (sup a + β₂)·P(N < L²/2)^{1/2}·(E N)^{1/2}/L → 0. Above the split it is at most sup_{n ≥ L²/2}|a_n − β₂|·E√N/L → 0. So β₂ ≥ E₀ g. ∎

## 3. The Palm expectation of the score

**Proposition 1.** For the rule u = λ r₂ with 1/2 ≤ λ < 1,
$$\mathbb E_0\,g=\tfrac32\lambda-\pi\int_0^\infty d\,h(d)\,\mathrm d d,\qquad h(d)=\mathbb E\big[(\lambda R_0+\lambda R_1-d)^+\big],$$
where, for a fixed point y at distance d from 0, R₀ = r₂(0;Φ∪{0,y}) and R₁ = r₂(y;Φ∪{0,y}). Both terms are finite (Proposition 2), so E₀|g| < ∞.

*Proof.* E₀ r₂ = ∫₀^∞ P(Φ(B(0,s)) ≤ 1) ds = ∫₀^∞ e^{−πs²}(1+πs²) ds = 1/2 + 1/4 = 3/4. The penalty sum is handled by the bivariate Mecke formula:
E Σ_{y∈Φ} F(y, Φ∪{0}) = ∫_{ℝ²} E F(y, Φ∪{0,y}) dy, applied to F ≥ 0. Then use polar coordinates. ∎

**Joint law of (R₀,R₁).** Fix d = |y| and s,t > 0. Let ℓ = |B(0,s) ∩ B(y,t)| and A = πs² − ℓ, B = πt² − ℓ, U = A+B+ℓ, so U is the area of the union. The event R₀ > s means Φ∪{y} has at most one point in B(0,s) other than 0. If s ≥ d, y is one of them, so Φ(B(0,s)) = 0; if s < d, Φ(B(0,s)) ≤ 1. The same holds for R₁ with t. Write κ₀ = 1{s < d} and κ₁ = 1{t < d}. The counts in the three disjoint regions are independent Poisson variables with means A, B and ℓ. Hence
$$S(s,t):=\mathbb P(R_0>s,\,R_1>t)=e^{-U}\cdot\begin{cases}1&\kappa_0=\kappa_1=0\\ 1+A&\kappa_0=1,\kappa_1=0\\ 1+B&\kappa_0=0,\kappa_1=1\\ (1+A)(1+B)+\ell&\kappa_0=\kappa_1=1.\end{cases}$$
In the last case, either the shared lens is empty and each private region holds at most one point, or the lens holds exactly one point and both private regions are empty.

**Proposition 2.** With c = d/λ,
$$h(d)=\lambda\operatorname{erfc}\!\big(\sqrt\pi\,d/\lambda\big)+\lambda\int_0^{c}S(s,c-s)\,\mathrm ds .$$

*Proof.* For reals X, Y ≥ 0 and c > 0 there is the pointwise identity
$$(\lambda(X+Y)-\lambda c)^+=\lambda\!\int_c^\infty\!\!\mathbf 1\{X>s\}\,ds+\lambda\!\int_c^\infty\!\!\mathbf 1\{Y>t\}\,dt+\lambda\!\int_0^c\!\mathbf 1\{X>s,\ Y>c-s\}\,ds.$$
Check the four cases X ≷ c and Y ≷ c directly. Take expectations with Tonelli. For s ≥ c ≥ d (this uses λ ≤ 1) the marginal is P(R₀ > s) = e^{−πs²}, and ∫_c^∞ e^{−πs²} ds = ½ erfc(√π c). The same holds for R₁. ∎

**Proposition 3 (reduction to one variable).** For 1/2 ≤ λ < 1,
$$\mathbb E_0\,g=B(\lambda):=\tfrac32\lambda-\tfrac14\lambda^3-\pi\lambda^3 J(\lambda),\qquad J(\lambda)=\int_0^1G_\lambda(\sigma)\,d\sigma,$$
$$G_\lambda(\sigma)=\frac{\sqrt\pi}{4}u^{-3/2}+\frac{3\sqrt\pi}{8}m_1u^{-5/2}+\frac{15\sqrt\pi}{16}m_2u^{-7/2},$$
where, with L(σ) the area of the intersection of discs of radii σ and 1−σ at centre distance λ,
a = πσ² − L, b = π(1−σ)² − L and u = a + b + L. The pair (m₁, m₂) is given by:

| piece | σ-range | (κ₀,κ₁) | m₁ | m₂ |
|---|---|---|---|---|
| C10 | [0, (1−λ)/2] (disc σ inside, L = πσ²) | (1,0) | a (= 0) | 0 |
| L10 | [(1−λ)/2, 1−λ] | (1,0) | a | 0 |
| L11 | [1−λ, λ] | (1,1) | u | ab |
| L01 | [λ, (1+λ)/2] | (0,1) | b | 0 |
| C01 | [(1+λ)/2, 1] (disc 1−σ inside, L = π(1−σ)²) | (0,1) | b (= 0) | 0 |

*Proof.* The erfc term contributes π∫₀^∞ d·λ·erfc(√π d/λ) dd = λ³/4, using ∫₀^∞ x erfc(αx) dx = 1/(4α²). In the remaining double integral, substitute (d,s) ↦ (s,t) with d = λ(s+t). The Jacobian is λ, so
π∫₀^∞ d·λ∫₀^{d/λ} S ds dd = πλ³ ∫∫_{s,t>0} (s+t) S(s,t; d=λ(s+t)) ds dt.
Next write s = ρσ and t = ρ(1−σ), so that ds dt = ρ dρ dσ. All three discs scale with ρ, so ℓ = ρ²L(σ), A = ρ²a, B = ρ²b and U = ρ²u. Also κ₀ = 1{σ < λ} and κ₁ = 1{1−σ < λ}, which do not depend on ρ.

The Poisson weight is a polynomial in ρ²: 1 + m₁ρ² + m₂ρ⁴, where (1+A)(1+B)+ℓ = 1 + ρ²(a+b+L) + ρ⁴ab. Using ∫₀^∞ ρ^{2k+2}e^{−uρ²} dρ = Γ(k+3/2)/(2u^{k+3/2}) for k = 0, 1, 2 gives G_λ. Internal containment of the smaller disc happens exactly when λ ≤ |1−2σ|. External tangency never happens, because λ < 1 = s+t. Since u ≥ π max(σ,1−σ)² ≥ π/4, G_λ is bounded and every integral above is finite. ∎

Proposition 3 together with Lemma 2 gives β₂ ≥ B(λ) for every λ ∈ [1/2,1). Floating-point quadrature gives B(1/2) = 0.6303772 and the maximiser λ* ≈ 0.5564687 with B(λ*) ≈ 0.6430166. These numbers are not used in the proof; the certified values are in Section 5.

## 4. Geometry of the lens, and a rigorous cell rule

**Lemma 4.** On the lens pieces (1−λ)/2 ≤ σ ≤ (1+λ)/2, with s = σ and t = 1−σ,
$$L=s^2\alpha_1+t^2\alpha_2-\tfrac12\sqrt{(-\lambda+s+t)(\lambda+s-t)(\lambda-s+t)(\lambda+s+t)},\quad \cos\alpha_1=\frac{\lambda^2+s^2-t^2}{2\lambda s},\ \cos\alpha_2=\frac{\lambda^2+t^2-s^2}{2\lambda t},$$
and both cosines lie in [−1,1]. Moreover
$$\frac{dL}{d\sigma}=2\sigma\alpha_1-2(1-\sigma)\alpha_2 ,$$
which is continuous on [0,1] (it equals 2πσ on C10 and −2π(1−σ) on C01).

*Proof.* On these pieces |s−t| ≤ λ ≤ s+t, so s, t and λ satisfy the triangle inequalities, the cosines lie in [−1,1], and the formula is the usual area of two circular segments. The derivative of the area of B(0,s) ∩ B(y,t) in s is the length 2sα₁ of the arc of ∂B(0,s) inside B(y,t), and likewise in t. With s = σ and t = 1−σ the chain rule gives the formula. At σ = (1−λ)/2 one has α₁ = π and α₂ = 0, which matches 2πσ, and the case σ = (1+λ)/2 is symmetric. ∎

Hence G is C¹ on each piece. G′ is obtained by the product and chain rules from L, L′, a′ = 2πσ − L′, b′ = −2π(1−σ) − L′ and u′ = 2πσ − 2π(1−σ) − L′. No derivative of arccos is involved.

**Lemma 5 (cell rule).** If G is C¹ on [p,q], with w = q−p and m = (p+q)/2, then
$$\int_p^q G\ \le\ w\,G(m)+\frac{w^2}{8}\Big(\sup_{[p,q]}G'-\inf_{[p,q]}G'\Big).$$

*Proof.* ∫_p^q G = wG(m) + ∫₀^{w/2}[G(m+h)+G(m−h)−2G(m)] dh, and the bracket equals ∫₀^h (G′(m+τ)−G′(m−τ)) dτ ≤ h·(sup G′ − inf G′). ∎

## 5. The certificate

[`results/cert_main_0.643016.json`](results/cert_main_0.643016.json) fixes λ = 1113/2000 and claim = 80377/125000. It also lists 10 000 cells: each of the five pieces is split into 2000 equal cells, and every cell carries a piece label and a rational upper bound c_k for ∫_cell G. Each verifier checks the following.

1. 1/2 ≤ λ < 1, and the cells partition [0,1] exactly, in order, with no gaps or overlaps. Arithmetic is exact rational.
2. Each cell lies inside one piece of Proposition 3, and its label equals that piece's label. This fixes (κ₀, κ₁) and the containment or lens formula.
3. Its own rigorous enclosure of ∫_cell G is at most c_k.
4. 3λ/2 − λ³/4 − πλ³ Σ c_k ≥ claim, rigorously.

The two verifiers compute step 3 differently.

* Verifier A ([`verify/verify_flint.py`](verify/verify_flint.py), Arb at 192 bits) uses Lemma 5 on every cell. It encloses G(m) with a point ball and G′ with a ball over the whole cell, using a hand-written derivative formula. The cosine arguments use the law of cosines exactly as in Lemma 4. The arccos and square root are evaluated at the clamped endpoints of the argument enclosure, which is valid by monotonicity and by the range statement of Lemma 4.
* Verifier B ([`verify/verify_mpmath.py`](verify/verify_mpmath.py), mpmath.iv at 160 bits with exact fractions) uses forward-mode interval dual numbers instead of the hand-written G′. It uses the simplified cosines (λ²+2σ−1)/(2λσ) and (λ²+1−2σ)/(2λ(1−σ)), with acos x = atan2(√(1−x²), x) at the endpoints. On the containment pieces, where G = 1/(4π(1−σ)³) and G = 1/(4πσ³) respectively, it uses the exact antiderivative instead of Lemma 5.

Results (logs in `results/`):

| quantity | value |
|---|---|
| listed Σ c_k | 0.274544346047… |
| verifier A's own enclosure sum | 0.274544237672… |
| verifier B's own enclosure sum | 0.274544264453… |
| float quadrature of J(1113/2000) | 0.274544191433 |
| certified B(1113/2000) ≥ | **0.643016472106019558…** |
| claim | 0.643016 |

A second certificate, [`results/cert_calib_half_0.6303.json`](results/cert_calib_half_0.6303.json), certifies B(1/2) ≥ 0.6303 with 4000 cells. That is the unoptimised rule u = r₂/2, and it already exceeds 0.6277.

**Negative controls** ([`results/controls.log`](results/controls.log)). Both verifiers reject each of ten mutated certificates:

* a claim above the certified value (0.643017);
* a claim above the true value (0.6431);
* one cell bound lowered by 1% below the true cell integral;
* one L11 cell relabelled L10, which drops a Poisson weight;
* every lens cell relabelled as a case that ignores the second point (L00), the analogue of an infeasible dual;
* the last 20 cells near σ = 1 removed (missing tail);
* a gap in the middle;
* a cell straddling the breakpoint 1−λ;
* λ changed to 14/25 without recomputing;
* λ = 1.

## 6. Calibration and independent checks (not part of the proof)

* **BHH.** E r₁ = Γ(3/2)/√π = 1/2 and E r₂ = Γ(5/2)/√π = 3/4, so ½(E r₁ + E r₂) = 5/8. This is evaluated in Arb in [`results/calibration.json`](results/calibration.json).
* **Gaudio–Jaillet.** Their Theorem 4 is 5/8 + ½·19/10368 + ½·(3072√2−4325)/5376 = 0.627727. We evaluated the closed form, and re-integrated their two triple integrals (Lemmas 4 and 5 of [GJ2020]) by independent numerical quadrature ([`results/calibration.json`](results/calibration.json)).
* **The reduction.** The 1-D formula for B(λ) agrees to about 10⁻¹² with a separate 2-D quadrature of Proposition 2, done in the variables (d,s) without the σ-substitution ([`results/calibration.json`](results/calibration.json)).
* **Monte Carlo** ([`results/mc_big.log`](results/mc_big.log)). Twelve independent tori of area 2·10⁶ with 2·10⁶ uniform points each give a mean score of 0.643102 ± 0.000059 (s.e.) per point at λ = 0.5565, and a BHH count of 0.625084 ± 0.000063. The paired difference, 0.0180176, agrees with the exact difference B(0.5565) − 5/8 = 0.0180166.
* **Instance-level relaxations** ([`results/empirical.json`](results/empirical.json)). On tori and squares with 5·10³ to 4·10⁴ points, the instance's own dual value, the fractional 2-matching LP, the integer 2-factor, the subtour-component LP and a 2-opt tour are recorded per point. As expected, dual ≤ LP ≤ 2-factor ≤ subtour LP ≤ tour. The fractional 2-matching LP is about 0.686 per point, so the certified 0.643016 sits well inside what the degree relaxation can give. The LPs and the 2-factor are restricted to the 12-nearest-neighbour graph, and the 2-opt tour is only a heuristic upper bound.

  | instance | dual (u = 0.5565 r₂) | 2-matching LP | 2-factor | subtour-component LP | 2-opt tour |
  |---|---|---|---|---|---|
  | torus, n = 5 000 | 0.6450 | 0.6856 | 0.6901 | 0.7057 | 0.7619 |
  | torus, n = 20 000 | 0.6439 | 0.6846 | – | 0.7054 | 0.7674 |
  | square, n = 10 000 | 0.6469 | 0.6892 | 0.6943 | 0.7113 | 0.7818 |
  | square, n = 40 000 | 0.6449 | 0.6859 | – | 0.7074 | 0.7694 |

## 7. Remarks

* Why this beats the nearest-neighbour arguments: the BHH count is the special case u = r₂/2 after the slack (α+β)⁺ ≤ α⁺+β⁺ is thrown away (Remark in Section 1). The Lagrangian keeps that slack, and the slack is exactly where the nearest-neighbour conflicts live: a point that is the nearest neighbour of a point that is not its own nearest neighbour. Lemma 1 does all the accounting mechanically, so there is no double counting of the kind corrected in [GJ2020].
* Locality is what limits the method. In Monte Carlo, fitting richer local rules (piecewise-linear in r₂, linear in r₁,…,r₅) gains only about 0.004 more, while the fractional 2-matching optimum is about 0.686.
* Subtour constraints are not used. Adding moat variables y_S ≥ 0 to Lemma 1 keeps it valid (2Σu + 2Σy_S − Σ_e(u_x+u_y+Σ_{S:e∈δ(S)} y_S − |e|)⁺). It is a natural next step.

## 8. Replay

From this directory, with a Python that has python-flint 0.9.0 and mpmath 1.4.1:

```sh
sh verify/replay.sh
```

The script runs both verifiers on both certificates and the negative controls, then checks `results/SHA256SUMS`. It needs no solver and no network. The certificate generator is [`src/make_cert.py`](src/make_cert.py); it is not trusted by the verifiers.

## References

- [BHH1959] J. Beardwood, J. H. Halton, J. M. Hammersley, The shortest path through many points, Proc. Cambridge Philos. Soc. 55 (1959) 299–327.
- [GJ2020] J. Gaudio, P. Jaillet, An improved lower bound for the Traveling Salesman constant, Oper. Res. Lett. 48 (2020) 67–70, arXiv:1907.02390.
- [S2015] S. Steinerberger, New bounds for the traveling salesman constant, Adv. Appl. Probab. 47 (2015) 27–36.
- [F1955] L. Few, The shortest path and the shortest road through n points, Mathematika 2 (1955) 141–144.
- G. Last, M. Penrose, Lectures on the Poisson Process, Cambridge Univ. Press, 2017 (Mecke formula, Thm. 4.1 and 4.4).
