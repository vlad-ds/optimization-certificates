# A certified lower bound for the Erdős minimum overlap constant: C_1b ≥ 0.38059

This file is self-contained. Every step is derived from the definition, and every inequality the computer
checks is stated exactly. The certificate is `cert_C1b_0p38059.json`, and the two independent verifiers are in `certify/`.

## 0. The constant and its conventions

Let 𝒜 be the set of measurable f : [-1,1] → [0,1] with ∫_{-1}^{1} f = 1. Put g = 1 − f on [-1,1], and
extend both f and g by 0 outside [-1,1]. Equivalently, g = 1_{[-1,1]} − f on ℝ. Define

  M(x) = M_f(x) = ∫_{-1}^{1} f(t) g(x+t) dt,  x ∈ ℝ,   Ω(f) = sup_{x∈[-2,2]} M(x),

and C_1b = inf_{f∈𝒜} Ω(f). This is exactly
* the definition on the teorth/optimizationproblems page `constants/1b.md` (sup over x ∈ [-2,2] of
  ∫_{-1}^{1} f(t)g(x+t)dt, with f+g = 1 on [-1,1], ∫f = 1, and zero extension);
* White's (1.1)/(2.1) in arXiv:2201.05704 (the same f, g, M, with support [-1,1] and shift g(x+t));
* Kim–Pilanci's (8) in arXiv:2606.31182 (C_6.5 = inf_f max_{t∈[-2,2]} ∫_{-1}^{1} f(x)g(x+t)dx).

We do not use support [0,2]. Everything here lives on [-1,1] for f and on [-2,2] for M.

Basic facts. M is continuous and vanishes for |x| ≥ 2. Also 0 ≤ M ≤ Ω on [-2,2], and ∫M = ∫f·∫g = 1.

Notation for linear functionals of f (all integrals over [-1,1]):

  E = ∫ t f(t) dt,  m₂ = ∫ t² f(t) dt,  A_m = ∫ f(t) cos(w_m t) dt,  B_m = ∫ f(t) sin(w_m t) dt,  w_m = πm/2.

In White's notation, c₁ = A₂ and d₁ = B₂. Note that w₂ = π.

## 1. Symmetry reduction and the parameter domain

**Lemma 1.** Let f̃(t) = f(−t) and f* = 1 − f on [-1,1]. Both lie in 𝒜, and M_{f̃}(x) = M_{f*}(x) = M_f(−x).
Hence Ω(f̃) = Ω(f*) = Ω(f).

*Proof.* The complement of f̃ is g̃(s) = g(−s), so
M_{f̃}(x) = ∫ f(−t) g(−x−t) dt = ∫ f(s) g(s−x) ds = M_f(−x) (substituting s = −t). For f*, the complement of f* is f, so
M_{f*}(x) = ∫ g(t) f(x+t) dt = ∫ f(s) g(s−x) ds = M_f(−x). ∎

Under these maps: (E, A₂, B₂) ↦ (−E, A₂, −B₂) for f̃, and ↦ (−E, −A₂, −B₂) for f*, because
∫cos(πt) = ∫sin(πt) = ∫t = 0 over [-1,1]. The composite f̃* gives (E, −A₂, B₂). So for every f ∈ 𝒜 there is an
f′ ∈ {f, f̃, f*, f̃*} with Ω(f′) = Ω(f), E(f′) ≥ 0 and A₂(f′) ≥ 0. The `sanity_check.py` script checks this numerically.

**Lemma 2 (bathtub).** For Φ ∈ L¹[-1,1], every λ ∈ ℝ and every f ∈ 𝒜:
  ∫ fΦ ≥ λ − ∫ (λ − Φ)₊  and  ∫ fΦ ≤ λ + ∫ (Φ − λ)₊.
*Proof.* ∫fΦ = λ∫f + ∫ f(Φ−λ), and 0 ≤ f ≤ 1 gives f(Φ−λ) ≥ −(λ−Φ)₊ and f(Φ−λ) ≤ (Φ−λ)₊. ∎

Taking Φ = t, ±cos πt and ±sin πt gives E ≤ ∫_0^1 t = 1/2 and |A₂|, |B₂| ≤ ∫_{-1/2}^{1/2} cos πt = 2/π.
So the reduced domain is

  D = [0, 1/2] × [0, a] × [−a, a],  a = 0.6366197733567190 (a decimal with a > 2/π; checked in arb).

## 2. The master inequality on a box

**Lemma 3 (decomposition).** M = F₁ − R, where
  F₁(x) = ∫_{-1}^{1} f(t) 1_{[-1,1]}(x+t) dt,  R(x) = ∫ f(t) f(x+t) dt.
R is ≥ 0 and even (R(−x) = ∫f(t)f(t−x)dt = ∫f(s+x)f(s)ds), and R = 0 for |x| ≥ 2.
*Proof.* g(x+t) = 1_{[-1,1]}(x+t) − f(x+t). ∎

**Lemma 4 (Fubini).** For ψ ∈ L^∞[-2,2], ∫_{-2}^{2} ψ F₁ = ∫_{-1}^{1} f(t) Ψ₁(t) dt with
Ψ₁(t) = ∫_{-1-t}^{1-t} ψ(x) dx. (For t ∈ [-1,1] the window [−1−t, 1−t] lies in [-2,2].)

**Lemma 5 (quadratic form of R).** Let κ(x) = k₀ + βx² + Σ_{m=1}^{K} k_m cos(w_m x). Then
  ∫_{-2}^{2} κ R = k₀ + β(2m₂ − 2E²) + Σ_m k_m (A_m² + B_m²).
*Proof.* ∫κR = ∬ f(t) f(s) κ(s−t) ds dt, since s − t ∈ [-2,2]. Now 1 ↦ (∫f)² = 1, and
(s−t)² ↦ 2m₂·1 − 2E². Finally cos(w(s−t)) = cos ws cos wt + sin ws sin wt ↦ A² + B². ∎

**Certificate data for a box** 𝔅 = [e₁,e₂] × [p₁,p₂] × [q₁,q₂] (for E, A₂, B₂):
* a grid y_k = −2 + k h, h = 2/N, k = 0..2N, and node values u_k, v_k ≥ 0. Put ψ = u − v, where u and v are the
  piecewise-linear interpolants (so u, v ≥ 0 everywhere);
* reals k₀ and λ; tangent points (e₀ʲ, A₀ʲ_m, B₀ʲ_m) and multipliers b⁺_j ≥ 0, k⁻_{j,m} ≥ 0 for j = 1..T; a secant
  multiplier b⁻ ≥ 0 and k⁺ ≥ 0 (for mode m = 2); box multipliers ν_E ∈ ℝ²₊ and ν ∈ ℝ⁴₊.
* Derived: β = Σ_j b⁺_j − b⁻, and k_m = k⁺·[m=2] − Σ_j k⁻_{j,m}; κ as in Lemma 5.

**Proposition 6 (master inequality).** Let f ∈ 𝒜 with (E, A₂, B₂) ∈ 𝔅. Put U = ∫u. Let
δ ≥ max(0, −min_{x∈[0,2]}(κ(x) − ½(ψ(x)+ψ(−x)))), and I ≥ ∫_{-1}^{1} (λ − Φ′)₊ with Φ′ as below. Then

  Ω(f) ≥ (C − δ + λ − I) / U,

where (all explicit in the data)
  C = −k₀ − 2Σ_j b⁺_j (e₀ʲ)² + 2b⁻e₁e₂ + k⁺(p₁p₂ + q₁q₂) − Σ_{j,m} k⁻_{j,m}((A₀ʲ_m)² + (B₀ʲ_m)²)
      + ν_{E,1}e₁ − ν_{E,2}e₂ + ν₁p₁ − ν₂p₂ + ν₃q₁ − ν₄q₂,
  Φ′(t) = Ψ₁(t) − 2βt² + 4Σ_j b⁺_j e₀ʲ t − 2b⁻(e₁+e₂)t − k⁺((p₁+p₂)cos πt + (q₁+q₂) sin πt)
      + Σ_{j,m} 2k⁻_{j,m}(A₀ʲ_m cos w_m t + B₀ʲ_m sin w_m t) − ν_{E,1}t + ν_{E,2}t − ν₁cos πt + ν₂cos πt − ν₃ sin πt + ν₄ sin πt.

*Proof.* We go step by step. Each step is an inequality valid for every f ∈ 𝒜 with (E,A₂,B₂) ∈ 𝔅.
1. Because 0 ≤ M ≤ Ω and u, v ≥ 0: ΩU = Ω∫u ≥ ∫uM ≥ ∫uM − ∫vM = ∫ψM.
2. Lemmas 3 and 4 give ∫ψM = ∫fΨ₁ − ∫ψR.
3. R is even, so ∫ψR = ∫ ψ_e R with ψ_e(x) = ½(ψ(x)+ψ(−x)). By the definition of δ, κ + δ ≥ ψ_e on [-2,2]
   (both sides are even). With R ≥ 0, this gives ∫ψR ≤ ∫(κ+δ)R = ∫κR + δ(∫f)² = ∫κR + δ.
4. Lemma 5: ∫κR = k₀ + β(2m₂ − 2E²) + Σ k_m(A_m²+B_m²). Hence
   ΩU ≥ ∫fΨ₁ − k₀ − δ − 2βm₂ + 2Σ_j b⁺_j E² − 2b⁻E² − k⁺(A₂²+B₂²) + Σ_{j,m} k⁻_{j,m}(A_m²+B_m²).
5. Convex terms (tangents): E² ≥ 2e₀E − e₀² and A² ≥ 2A₀A − A₀². Concave terms (secants on the box):
   E ∈ [e₁,e₂] ⇒ E² ≤ (e₁+e₂)E − e₁e₂, and similarly A₂² ≤ (p₁+p₂)A₂ − p₁p₂ and B₂² ≤ (q₁+q₂)B₂ − q₁q₂.
6. Subtract the nonnegative box slacks ν_{E,1}(E−e₁), ν_{E,2}(e₂−E), ν₁(A₂−p₁), ν₂(p₂−A₂), ν₃(B₂−q₁), ν₄(q₂−B₂).
   What remains is exactly ΩU ≥ C − δ + ∫ fΦ′, because every term is now linear in f
   (−2βm₂ = ∫f·(−2βt²), and E, A_m, B_m are ∫f·(t, cos, sin)).
7. Lemma 2 gives ∫fΦ′ ≥ λ − ∫(λ−Φ′)₊ ≥ λ − I. Divide by U > 0. ∎

**Lemma 7 (infeasible boxes).** Suppose ν ∈ ℝ⁶₊ and λ satisfy λ + ∫(Φ_ν − λ)₊ + c_ν < 0, where
Φ_ν = (ν₀−ν₁)t + (ν₂−ν₃)cos πt + (ν₄−ν₅)sin πt and c_ν = −ν₀e₁ + ν₁e₂ − ν₂p₁ + ν₃p₂ − ν₄q₁ + ν₅q₂.
Then no f ∈ 𝒜 has (E,A₂,B₂) ∈ 𝔅.
*Proof.* For such f, 0 ≤ Σνᵢ·(box slack i) = ∫fΦ_ν + c_ν ≤ λ + ∫(Φ_ν−λ)₊ + c_ν < 0 by Lemma 2. ∎

## 3. The theorem

**Theorem.** C_1b ≥ 0.38059.

*Proof.* The bundle `cert_C1b_0p38059.json` lists 92 closed boxes. 4 of them carry a Lemma 7 certificate
and the rest carry Proposition 6 data. The checks are:
(i) `check_coverage.py`, in exact rational arithmetic: every box lies in D, the boxes have pairwise disjoint
interiors, and the volumes sum exactly to vol(D). A finite union of closed boxes in D with full volume is
closed and dense in D, so it is all of D.
(ii) Each Lemma 7 certificate is verified with outward rounding.
(iii) Each Proposition 6 certificate yields (C − δ + λ − I)/U > 0.38059, with δ and I rigorous upper bounds.
Now let f ∈ 𝒜. By Lemma 1, replace f by f′ with the same Ω, E ≥ 0 and A₂ ≥ 0. By Lemma 2, (E,A₂,B₂)(f′) ∈ D,
so it lies in some box. Lemma 7 rules out an infeasible box, so the box carries Proposition 6 data and
Ω(f) = Ω(f′) > 0.38059. ∎

Certificate parameters (final bundle): ψ grid N = 700 (h = 2/700), K = 24 cosine modes in κ, boxed mode m = 2 (A₂, B₂), plus E.
The minimum box bound is 0.3805912918 (arb) / 0.3805911274 (iv). Both exceed 0.38059 strictly.

Sanity relation to known values: 0.38059 < 0.3808564712 (the Grad2026 upper bound) and
< 0.38085855031642856 (the Atris exact step-function value). In the box that contains the Atris function,
the certificate's bound is below its score (see the sanity log).

## 4. How the rigorous quantities are computed

All certificate numbers are decimal strings, read as exact rationals.
* U, C, Ψ₁ are exact. ψ is piecewise linear, so P(y) = ∫_{-2}^{y}ψ is piecewise quadratic and Ψ₁(t) = P(1−t) − P(−1−t).
  On each t-cell [−1+kh, −1+(k+1)h], 1−t stays in node cell 2N−1−k and −1−t stays in node cell N−1−k, so Ψ₁ is an
  exact quadratic there.
* I: each t-cell is split into S sub-intervals. On each sub-interval, Φ′ is bounded below rigorously, and
  I accumulates width·(λ − lower bound)₊.
  - Verifier 1 (`certify_arb.py`, python-flint arb, 200 bits) uses the mean-value form. The lower bound is
    Φ′(c) − |Φ″(J)|·r, where Φ″(J) is the arb enclosure of the derivative over the ball J ∋ sub-interval.
  - Verifier 2 (`verify_mpmath.py`, mpmath.iv at 50 digits plus Fractions) keeps the exact quadratic
    (Ψ₁ + polynomial) and replaces the trig part by its first-order Taylor polynomial at the centre, minus
    ½D₂r². Here D₂ = Σ(|c_m|+|s_m|)w_m² is a global bound on the trig part's second derivative. The minimum of
    the resulting quadratic on the sub-interval is taken over the endpoints and the vertex.
* δ: the same two schemes are applied to κ − ψ_e on [0,2]. ψ_e is linear on every node cell, because the
  grid is symmetric.
* Lemma 7 certificates use interval enclosures of Φ_ν over 3000–4000 sub-intervals, in both arithmetics.
* The LP that *finds* the multipliers (HiGHS, floating point) is not trusted. Any multipliers give a valid bound, the
  verifiers recompute everything, and sign conditions (u,v,b,k,ν ≥ 0) are checked exactly.

## 5. Why this beats White (0.379005) and Kim–Pilanci (0.37912)

White's convex program uses the box constraint 0 ≤ f ≤ 1 only through Parseval-type bounds
(Σc_k² + d_k² ≤ 1/2, |c_k| ≤ 2/π, tail estimates). Kim–Pilanci add the Toeplitz conditions 0 ⪯ T_f ⪯ I. Here
the dependence on f is *exact*: after linearisation, every f-dependent term is a linear functional
∫fΦ′, and Lemma 2 (bathtub) minimises it over the full set 𝒜 with no relaxation at all. The only relaxations are:
(a) the autocorrelation R is replaced by an arbitrary nonnegative even measure that is coupled to f through
finitely many exact moment identities (Lemma 5), with M = F₁ − R ∈ [0,Ω];
(b) the concave quadratic terms (E², A₂², B₂²) are replaced by secants, and branch-and-bound over (E, A₂, B₂) controls this.
The convex terms cost nothing: by minimax, several tangent points per mode (cutting planes) recover them.

Numerically, the relaxation value at a tiny box around the Atris function is ≈ 0.38065. This is the ceiling of
the present relaxation. Boxing further modes (m = 1, 3, 4) does not raise it there.

## 6. Reproduction

See `README.md`. The commands are:
```
python3 certify/certify_all.py cert_C1b_0p38059.json --verifier arb
python3 certify/certify_all.py cert_C1b_0p38059.json --verifier iv
python3 certify/negative_controls.py cert_C1b_0p38059.json
```
