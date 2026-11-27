# C₄₁b ≤ 433/250 = 1.732 (ambidextrous moving sofa)

**Theorem.** Every ambidextrous moving sofa has area at most 433/250 = 1.732. So
C₄₁b ≤ 1.732. This is below √3 ≈ 1.7320508 and below the previous bound
2√2 − 1 ≈ 1.8284271 [Pat2026]. Romik's sofa (area 1.6449552…) stays below it.

The proof has two parts. A short geometric reduction (§1–§3) bounds the area by the
supremum of a 7-parameter "two-angles-per-turn" relaxation. A computer-assisted
branch-and-bound (§4–§5) shows that this supremum is below 1.732. That supremum
is ≈ 1.7317237 (numerical maximisation), so the bound is within 3·10⁻⁴ of the
best this relaxation can give. The certificate is checked in exact rational
arithmetic by two independent programs (§6).

## 1. Setting

We use the standard formulation, as in Kallus–Romik [KR2018] and Pat2026. A sofa
is a compact connected set S ⊂ ℝ² (the definition in C₄₁a). It moves rigidly
through a Z-shaped corridor of width 1. The corridor has a left 90° turn and then
a right 90° turn, and the turns are far apart.

All rotations are counter-clockwise. R_φ is the rotation by φ. "Orientation θ" means
the sofa has turned by θ (counter-clockwise) from its orientation in the entry arm.

Fix the following sets:

* H = ℝ × [0,1], the horizontal strip;
* V = [0,1] × ℝ, the vertical strip;
* L₁ = {X ≤ 1, Y ≥ 0} \ {X < 0, Y > 1}. This is the first corner (arm from the left,
  turning up). It equals {X ≤ 1, 0 ≤ Y ≤ 1} ∪ {0 ≤ X ≤ 1, Y ≥ 0};
* L₂ = {X ≥ 0, Y ≤ 1} \ {X > 1, Y < 0}. This is the second corner translated to the
  origin (arm from below, turning right). Note L₂ = (1,1) − L₁.

Suppose the sofa occupies R_θ(S) + p and this set lies in a corridor piece C. Then
S ⊂ R_{−θ}(C) + v with v = −R_{−θ}p. This is the frame of the sofa. In that frame:

**Definition (standard formulation).** S is an *ambidextrous sofa* if there are
β₁, β₂ ∈ [0, π/2] with e := β₁ − β₂ such that (after a rigid motion of S):

1. S ⊂ H (entry arm, orientation 0);
2. for every θ ∈ [0, β₁] there is v with S ⊂ v + R_{−θ}(L₁) (first turn);
3. S ⊂ v + R_{−β₁}(V) for some v (middle arm, orientation β₁);
4. for every θ ∈ [e, β₁] there is w with S ⊂ w + R_{−θ}(L₂) (second turn, rotating
   back clockwise);
5. S ⊂ w + R_{−e}(H) for some w (exit arm, orientation e).

The monotone-rotation model (rotation by at most 90° in each turn) gives these
conditions directly. For **non-monotone** motions the conditions still hold, by the
intermediate value theorem. Suppose that while the sofa is near the first corner
its orientation varies continuously from 0 to β₁. Then every θ ∈ [0, β₁] is
attained at some moment, and at that moment condition 2 holds. The same goes for
the second corner. The proof below uses only conditions 1–5 for a finite set of
angles θ. It never uses the order in which the angles are attained, or that the
translations v(θ) depend continuously on θ. So the theorem holds for any
continuous motion whose net rotations are β₁ and −β₂ with β₁, β₂ ∈ [0, π/2],
monotone or not.

## 2. Reduction to a finite relaxation

Let c₃ = 4/5, s₃ = 3/5. Let θ₋ = arcsin(3/5) ≈ 36.87° and θ₊ = arccos(3/5) ≈ 53.13°.
These angles have rational cosine and sine.

**Lemma 1 (two strips).** Two strips of width 1 whose directions meet at angle
α ∈ (0, π/2] intersect in a parallelogram of area 1/sin α.

**Case A: β₁ < θ₊.** By 1 and 3, S ⊂ H ∩ (v + R_{−β₁}V). The second strip has direction
(sin β₁, cos β₁), which meets the horizontal at angle π/2 − β₁. So
area(S) ≤ 1/cos β₁ < 1/cos θ₊ = 5/3.

**Case B: e > θ₋.** By 1 and 5, S ⊂ H ∩ (w + R_{−e}H). Here θ₋ < e ≤ β₁ ≤ π/2, so
area(S) ≤ 1/sin e < 1/sin θ₋ = 5/3.

**Case C: β₁ ≥ θ₊ and e ≤ θ₋.** Then θ₋, θ₊ ∈ [0, β₁] ∩ [e, β₁]. By 1, 2 and 4, S lies in

  F = H ∩ C₁ ∩ C₂ ∩ C₃ ∩ C₄,

where C₁ = v₁ + R_{−θ₋}L₁ and C₃ = v₃ + R_{−θ₊}L₁ (left turn), and
C₂ = w₂ + R_{−θ₊}L₂ and C₄ = w₄ + R_{−θ₋}L₂ (right turn). The vectors v₁, v₃, w₂, w₄
are unknown.

**Proposition (unrestricted continuous motions).** The assumption β₁, β₂ ∈ [0, π/2] is not needed: the same conclusion `area(S) ≤ max(5/3, area(F))` holds for *every* continuous rigid motion of a compact connected set S through a Z-shaped corridor whose corners are separated by more than diam(S), allowing arbitrary net rotations, non-monotone turning, rotation in the middle arm, or backing up.

*Proof.* First, for any v ∈ ℝ² and any (i, φ) ∈ {1, 2} × {−π/4, 3π/4}, `area(H ∩ (v + R_{−φ}(L_i))) = √2`. Indeed, writing (x′, y′) = q − v, for `L₁` at `φ = −π/4` we have `R_{−π/4}(q − v) = ((x′+y′)/√2, (−x′+y′)/√2) ∈ L₁` iff `min(−y′, y′−√2) ≤ x′ ≤ min(√2−y′, y′)`, so every horizontal slice at height y ∈ [0, 1] has length exactly √2; at `φ = 3π/4` the condition is `max(−√2−y′, y′) ≤ x′ ≤ max(−y′, √2+y′)`, again length √2. Because `L₂ = (1, 1) − L₁` and `−R_{3π/4} = R_{−π/4}`, the two `L₂` cases reduce to the two `L₁` cases up to translation.

Now suppose `area(S) > 5/3` (in particular `area(S) > √2`). Choose the sofa frame so `S ⊂ H` at orientation `θ(t₀) = 0` in the entry arm, and let `t₃` be a time when the sofa lies completely in the exit arm `H`. Since the corners are separated by more than `diam(S)`, at every `t ∈ [t₀, t₃]` the moved sofa lies in `L₁` or in `L₂` (or both, in `V`). Hence `θ(t)` can never equal `−π/4` or `3π/4`, so `θ(t) ∈ (−π/4, 3π/4)` for all `t ∈ [t₀, t₃]`. Fix a horizontal cut `Y = M₁` midway along `V` at distance `> diam(S)` from both corners; let `t₁` be the first time the sofa meets `{Y ≥ M₁}` and `t₂` the last time before `t₃` it meets `{Y ≤ M₁}`. Then the sofa stays inside `L₁` on `[t₀, t₁]`, inside `L₂` on `[t₂, t₃]`, and lies completely inside `V` at both `t₁` and `t₂`. Because `area(H ∩ (v + R_{−θ}(V))) = 1/|cos θ|`, having `area(S) > 5/3` with `θ ∈ (−π/4, 3π/4)` forces `θ(t₁), θ(t₂) ∈ (θ₊, π − θ₊)`. Likewise `area(H ∩ (w + R_{−θ}(H))) = 1/|sin θ|` at `t₃` with `θ(t₃) ∈ (−π/4, 3π/4)` and `3π/4 < π − θ₋` forces `θ(t₃) ∈ (−π/4, θ₋)`. By the intermediate value theorem, `θ(t)` attains both `θ₋` and `θ₊` on `[t₀, t₁]` (in `L₁`) and on `[t₂, t₃]` (in `L₂`), giving `S ⊂ F`. ∎

**Coordinates of a corridor.** For an angle with cos c, sin s put n₁ = (c, −s),
n₂ = (s, c), u = n₁·q and w = n₂·q. Then R_θ q = (u, w), so
v + R_{−θ}L₁ = {u ≤ A+1, w ≥ B} \ {u < A, w > B+1}, where A = n₁·v and B = n₂·v.
Its *outer corner* is the point P = (x, h) with u = A+1 and w = B. Thus
A + 1 = c x − s h and B = s x + c h.

* An **L-type** (left-turn) corridor with outer corner (x, h) is
  {n₁·q ≤ cx − sh, n₂·q ≥ sx + ch} \ {n₁·q < cx − sh − 1, n₂·q > sx + ch + 1}.
  Its outer cone opens upward, because −n₁ and n₂ both have positive y-component.
* An **R-type** (right-turn) corridor, v + R_{−θ}L₂, has outer corner (x, h) and is
  {n₁·q ≥ cx − sh, n₂·q ≤ sx + ch} \ {n₁·q > cx − sh + 1, n₂·q < sx + ch − 1}.
  Its outer cone opens downward.

These formulas are exact for c, s ∈ {3/5, 4/5}.

**Normalisation.** Translating everything by (t, 0) preserves H and area(F). So we may
put the outer corner of C₁ at x = 0. The parameters are
p = (h₁, x₂, h₂, x₃, h₃, x₄, h₄) ∈ ℝ⁷. The constraint order is
C₁ = L(θ₋), C₂ = R(θ₊), C₃ = L(θ₊), C₄ = R(θ₋).

## 3. The compact parameter domain

**Lemma 2 (heights).** Let C be L-type with outer corner height h.

* If h > 1 then C ∩ H = ∅.
* If h < −(s+c) then C ∩ H is the disjoint union of two closed sets. These are the
  arm-bands {u ≤ A, B ≤ w ≤ B+1} ∩ H and {A ≤ u ≤ A+1, w ≥ B} ∩ H, with areas
  ≤ 1/s and ≤ 1/c.

The same holds for R-type with h < 0 (empty) and h > 1 + s + c (split).

*Proof.* The outer cone lies in {y ≥ h}. C is the union of the two arm sets above.
They meet only in the segment {u = A, B ≤ w ≤ B+1}. That segment lies at heights
≤ y_in = h + s + c, the height of the inner corner. When y_in < 0 the segment misses
H. Each arm-band is a strip of width 1 at angle θ or π/2 − θ to the horizontal, so
Lemma 1 gives its area inside H. ∎

S is connected. So in the split case S lies in a single arm-band, and
area(S) ≤ max(1/s, 1/c) = 5/3. (This is the only place connectedness is used.)
Hence, unless area(S) ≤ 5/3, every L-type height lies in [−(s+c), 1] = [−7/5, 1] and
every R-type height lies in [0, 1+s+c] = [0, 12/5].

**Lemma 3 (horizontal positions).** For heights in these ranges, an L-type corridor
with corner x meets H inside x ∈ [x − (1+s+c)c/s, x + (1+s+c)s/c]. An R-type meets H
inside [x − (1+s+c)s/c, x + (1+s+c)c/s]. All these offsets are 16/5 or 9/5. Since
F ⊂ H ∩ {x ∈ E₁ ∩ E_k}, we have area(F) ≤ |E₁ ∩ E_k|.

With x₁ = 0, if x_k > 5 then E₁ ∩ E_k = ∅. If x_k < −5 then
|E₁ ∩ E_k| ≤ −5 + 16/5 + 16/5 = 7/5. ∎

**Conclusion of §1–§3.**
area(S) ≤ max(5/3, sup_{p ∈ 𝒟} area F(p)), with

  𝒟 = [−7/5, 1] × ([−5,5] × [0,12/5]) × ([−5,5] × [−7/5,1]) × ([−5,5] × [0,12/5]).

## 4. Upper bounds for area F over a box

Let P ⊂ 𝒟 be a box with centre p₀ and half-widths r_d.

**Lemma 4 (fattening).** Write each corridor as (outer cone) \ (open inner quadrant).
Over P:

* replace each outer half-plane by its loosest translate, taking the maximum of its
  affine offset over P;
* replace each inner quadrant by the intersection over P of its translates. This is
  again an open quadrant, with offsets taken at the opposite extreme.

Every F(p), p ∈ P, lies in the resulting region F̂(P). So area F(p) ≤ U_fat := area F̂(P).

U_fat is the area of a convex polygon minus a union of quadrants. It is computed
exactly, either by splitting into convex pieces or by inclusion–exclusion.

**Lemma 5 (arm pieces).** Each corridor is the union of two closed convex arms that
overlap only in a segment:

* L-type: {u ≤ A, B ≤ w ≤ B+1} and {A ≤ u ≤ A+1, w ≥ B};
* R-type: {u ≥ A'+1, B'−1 ≤ w ≤ B'} and {A' ≤ u ≤ A'+1, w ≤ B'}, where A' = cx − sh
  and B' = sx + ch.

Each arm is the intersection of three half-planes n·q ≤ o(p), whose offsets o are
affine in p. So area F(p) = Σ_σ a_σ(p), where for σ ∈ {0,1}⁴,
P_σ(p) = H ∩ ⋂_k (arm σ_k of C_k) and a_σ = area P_σ. Each P_σ(p) is a convex polygon.

**Lemma 6 (Brunn–Minkowski tangent bound).** Fix σ and suppose a₀ = a_σ(p₀) > 0. Build
γ ∈ ℝ⁷ as follows. For each edge E of the polygon P_σ(p₀), pick any one of the
defining lines n_i·q = o_i(p₀) that contains E, and add |E|·∇o_i to γ. Then for every p:

  a_σ(p) ≤ a₀ + γ·(p−p₀) + (γ·(p−p₀))² / (4a₀).

*Proof.* The set {(q,p) : q ∈ H, n_i·q ≤ o_i(p) ∀i} ⊂ ℝ² × ℝ⁷ is convex and its
section at p is P_σ(p). By Brunn's concavity principle (Brunn–Minkowski),
f = √a_σ is concave where the section is non-empty.

For a polygon with non-empty interior, the one-sided derivative of the area under an
offset perturbation o + tη is Σ_E |E| · min_{i ∈ I(E)} η_i. Here I(E) is the set of
defining lines that contain the edge E. To see this, drop the constraints that are
slack on the polygon. Among constraints with the same normal and the same offset,
only the smallest perturbation matters. Then move the remaining lines one at a time:
moving a line by ε changes the area by ε·(its edge length) + O(ε²), and a line that
touches only at a vertex contributes O(ε²). With η = Dₚo·δ, the choice i(E) ∈ I(E)
gives a′(p₀; δ) ≤ γ·δ.

Concavity of f gives f(p) ≤ f(p₀) + f′(p₀; p − p₀) ≤ √a₀ + γ·(p−p₀)/(2√a₀).
Square this when the right-hand side is ≥ 0. Otherwise p lies outside the support,
a_σ(p) = 0, and the claimed right-hand side is a square, hence ≥ 0. ∎

**Lemma 7 (joint bound).** Let 𝒮 be any set of σ with a_σ(p₀) > 0. For each σ let
m_σ = Σ_d |γ_{σ,d}| r_d. Let fat_σ be the area of P_σ with each of its half-planes
loosened to its maximum offset over P. Then for all p ∈ P:

  area F(p) ≤ U_tan := Σ_{σ∈𝒮} (a_σ(p₀) + m_σ²/(4a_σ(p₀))) + Σ_{σ∉𝒮} fat_σ
                       + Σ_d |Σ_{σ∈𝒮} γ_{σ,d}| r_d.

*Proof.* Sum Lemma 6 over 𝒮 and use |γ_σ·(p−p₀)| ≤ m_σ. Use a_σ(p) ≤ fat_σ for the
rest. The linear terms combine into (Σ_𝒮 γ_σ)·(p−p₀) ≤ Σ_d |Σ_𝒮 γ_{σ,d}| r_d. ∎

Summing the gradients before taking absolute values lets the contributions of the
lines u = A that cut each corridor into its two arms cancel. This cancellation makes
the bound effective. Any choice of 𝒮, and any edge-to-line assignment, gives a valid
bound. The programs search over 𝒮 using floating point only as a guide; the value
used is always computed exactly.

## 5. Branch and bound

The root box 𝒟 is bisected recursively. The certificate is the bisection tree in
preorder: one byte per node, 0 = leaf, d+1 = "bisect coordinate d at its midpoint,
lower half first". All box endpoints are therefore exact rationals.

The claim to check is: **for every leaf box P, min(U_fat(P), U_tan(P)) < 433/250**.
Here the tangent point p₀ is the exact centre of P. The edge-to-line choice is the
supporting line with the smallest Σ |∂o/∂p_d| r_d (ties: first). 𝒮 is searched as
described above.

Given this claim, sup_{𝒟} area F < 433/250. With §2–§3,

  area(S) ≤ max(5/3, 433/250) = 433/250. ∎

Certificate statistics: 7,186,931 nodes, 3,593,466 leaves; the gzip tree file is listed in
`results/SHA256SUMS`.

## 6. Verification

Two programs check everything in §5, plus the side conditions of §2–§3:

* c² + s² = 1 for every angle;
* 1/cos θ ≤ T and 1/sin θ ≤ T for every angle (Cases A and B and the split case);
* T ≥ 5/3;
* the root box equals 𝒟 as given by Lemmas 2 and 3.

The two programs share no code:

* `verify/verifier1.py`: Python with python-flint exact rationals (`fmpq`). U_fat is
  computed by recursive splitting into convex pieces. Parallel workers each re-walk
  the whole tree.
* `verify/verifier2.c`: C with GMP exact rationals (`mpq_t`). U_fat is computed by
  inclusion–exclusion over the quadrants. It has its own JSON, gzip (zlib) and
  SHA-256 code, and a structural counting pass over the tree before the traversal.

Both reject the negative controls in `verify/negative_controls.sh`:

* a claimed bound below the supremum of the relaxation;
* a claimed bound slightly below the certified one;
* a truncated tree;
* a subtree collapsed into a leaf (missing boxes);
* a changed split coordinate;
* a turn type flipped from L to R;
* an angle that is not a unit vector;
* a corrupted hash.

## 7. Calibration and sanity checks (`calibration/`)

* **Pat2026 reproduced.** For the one-angle relaxation (45° in each turn), numerical
  maximisation gives 1.8284271247. An explicit configuration (corners (0, ½−√2) and
  (0, ½+√2)) has area equal to 2√2 − 1 to 35 digits, in 40-digit arithmetic. The same
  branch-and-bound engine closes the 45° relaxation at T = 1.8285 (floating point). The
  explicit configuration shows that no T < 2√2 − 1 is possible there.
* **Our relaxation is nearly tight.** An explicit configuration of the 4-corridor
  relaxation has area 1.7317237 (high-precision evaluation). So 1.732 is within
  3·10⁻⁴ of the best bound this relaxation can give.
* **Romik's sofa.** The closed form
  ∛(3+2√2) + ∛(3−2√2) − 1 + arctan(½(∛(√2+1) − ∛(√2−1))) = 1.6449552184…
  is below 1.732, as it must be.
* **More angles.** With three angles per turn inside the window [θ₋, θ₊] (adding
  arcsin(20/29) and arccos(20/29)), the best configuration found by search has exact area
  1.72194. So a third angle per turn could improve the bound by at most about 0.01. All
  these values stay above Romik's 1.64496, as they must.

## Scope and remarks

* **What is assumed.**
  * The sofa is connected (as in C₄₁a), used only in the split case of Lemma 2.
  * No restriction on the rotation angle or monotonicity is needed: the Proposition in §2 removes the ≤ 90° assumption via the √2 horizontal-slice bound at −45° and 135° (the standard ≤ 90° formulation is covered a fortiori).
  * Monotonicity of the rotation is **not** needed: see the remark after the
    definition.
* **Why the window.** Partial rotations (β₁ < π/2 or β₂ < π/2) are handled by Cases A
  and B. That requires every angle used to lie in [θ₋, θ₊], which is where 1/sin and
  1/cos are ≤ 5/3. Angles outside the window would need a parametric treatment of
  β₁ and β₂.
* **Why two angles per turn.** With one angle per turn, the best possible value is
  2√2 − 1 (Pat2026). With two angles per turn the relaxation's supremum drops to
  ≈ 1.73172. A third angle per turn inside the window could gain at most about 0.01
  (see §7), at the cost of 11 parameters instead of 7.

## References

* [KR2018] Y. Kallus, D. Romik, Improved upper bounds in the moving sofa problem, Adv. Math. 340 (2018).
* [Pat2026] V. Patankar, The ambidextrous moving sofa has area at most 2√2−1 (2026).
* [Romik2016] D. Romik, Differential equations and exact solutions in the moving sofa problem, Exp. Math. 27 (2018); arXiv:1606.08111.
* Brunn's concavity principle: R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd ed., Thm. 7.1.1 and §7.1.
