import Mathlib

/-!
# Fixed-point complex balls

Adapted from the arithmetic in `C1aLower/Ball.lean`.

A ball `⟨re, im, r⟩` stands for the closed disc of radius `r / 2^64` around
`(re + im i) / 2^64`. Every operation below is computable on `ℤ`/`ℕ` (so `decide +kernel`
evaluates it using GMP-accelerated literals), and comes with a soundness lemma in `ℂ`.
-/

set_option autoImplicit false

open Complex Real

namespace Erdos36Lower.Ball

/-- The scale `2^64`. -/
def SC : ℕ := 18446744073709551616

lemma SC_eq : (SC : ℝ) = 2 ^ 64 := by norm_num [SC]
lemma SC_pos : (0 : ℝ) < SC := by norm_num [SC]

structure CB where
  re : ℤ
  im : ℤ
  r : ℕ
  deriving DecidableEq, Repr

/-- The centre of a ball. -/
noncomputable def CB.c (b : CB) : ℂ := ⟨(b.re : ℝ) / SC, (b.im : ℝ) / SC⟩

/-- Membership `‖z - c‖ ≤ r / 2^64`. -/
def CB.mem (b : CB) (z : ℂ) : Prop := ‖z - b.c‖ ≤ (b.r : ℝ) / SC

/-- `|re| + |im|` of the centre, in units. -/
def CB.l1 (b : CB) : ℕ := b.re.natAbs + b.im.natAbs

lemma norm_le_abs_add_abs (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  have := Complex.norm_le_abs_re_add_abs_im z
  exact this

lemma CB.norm_c_le (b : CB) : ‖b.c‖ ≤ (b.l1 : ℝ) / SC := by
  refine (norm_le_abs_add_abs _).trans ?_
  simp only [CB.c, CB.l1]
  rw [abs_div, abs_div, abs_of_pos SC_pos, ← add_div]
  rw [Nat.cast_add, Nat.cast_natAbs, Nat.cast_natAbs]
  simp

/-- Addition. -/
def CB.add (a b : CB) : CB := ⟨a.re + b.re, a.im + b.im, a.r + b.r⟩

lemma CB.mem_add {a b : CB} {x y : ℂ} (ha : a.mem x) (hb : b.mem y) : (a.add b).mem (x + y) := by
  unfold CB.mem at *
  have : (a.add b).c = a.c + b.c := by
    simp only [CB.add, CB.c]; apply Complex.ext <;> simp <;> ring
  rw [this, show x + y - (a.c + b.c) = (x - a.c) + (y - b.c) by ring]
  refine (norm_add_le _ _).trans ?_
  simp only [CB.add]; push_cast; rw [add_div]; exact add_le_add ha hb

/-- The ball `{n}` for an integer `n`. -/
def CB.ofInt (n : ℤ) : CB := ⟨n * SC, 0, 0⟩

lemma CB.mem_ofInt (n : ℤ) : (CB.ofInt n).mem (n : ℂ) := by
  unfold CB.mem CB.ofInt CB.c
  have : (⟨((n * (SC : ℤ) : ℤ) : ℝ) / SC, ((0 : ℤ) : ℝ) / SC⟩ : ℂ) = (n : ℂ) := by
    apply Complex.ext <;> simp [SC_pos.ne']
  rw [this]; simp

/-- Rounding error of the floor division by the scale. -/
lemma floor_err (X : ℤ) : 0 ≤ (X : ℝ) / SC - ((X / (SC : ℤ) : ℤ) : ℝ) ∧
    (X : ℝ) / SC - ((X / (SC : ℤ) : ℤ) : ℝ) < 1 := by
  have hS : (0 : ℤ) < SC := by norm_num [SC]
  have h1 := Int.mul_ediv_add_emod X SC
  have h2 := Int.emod_nonneg X hS.ne'
  have h3 := Int.emod_lt_of_pos X hS
  have hSr : (0 : ℝ) < SC := SC_pos
  have e : (X : ℝ) / SC - ((X / (SC : ℤ) : ℤ) : ℝ) = ((X % (SC : ℤ) : ℤ) : ℝ) / SC := by
    have : (X : ℝ) = (SC : ℝ) * ((X / (SC : ℤ) : ℤ) : ℝ) + ((X % (SC : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast h1.symm
    rw [this]; field_simp; ring
  rw [e]
  constructor
  · exact div_nonneg (by exact_mod_cast h2) hSr.le
  · rw [div_lt_one hSr]; exact_mod_cast h3

/-- `⌈x / 2^64⌉` for naturals. -/
def cdiv (x : ℕ) : ℕ := (x + (SC - 1)) / SC

lemma le_cdiv (x : ℕ) : (x : ℝ) / SC ≤ cdiv x := by
  unfold cdiv
  have hS : 0 < SC := by norm_num [SC]
  have h := Nat.lt_div_mul_add (a := x + (SC - 1)) hS
  rw [div_le_iff₀ SC_pos]
  have : x ≤ (x + (SC - 1)) / SC * SC := by
    have := Nat.div_mul_le_self (x + (SC - 1)) SC
    omega
  exact_mod_cast this

/-- Product with a ball whose true value has norm `≤ 1`. -/
def CB.mulU (a b : CB) : CB :=
  ⟨(a.re * b.re - a.im * b.im) / (SC : ℤ), (a.re * b.im + a.im * b.re) / (SC : ℤ),
    a.r + cdiv (a.l1 * b.r) + 2⟩

lemma CB.mem_mulU {a b : CB} {x y : ℂ} (ha : a.mem x) (hb : b.mem y) (hy : ‖y‖ ≤ 1) :
    (a.mulU b).mem (x * y) := by
  unfold CB.mem at *
  set X := a.re * b.re - a.im * b.im
  set Y := a.re * b.im + a.im * b.re
  have hcc : a.c * b.c = ⟨(X : ℝ) / SC / SC, (Y : ℝ) / SC / SC⟩ := by
    apply Complex.ext <;> simp [CB.c, X, Y] <;> ring
  have hround : ‖a.c * b.c - (a.mulU b).c‖ ≤ 2 / SC := by
    rw [hcc]
    obtain ⟨e1, e2⟩ := floor_err X
    obtain ⟨f1, f2⟩ := floor_err Y
    refine (norm_le_abs_add_abs _).trans ?_
    simp only [CB.mulU, CB.c, Complex.sub_re, Complex.sub_im]
    rw [show (X : ℝ) / SC / SC - ((X / (SC : ℤ) : ℤ) : ℝ) / SC =
      ((X : ℝ) / SC - ((X / (SC : ℤ) : ℤ) : ℝ)) / SC by ring,
      show (Y : ℝ) / SC / SC - ((Y / (SC : ℤ) : ℤ) : ℝ) / SC =
      ((Y : ℝ) / SC - ((Y / (SC : ℤ) : ℤ) : ℝ)) / SC by ring,
      abs_div, abs_div, abs_of_pos SC_pos, abs_of_nonneg e1, abs_of_nonneg f1, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) SC_pos.le
  have hmain : ‖x * y - a.c * b.c‖ ≤ (a.r : ℝ) / SC + (a.l1 : ℝ) / SC * ((b.r : ℝ) / SC) := by
    rw [show x * y - a.c * b.c = (x - a.c) * y + a.c * (y - b.c) by ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]; exact (mul_le_mul ha hy (norm_nonneg _) (by positivity)).trans (by simp)
    · rw [norm_mul]; exact mul_le_mul a.norm_c_le hb (norm_nonneg _) (by positivity)
  have hcd := le_cdiv (a.l1 * b.r)
  calc ‖x * y - (a.mulU b).c‖ ≤ ‖x * y - a.c * b.c‖ + ‖a.c * b.c - (a.mulU b).c‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (a.r : ℝ) / SC + (a.l1 : ℝ) / SC * ((b.r : ℝ) / SC) + 2 / SC := add_le_add hmain hround
    _ ≤ ((a.mulU b).r : ℝ) / SC := by
        simp only [CB.mulU]; push_cast
        have : (a.l1 : ℝ) / SC * ((b.r : ℝ) / SC) = ((a.l1 * b.r : ℕ) : ℝ) / SC / SC := by
          push_cast; ring
        rw [this]
        have h2 : ((a.l1 * b.r : ℕ) : ℝ) / SC / SC ≤ (cdiv (a.l1 * b.r) : ℝ) / SC :=
          div_le_div_of_nonneg_right hcd SC_pos.le
        rw [add_div, add_div]; linarith

/-- Multiplication by `i * p / q` with `q > 0`. -/
def CB.mulIq (a : CB) (p : ℤ) (q : ℕ) : CB :=
  ⟨(-a.im * p) / (q : ℤ), (a.re * p) / (q : ℤ), (a.r * p.natAbs + q - 1) / q + 2⟩

lemma floor_err_q (X : ℤ) {q : ℕ} (hq : 0 < q) : 0 ≤ (X : ℝ) / q - ((X / (q : ℤ) : ℤ) : ℝ) ∧
    (X : ℝ) / q - ((X / (q : ℤ) : ℤ) : ℝ) < 1 := by
  have hS : (0 : ℤ) < q := by exact_mod_cast hq
  have h1 := Int.mul_ediv_add_emod X q
  have h2 := Int.emod_nonneg X hS.ne'
  have h3 := Int.emod_lt_of_pos X hS
  have hSr : (0 : ℝ) < q := by exact_mod_cast hq
  have e : (X : ℝ) / q - ((X / (q : ℤ) : ℤ) : ℝ) = ((X % (q : ℤ) : ℤ) : ℝ) / q := by
    have : (X : ℝ) = (q : ℝ) * ((X / (q : ℤ) : ℤ) : ℝ) + ((X % (q : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast h1.symm
    rw [this]; field_simp; ring
  rw [e]
  constructor
  · exact div_nonneg (by exact_mod_cast h2) hSr.le
  · rw [div_lt_one hSr]; exact_mod_cast h3

lemma CB.mem_mulIq {a : CB} {x : ℂ} (p : ℤ) {q : ℕ} (hq : 0 < q) (ha : a.mem x) :
    (a.mulIq p q).mem (x * (I * ((p : ℂ) / q))) := by
  unfold CB.mem at *
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  set ρ : ℂ := I * ((p : ℂ) / q)
  have hρ : ‖ρ‖ = |(p : ℝ)| / q := by
    simp only [ρ, norm_mul, Complex.norm_I, one_mul, norm_div, Complex.norm_intCast,
      Complex.norm_natCast]
  have hcρ : a.c * ρ = ⟨(-(a.im * p : ℤ) : ℝ) / q / SC, ((a.re * p : ℤ) : ℝ) / q / SC⟩ := by
    apply Complex.ext <;> simp [CB.c, ρ] <;> ring
  have hround : ‖a.c * ρ - (a.mulIq p q).c‖ ≤ 2 / SC := by
    rw [hcρ]
    obtain ⟨e1, e2⟩ := floor_err_q (-a.im * p) hq
    obtain ⟨f1, f2⟩ := floor_err_q (a.re * p) hq
    refine (norm_le_abs_add_abs _).trans ?_
    simp only [CB.mulIq, CB.c, Complex.sub_re, Complex.sub_im]
    have g1 : (-(a.im * p : ℤ) : ℝ) / q / SC - ((-a.im * p / (q : ℤ) : ℤ) : ℝ) / SC =
        (((-a.im * p : ℤ) : ℝ) / q - ((-a.im * p / (q : ℤ) : ℤ) : ℝ)) / SC := by
      push_cast; ring
    have g2 : ((a.re * p : ℤ) : ℝ) / q / SC - ((a.re * p / (q : ℤ) : ℤ) : ℝ) / SC =
        (((a.re * p : ℤ) : ℝ) / q - ((a.re * p / (q : ℤ) : ℤ) : ℝ)) / SC := by ring
    rw [g1, g2, abs_div, abs_div, abs_of_pos SC_pos, abs_of_nonneg e1, abs_of_nonneg f1,
      ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) SC_pos.le
  have hmain : ‖x * ρ - a.c * ρ‖ ≤ (a.r : ℝ) / SC * (|(p : ℝ)| / q) := by
    rw [← sub_mul, norm_mul, hρ]
    exact mul_le_mul_of_nonneg_right ha (by positivity)
  have hcd : (a.r : ℝ) * |(p : ℝ)| / q ≤ ((a.r * p.natAbs + q - 1) / q : ℕ) := by
    rw [div_le_iff₀ hqr]
    have : a.r * p.natAbs ≤ (a.r * p.natAbs + q - 1) / q * q := by
      have := Nat.div_mul_le_self (a.r * p.natAbs + q - 1) q
      have h5 := Nat.lt_div_mul_add (a := a.r * p.natAbs + q - 1) hq
      omega
    have h6 : (a.r : ℝ) * |(p : ℝ)| = ((a.r * p.natAbs : ℕ) : ℝ) := by
      push_cast; rw [Nat.cast_natAbs]; simp
    rw [h6]; exact_mod_cast this
  calc ‖x * ρ - (a.mulIq p q).c‖ ≤ ‖x * ρ - a.c * ρ‖ + ‖a.c * ρ - (a.mulIq p q).c‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (a.r : ℝ) / SC * (|(p : ℝ)| / q) + 2 / SC := add_le_add hmain hround
    _ ≤ ((a.mulIq p q).r : ℝ) / SC := by
        simp only [CB.mulIq]; push_cast
        rw [add_div]
        have : (a.r : ℝ) / SC * (|(p : ℝ)| / q) = (a.r : ℝ) * |(p : ℝ)| / q / SC := by ring
        rw [this]
        have := div_le_div_of_nonneg_right hcd SC_pos.le
        linarith

/-- Add a bound to the radius. -/
def CB.widen (a : CB) (e : ℕ) : CB := ⟨a.re, a.im, a.r + e⟩

lemma CB.mem_widen {a : CB} {x y : ℂ} (e : ℕ) (ha : a.mem x) (hxy : ‖y - x‖ ≤ (e : ℝ) / SC) :
    (a.widen e).mem y := by
  unfold CB.mem at *
  simp only [CB.widen, CB.c] at *
  calc ‖y - _‖ ≤ ‖y - x‖ + ‖x - _‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by push_cast; rw [add_div]; linarith

/-! ### Exponentials -/

/-- Taylor loop for `exp (i p / q)`: `t` holds the term of index `m - 1`, `s` the partial sum. -/
def expLoop (p : ℤ) (q : ℕ) : ℕ → ℕ → CB → CB → CB
  | 0, _, _, s => s
  | k + 1, m, t, s =>
      let t' := t.mulIq p (q * m)
      expLoop p q k (m + 1) t' (s.add t')

lemma mem_expLoop (p : ℤ) {q : ℕ} (hq : 0 < q) :
    ∀ (k m : ℕ) (t s : CB), 1 ≤ m →
      t.mem ((I * ((p : ℂ) / q)) ^ (m - 1) / ((m - 1).factorial : ℂ)) →
      s.mem (∑ i ∈ Finset.range m, (I * ((p : ℂ) / q)) ^ i / (i.factorial : ℂ)) →
      (expLoop p q k m t s).mem
        (∑ i ∈ Finset.range (m + k), (I * ((p : ℂ) / q)) ^ i / (i.factorial : ℂ))
  | 0, m, t, s, _, _, hs => by simpa [expLoop] using hs
  | k + 1, m, t, s, hm, ht, hs => by
      simp only [expLoop]
      have hqm : 0 < q * m := Nat.mul_pos hq (by omega)
      have ht' := CB.mem_mulIq p hqm ht
      have hval : (I * ((p : ℂ) / q)) ^ (m - 1) / ((m - 1).factorial : ℂ) *
          (I * ((p : ℂ) / ((q * m : ℕ) : ℂ))) =
          (I * ((p : ℂ) / q)) ^ m / (m.factorial : ℂ) := by
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        simp only [Nat.add_sub_cancel, Nat.factorial_succ, pow_succ]
        push_cast
        have : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
        have : ((m' : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m'
        have : (m'.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m').ne'
        field_simp
      rw [hval] at ht'
      have := mem_expLoop p hq k (m + 1) _ _ (by omega) (by simpa using ht')
        (by rw [Finset.sum_range_succ]; exact CB.mem_add hs ht')
      simpa [show m + 1 + k = m + (k + 1) by omega] using this

/-- Remainder of the order-`n` Taylor polynomial, in units, rounded up. -/
def remU (p : ℤ) (q n : ℕ) : ℕ := (p.natAbs ^ n * (n + 1) * SC) / (q ^ n * n.factorial * n) + 1

/-- A ball containing `exp (i p / q)` for `|p| ≤ q`. -/
def expBall (p : ℤ) (q n : ℕ) : CB :=
  (expLoop p q (n - 1) 1 (CB.ofInt 1) (CB.ofInt 1)).widen (remU p q n)

lemma mem_expBall (p : ℤ) {q n : ℕ} (hq : 0 < q) (hpq : p.natAbs ≤ q) (hn : 0 < n) :
    (expBall p q n).mem (Complex.exp (I * ((p : ℂ) / q))) := by
  have h1 := mem_expLoop p hq (n - 1) 1 (CB.ofInt 1) (CB.ofInt 1) le_rfl
    (by simpa using CB.mem_ofInt 1) (by simpa using CB.mem_ofInt 1)
  rw [show 1 + (n - 1) = n by omega] at h1
  refine CB.mem_widen _ h1 ?_
  have hx : ‖I * ((p : ℂ) / q)‖ = |(p : ℝ)| / q := by
    simp [Complex.norm_intCast]
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hx1 : ‖I * ((p : ℂ) / q)‖ ≤ 1 := by
    have : |(p : ℝ)| = (p.natAbs : ℝ) := by rw [Nat.cast_natAbs]; simp
    rw [hx, div_le_one hqr, this]; exact_mod_cast hpq
  have hb := Complex.exp_bound hx1 hn
  refine hb.trans ?_
  rw [hx]
  unfold remU
  have hpa : |(p : ℝ)| = ((p.natAbs : ℕ) : ℝ) := by rw [Nat.cast_natAbs]; simp
  rw [hpa]
  set A := p.natAbs ^ n * (n + 1) * SC
  set B := q ^ n * n.factorial * n
  have hB : 0 < B := by positivity
  have key : ((p.natAbs : ℝ) / q) ^ n * (((n.succ : ℕ) : ℝ) * ((n.factorial : ℝ) * n)⁻¹) =
      (A : ℝ) / B / SC := by
    simp only [A, B]; push_cast; rw [div_pow]; field_simp; rw [mul_div_assoc, div_self SC_pos.ne',
      mul_one]
  rw [key]
  apply div_le_div_of_nonneg_right _ SC_pos.le
  rw [div_le_iff₀ (by exact_mod_cast hB)]
  have := Nat.lt_div_mul_add (a := A) hB
  push_cast
  exact_mod_cast (show A ≤ (A / B + 1) * B by nlinarith [Nat.div_mul_le_self A B])

lemma norm_exp_sub_exp_le {a b : ℝ} (h : |a - b| ≤ 1) :
    ‖Complex.exp ((a : ℂ) * I) - Complex.exp ((b : ℂ) * I)‖ ≤ 2 * |a - b| := by
  have e : Complex.exp ((a : ℂ) * I) - Complex.exp ((b : ℂ) * I) =
      Complex.exp ((b : ℂ) * I) * (Complex.exp (((a - b : ℝ) : ℂ) * I) - 1) := by
    rw [mul_sub, ← Complex.exp_add]; push_cast; ring_nf
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hx : ‖((a - b : ℝ) : ℂ) * I‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact h
  have := Complex.exp_bound hx (n := 1) one_pos
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one] at this
  refine this.trans (le_of_eq ?_)
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; norm_num; ring

/-- Numerator of the lower decimal approximation `3.14159265358979323846` of `π`. -/
def piN : ℕ := 314159265358979323846
/-- `10^20`. -/
def piD : ℕ := 100000000000000000000

lemma pi_approx : |π - (piN : ℝ) / piD| ≤ 1 / piD := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  rw [abs_le]; constructor <;> norm_num [piN, piD] at * <;> linarith

/-- A ball containing `exp (i π rn / rd)`. -/
def piBall (rn : ℤ) (rd n : ℕ) : CB :=
  (expBall (piN * rn) (piD * rd) n).widen ((2 * rn.natAbs * SC) / (rd * piD) + 1)

lemma mem_piBall (rn : ℤ) {rd n : ℕ} (hrd : 0 < rd) (hsmall : (piN * rn).natAbs ≤ piD * rd)
    (hn : 0 < n) :
    (piBall rn rd n).mem (Complex.exp (((π * (rn / rd) : ℝ) : ℂ) * I)) := by
  have hq : 0 < piD * rd := Nat.mul_pos (by norm_num [piD]) hrd
  have h1 := mem_expBall (piN * rn) hq hsmall hn
  refine CB.mem_widen _ h1 ?_
  have hrdr : (0 : ℝ) < rd := by exact_mod_cast hrd
  have hpiD : (0 : ℝ) < piD := by norm_num [piD]
  have e1 : I * (((piN * rn : ℤ) : ℂ) / ((piD * rd : ℕ) : ℂ)) =
      (((piN : ℝ) / piD * (rn / rd) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [e1]
  have hdiff : |π * (rn / rd) - (piN : ℝ) / piD * (rn / rd)| ≤ |(rn : ℝ)| / rd / piD := by
    rw [← sub_mul, abs_mul, abs_div, abs_of_pos hrdr]
    calc |π - (piN : ℝ) / piD| * (|(rn : ℝ)| / rd) ≤ 1 / piD * (|(rn : ℝ)| / rd) :=
          mul_le_mul_of_nonneg_right pi_approx (by positivity)
      _ = _ := by ring
  have hsm : |(rn : ℝ)| / rd / piD ≤ 1 := by
    have : (|(rn : ℝ)| : ℝ) ≤ piN * |(rn : ℝ)| := by
      have : (1 : ℝ) ≤ piN := by norm_num [piN]
      nlinarith [abs_nonneg (rn : ℝ)]
    have h3 : ((piN * rn).natAbs : ℝ) ≤ ((piD * rd : ℕ) : ℝ) := by exact_mod_cast hsmall
    rw [Nat.cast_natAbs] at h3; push_cast at h3
    rw [abs_mul] at h3
    rw [div_div, div_le_one (by positivity)]
    have : |(piN : ℝ)| = piN := abs_of_nonneg (by positivity)
    rw [this] at h3; nlinarith
  refine (norm_exp_sub_exp_le (hdiff.trans hsm)).trans ?_
  have hc : 2 * (|(rn : ℝ)| / rd / piD) ≤ (((2 * rn.natAbs * SC) / (rd * piD) + 1 : ℕ) : ℝ) / SC := by
    rw [le_div_iff₀ SC_pos]
    set A := 2 * rn.natAbs * SC
    set B := rd * piD
    have hB : 0 < B := Nat.mul_pos hrd (by norm_num [piD])
    have hA : (2 * (|(rn : ℝ)| / rd / piD)) * SC = (A : ℝ) / B := by
      simp only [A, B]
      have : |(rn : ℝ)| = (rn.natAbs : ℝ) := by rw [Nat.cast_natAbs]; simp
      rw [this]; push_cast; field_simp
    rw [hA, div_le_iff₀ (by exact_mod_cast hB)]
    have := Nat.lt_div_mul_add (a := A) hB
    exact_mod_cast (show A ≤ (A / B + 1) * B by nlinarith [Nat.div_mul_le_self A B])
  linarith [norm_sub_rev (Complex.exp (((π * (rn / rd) : ℝ) : ℂ) * I))
    (Complex.exp ((((piN : ℝ) / piD * (rn / rd) : ℝ) : ℂ) * I))]

end Erdos36Lower.Ball
