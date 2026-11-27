import Mathlib

/-! Lower enclosures on an interval from its endpoints and a curvature bound. -/
namespace Erdos36Lower
open Set Real

def ChordBound (f : ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ l u a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
    a*f l+b*f u-C*a*b*(u-l)^2 ≤ f (a*l+b*u)

private theorem chord_of_concave {f : ℝ → ℝ} {C : ℝ}
    (hc : ConcaveOn ℝ univ (fun t => f t-C*t^2)) : ChordBound f C := by
  intro l u a b ha hb hab
  have h := hc.2 (x := l) (y := u) trivial trivial ha hb hab
  simp only [smul_eq_mul] at h
  have hvar : a*l^2+b*u^2-(a*l+b*u)^2=a*b*(u-l)^2 := by
    rw [show b=1-a by linarith]; ring
  linarith only [h,show C*(a*l^2+b*u^2-(a*l+b*u)^2)=C*(a*b*(u-l)^2) by rw [hvar]]

theorem chord_add {f g : ℝ → ℝ} {C D : ℝ} (h : ChordBound f C) (k : ChordBound g D) :
    ChordBound (fun t => f t+g t) (C+D) := by
  intro l u a b ha hb hab
  linarith [h l u a b ha hb hab,k l u a b ha hb hab]

theorem chord_poly (z y x : ℝ) : ChordBound (fun t => z+y*t+x*t^2) |x| := by
  intro l u a b ha hb hab
  have h : a*l^2+b*u^2-(a*l+b*u)^2 = a*b*(u-l)^2 := by
    rw [show b=1-a by linarith]; ring
  have hp : 0 ≤ a*b*(u-l)^2 := by positivity
  linarith only [congrArg (x*·) h, congrArg (z*·) hab, mul_le_mul_of_nonneg_right (le_abs_self x) hp]

theorem chord_mode (m : ℕ) (c s : ℝ) :
    let w := π*m/2
    ChordBound (fun t => c*cos (w*t)+s*sin (w*t)) (2*(m:ℝ)^2*(|c|+|s|)) := by
  dsimp only
  let w := π*m/2
  let K := 2*(m:ℝ)^2*(|c|+|s|)
  let f (t : ℝ) := c*cos (w*t)+s*sin (w*t)
  change ChordBound f K
  apply chord_of_concave
  let df (t : ℝ) := -c*w*sin (w*t)+s*w*cos (w*t)-2*K*t
  let ddf (t : ℝ) := -(w^2)*f t-2*K
  have h₁ (t : ℝ) : HasDerivAt (fun x => f x-K*x^2) (df t) t := by
    dsimp [f,df]
    convert ((((Real.hasDerivAt_cos _).comp t ((hasDerivAt_id t).const_mul w)).const_mul c).add
        (((Real.hasDerivAt_sin _).comp t ((hasDerivAt_id t).const_mul w)).const_mul s) |>.sub
          (((hasDerivAt_id t).pow 2).const_mul K)) using 1 <;> (try simp) <;> first | rfl | ring
  have h₂ (t : ℝ) : HasDerivAt df (ddf t) t := by
    dsimp [df,ddf,f]
    convert ((((Real.hasDerivAt_sin _).comp t ((hasDerivAt_id t).const_mul w)).const_mul (-c*w)).add
        (((Real.hasDerivAt_cos _).comp t ((hasDerivAt_id t).const_mul w)).const_mul (s*w)) |>.sub
          ((hasDerivAt_id t).const_mul (2*K))) using 1 <;> (try simp) <;> first | rfl | ring
  apply concaveOn_of_hasDerivWithinAt2_nonpos convex_univ
    (continuous_iff_continuousAt.2 (fun t => (h₁ t).continuousAt)).continuousOn
    (fun t _ => (h₁ t).hasDerivWithinAt) (fun t _ => (h₂ t).hasDerivWithinAt)
  intro t _
  have hf : |f t| ≤ |c|+|s| := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (by nlinarith [mul_le_mul_of_nonneg_left (abs_cos_le_one (w*t)) (abs_nonneg c)])
      (by nlinarith [mul_le_mul_of_nonneg_left (abs_sin_le_one (w*t)) (abs_nonneg s)])
  have hw : w^2 ≤ 4*(m:ℝ)^2 := by
    have h : π^2 ≤ 4^2 := pow_le_pow_left₀ pi_pos.le pi_lt_four.le 2
    dsimp [w]; nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (m:ℝ))]
  dsimp [ddf,K]
  nlinarith [mul_le_mul_of_nonneg_right hw (add_nonneg (abs_nonneg c) (abs_nonneg s)),
    mul_le_mul_of_nonneg_left (abs_le.mp hf).1 (sq_nonneg w)]

end Erdos36Lower
