import Erdos36Lower.Dual
import Erdos36Lower.RowCheck

/-! Piecewise-linear test functions on the 192 grid intervals. -/
namespace Erdos36Lower
open intervalIntegral MeasureTheory

noncomputable def hat (i : ℕ) (x : ℝ) := max 0 (1-|48*(x+2)-i|)
noncomputable def spline (p : ℕ → ℝ) (x : ℝ) := ∑ i ∈ Finset.range 193, p i * hat i x

theorem continuous_spline (p : ℕ → ℝ) : Continuous (spline p) := by unfold spline hat; fun_prop

theorem spline_nonneg {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) (x : ℝ) : 0 ≤ spline p x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (le_max_left _ _)

theorem spline_sub (p q : ℕ → ℝ) (x : ℝ) :
    spline p x-spline q x = spline (fun i => p i-q i) x := by
  simp only [spline,sub_mul,Finset.sum_sub_distrib]

noncomputable def knot (j : ℕ) : ℝ := -2+(j:ℝ)/48

theorem knot_succ (j : ℕ) : knot (j+1) = knot j + 1/48 := by simp [knot]; ring

private theorem hat_segment {j : ℕ} {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (i : ℕ) :
    hat i (knot j+t/48) = (if i=j then 1-t else 0) + (if i=j+1 then t else 0) := by
  unfold hat knot
  rw [show 48*(-2+(j:ℝ)/48+t/48+2)=j+t by ring]
  by_cases hj : i=j
  · subst i; simp [abs_of_nonneg h₀, max_eq_right (sub_nonneg.mpr h₁)]
  by_cases hs : i=j+1
  · subst i; simp only [if_neg hj, if_true,zero_add,Nat.cast_add,Nat.cast_one]
    rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
  simp only [if_neg hj, if_neg hs,add_zero,max_eq_left_iff]
  rcases lt_or_gt_of_ne hj with h | h
  · have h' : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
    rw [abs_of_nonneg (by linarith)]; linarith
  · have h' : (j:ℝ)+2 ≤ i := by exact_mod_cast (show j+2 ≤ i by omega)
    rw [abs_of_nonpos (by linarith)]; linarith

theorem spline_segment (p : ℕ → ℝ) {j : ℕ} (hj : j < 192) {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    spline p (knot j+t/48) = (1-t)*p j+t*p (j+1) := by
  simp only [spline,hat_segment h₀ h₁,mul_add,Finset.sum_add_distrib,mul_ite,mul_zero]
  simp [show j<193 by omega,show j+1<193 by omega,mul_comm]

theorem spline_integral_partial (p : ℕ → ℝ) {j : ℕ} (hj : j<192) {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    (∫ x in knot j..knot j+t/48, spline p x) =
    (2*t*p j+t^2*(p (j+1)-p j))/96 := by
  let G (x:ℝ) := (x-knot j)*p j+24*(x-knot j)^2*(p (j+1)-p j)
  let F (x:ℝ) := p j+48*(x-knot j)*(p (j+1)-p j)
  have hd (x:ℝ) : HasDerivAt G (F x) x := by
    dsimp [G,F]
    have hd := (((hasDerivAt_id x).sub_const (knot j)).mul_const (p j)).add
      (((((hasDerivAt_id x).sub_const (knot j)).pow 2).const_mul 24).mul_const (p (j+1)-p j))
    exact hd.congr_deriv (by dsimp; ring)
  have he : (∫ x in knot j..knot j+t/48, spline p x) = ∫ x in knot j..knot j+t/48, F x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hp := spline_segment p hj (t := 48*(x-knot j)) (by linarith [hx.1]) (by linarith [hx.2])
    rw [show knot j + 48*(x-knot j)/48=x by ring] at hp
    rw [hp]; dsimp [F]; ring
  rw [he,integral_eq_sub_of_hasDerivAt (fun x _ => hd x) ((by dsimp [F]; fun_prop : Continuous F).intervalIntegrable _ _)]
  dsimp [G]; ring

theorem spline_integral_cells (p : ℕ → ℝ) {j : ℕ} (hj : j ≤ 192) :
    (∫ x in (-2:ℝ)..knot j, spline p x) =
    (∑ i ∈ Finset.range j, (p i + p (i+1)))/96 := by
  induction j with
  | zero => simp [knot]
  | succ j ih =>
    have hc := continuous_spline p
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-2) (knot j))
      (hc.intervalIntegrable _ _), ih (by omega),knot_succ,Finset.sum_range_succ,
      spline_integral_partial p (j := j) (by omega) (t := 1) (by norm_num) (by norm_num)]
    ring

end Erdos36Lower
