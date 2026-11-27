import Erdos36Lower.Cells

/-! Moment identities for the autocorrelation of a balanced grid profile. -/
open Real MeasureTheory intervalIntegral
namespace Erdos36Lower

theorem cell_const (n : ℕ) (i : ℤ) (c : ℝ) : cell n i (fun _ => c) = (1/(n : ℝ))*c := by
  rw [cell,intervalIntegral.integral_const,smul_eq_mul]
  rw [show edge n i - edge n (i-1) = 1/(n:ℝ) by linarith [edge_succ n i]]

theorem moment_const {n : ℕ} (hn : 0 < n) {A : Finset ℤ} (ha : A.card = n) (c : ℝ) :
    moment n A (fun _ => c) = c := by
  simp [moment,cell_const,ha,nsmul_eq_mul,hn.ne']

theorem moment_add (n : ℕ) (A : Finset ℤ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    moment n A (fun t => f t + g t) = moment n A f + moment n A g := by
  simp [moment,cell,intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    Finset.sum_add_distrib]

theorem moment_sub (n : ℕ) (A : Finset ℤ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    moment n A (fun t => f t - g t) = moment n A f - moment n A g := by
  simp [moment,cell,intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    Finset.sum_sub_distrib]

theorem moment_mul_const (n : ℕ) (A : Finset ℤ) (f : ℝ → ℝ) (c : ℝ) :
    moment n A (fun t => f t * c) = moment n A f * c := by
  simp [moment,cell,intervalIntegral.integral_mul_const, Finset.sum_mul]

theorem continuous_cell_translate (n : ℕ) (i : ℤ) {H : ℝ → ℝ} (hc : Continuous H) :
    Continuous (fun t => cell n i (fun s => H (s-t))) := by
  let G (x : ℝ) := ∫ y in (0 : ℝ)..x, H y
  have hg (x : ℝ) : HasDerivAt G (H x) x :=
    integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hG : Continuous G := continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
  simp_rw [cell, integral_comp_sub_right,
    integral_eq_sub_of_hasDerivAt (fun x _ => hg x) (hc.intervalIntegrable _ _)]
  exact (hG.comp (continuous_const.sub continuous_id)).sub (hG.comp (continuous_const.sub continuous_id))

theorem pair_moment {n : ℕ} (hn : 0 < n) {A B : Finset ℤ}
    (ha : A ⊆ Finset.Icc 1 (2*(n:ℤ))) (hb : B ⊆ Finset.Icc 1 (2*(n:ℤ)))
    {H : ℝ → ℝ} (hc : Continuous H) :
    (∫ x in (-2 : ℝ)..2, stepOverlap n A B x * H x) =
      moment n A (fun t => moment n B (fun s => H (s-t))) := by
  rw [pair_sum hn ha hb hc]
  unfold moment
  apply Finset.sum_congr rfl
  intro i _
  unfold cell
  exact (intervalIntegral.integral_finsetSum (fun j _ =>
    (continuous_cell_translate n j hc).intervalIntegrable _ _)).symm

theorem cosine_moment {n : ℕ} (hn : 0 < n) {A : Finset ℤ}
    (ha : A ⊆ Finset.Icc 1 (2*(n:ℤ))) (w : ℝ) :
    (∫ x in (-2 : ℝ)..2, stepOverlap n A A x * cos (w*x)) =
    (moment n A (fun t => cos (w*t)))^2 + (moment n A (fun t => sin (w*t)))^2 := by
  rw [pair_moment hn ha ha (H := fun x => cos (w*x)) (by fun_prop)]
  simp_rw [mul_sub, cos_sub]
  have hc : Continuous (fun x : ℝ => cos (w*x)) := by fun_prop
  have hs : Continuous (fun x : ℝ => sin (w*x)) := by fun_prop
  have inner (t : ℝ) :
      moment n A (fun s => cos (w*s)*cos (w*t) + sin (w*s)*sin (w*t)) =
        cos (w*t)*moment n A (fun s => cos (w*s)) + sin (w*t)*moment n A (fun s => sin (w*s)) := by
    rw [moment_add _ _ (f := fun s => cos (w*s)*cos (w*t)) (g := fun s => sin (w*s)*sin (w*t))
      (by fun_prop) (by fun_prop), moment_mul_const, moment_mul_const]
    ring
  simp_rw [inner]
  rw [moment_add _ _ (f := fun t => cos (w*t)*_) (g := fun t => sin (w*t)*_) (by fun_prop)
    (by fun_prop), moment_mul_const, moment_mul_const]
  ring

theorem quadratic_moment {n : ℕ} (hn : 0 < n) {A : Finset ℤ}
    (ha : A ⊆ Finset.Icc 1 (2*(n:ℤ))) (hA : A.card = n) :
    (∫ x in (-2 : ℝ)..2, stepOverlap n A A x * x^2) =
    2 * moment n A (fun t => t^2) - 2*(moment n A id)^2 := by
  rw [pair_moment hn ha ha (H := fun x => x^2) (by fun_prop)]
  simp_rw [show ∀ s t : ℝ, (s-t)^2 = s^2 - s*(2*t) + t^2 by intros; ring]
  have inner (t : ℝ) : moment n A (fun s => s^2 - s*(2*t) + t^2) =
      moment n A (fun s => s^2) - moment n A id*(2*t) + t^2 := by
    rw [moment_add _ _ (by fun_prop) continuous_const, moment_sub _ _ (by fun_prop) (by fun_prop),
      moment_mul_const, moment_const hn hA]
    rfl
  simp_rw [inner,show ∀ t, moment n A id * (2*t) = t*(2*moment n A id) by intros; ring]
  rw [moment_add _ _ (by fun_prop) (by fun_prop), moment_sub _ _ continuous_const (by fun_prop),
    moment_mul_const,moment_const hn hA]
  change _ - moment n A id * _ + _ = _
  ring

end Erdos36Lower
