import Erdos36Lower.Discrete

/-! Pairing a test function with the overlap of two equal-length cells. -/
open MeasureTheory Set intervalIntegral
namespace Erdos36Lower

theorem rectangle_pairing {H : ℝ → ℝ} (hH : Continuous H) (a b w : ℝ) :
    let d := b-a
    (∫ t in a..a+w, ∫ s in b..b+w, H (s-t)) =
      (∫ x in d-w..d, (x-(d-w))*H x) + ∫ x in d..d+w, (d+w-x)*H x := by
  dsimp only
  let G (x : ℝ) := ∫ y in (0 : ℝ)..x, H y
  have hg (x : ℝ) : HasDerivAt G (H x) x :=
    integral_hasDerivAt_right (hH.intervalIntegrable _ _)
      hH.aestronglyMeasurable.stronglyMeasurableAtFilter hH.continuousAt
  have hc : Continuous G := continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
  have inner (t : ℝ) : (∫ s in b..b+w, H (s-t)) = G (b+w-t) - G (b-t) := by
    rw [integral_comp_sub_right, integral_eq_sub_of_hasDerivAt (fun x _ => hg x)
      (hH.intervalIntegrable _ _)]
  simp_rw [inner]
  have subC (z : ℝ) : Continuous fun t : ℝ => G (z-t) := hc.comp (continuous_const.sub continuous_id)
  rw [integral_sub ((subC _).intervalIntegrable _ _) ((subC _).intervalIntegrable _ _),
    integral_comp_sub_left G, integral_comp_sub_left G]
  rw [show b+w-(a+w) = b-a by ring, show b+w-a=b-a+w by ring,
    show b-(a+w)=b-a-w by ring]
  generalize b-a = d
  have hl (x : ℝ) : HasDerivAt (fun z : ℝ => z-(d-w)) 1 x := (hasDerivAt_id x).sub_const _
  have hr (x : ℝ) : HasDerivAt (fun z : ℝ => d+w-z) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (d+w)
  rw [integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (u := fun z : ℝ => z-(d-w)) (u' := fun _ => 1)
        (continuous_id.sub continuous_const).continuousOn hc.continuousOn
        (fun x _ => hl x) (fun x _ => hg x) intervalIntegrable_const (hH.intervalIntegrable _ _),
      integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (u := fun z : ℝ => d+w-z) (u' := fun _ => -1)
        (continuous_const.sub continuous_id).continuousOn hc.continuousOn
        (fun x _ => hr x) (fun x _ => hg x) intervalIntegrable_const (hH.intervalIntegrable _ _)]
  simp only [one_mul, neg_one_mul, intervalIntegral.integral_neg, sub_self, zero_mul]
  ring

theorem triangle_pairing {H : ℝ → ℝ} (hH : Continuous H) (d w L U : ℝ) (hw : 0 ≤ w)
    (hL : L ≤ d-w) (hU : d+w ≤ U) :
    (∫ x in L..U, max 0 (w-|x-d|)*H x) =
    (∫ x in d-w..d, (x-(d-w))*H x) + ∫ x in d..d+w, (d+w-x)*H x := by
  let F (x : ℝ) := max 0 (w-|x-d|)*H x
  change (∫ x in L..U, F x) = _
  have hf : Continuous F := (continuous_const.max (continuous_const.sub
    (continuous_id.sub continuous_const).abs)).mul hH
  have left : (∫ x in L..d-w, F x) = 0 := by
    calc _ = ∫ _ in L..d-w, (0 : ℝ) := by
            apply integral_congr
            intro x hx
            rw [uIcc_of_le hL] at hx
            simp only [F, zero_mul, abs_of_nonpos (by linarith [hx.2] : x-d ≤ 0), max_eq_left (by linarith [hx.2] : w - -(x-d) ≤ 0)]
         _ = 0 := by simp
  have right : (∫ x in d+w..U, F x) = 0 := by
    calc _ = ∫ _ in d+w..U, (0 : ℝ) := by
            apply integral_congr
            intro x hx
            rw [uIcc_of_le hU] at hx
            simp only [F, zero_mul, abs_of_nonneg (by linarith [hx.1] : 0 ≤ x-d), max_eq_left (by linarith [hx.1] : w - (x-d) ≤ 0)]
         _ = 0 := by simp
  have cut (l m r : ℝ) :=  integral_add_adjacent_intervals (μ := volume) (hf.intervalIntegrable l m) (hf.intervalIntegrable m r)
  rw [← cut L (d+w) U, ← cut L (d-w) (d+w), ← cut (d-w) d (d+w), left, right, zero_add, add_zero]
  congr 1
  · apply integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    unfold F
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2), max_eq_right (by linarith [hx.1])]
    ring
  · apply integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    unfold F
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1), max_eq_right (by linarith [hx.2])]
    ring

end Erdos36Lower
