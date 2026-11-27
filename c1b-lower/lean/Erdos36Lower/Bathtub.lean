import Erdos36Lower.Profile
import Erdos36Lower.Moments

/-! The box constraint on the profile gives upper and lower integral bounds. -/
open MeasureTheory Set intervalIntegral
namespace Erdos36Lower

lemma moment_eq_integral (n : ℕ) (A : Finset ℤ) {H : ℝ → ℝ} (hc : Continuous H) :
    moment n A H = ∫ t, profile n A t * H t := by
  have hp (i : ℤ) : edge n (i-1) ≤ edge n i := by linarith [edge_succ n i, (by positivity : 0 ≤ 1/(n:ℝ))]
  have elem (a b : ℝ) : (fun t => pulse a b t * H t) = (Ioc a b).indicator H := by
    funext t
    simp [pulse, indicator_apply]
  have hI (a b : ℝ) : Integrable ((Ioc a b).indicator H) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  simp_rw [profile,Finset.sum_mul]
  rw [MeasureTheory.integral_finsetSum _ (fun i _ => (elem _ _) ▸ hI _ _)]
  unfold moment
  apply Finset.sum_congr rfl
  intro i _
  rw [elem,MeasureTheory.integral_indicator measurableSet_Ioc,cell,integral_of_le (hp i)]

theorem moment_full {n : ℕ} (hn : 0 < n) {H : ℝ → ℝ} (hc : Continuous H) :
    moment n (Finset.Icc (1:ℤ) (2*n)) H = ∫ t in (-1 : ℝ)..1, H t := by
  rw [moment_eq_integral _ _ hc]
  simp_rw [full_profile hn]
  rw [integral_of_le (by norm_num), ← MeasureTheory.integral_indicator measurableSet_Ioc]
  congr 1; funext t
  by_cases ht : t ∈ Ioc (-1 : ℝ) 1 <;> simp [pulse,ht]

theorem moment_mono {n : ℕ} (A : Finset ℤ) {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ t, f t ≤ g t) : moment n A f ≤ moment n A g := by
  unfold moment
  refine Finset.sum_le_sum fun i _ => ?_
  apply intervalIntegral.integral_mono _ (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) h
  linarith [edge_succ n i, (by positivity : 0 ≤ 1/(n:ℝ))]

theorem moment_le_full {n : ℕ} (hn : 0 < n) {A : Finset ℤ}
    (ha : A ⊆ Finset.Icc 1 (2*(n:ℤ))) {H : ℝ → ℝ} (hc : Continuous H) (hH : ∀ t, 0 ≤ H t) :
    moment n A H ≤ ∫ t in (-1 : ℝ)..1, H t := by
  rw [← moment_full hn hc]
  refine Finset.sum_le_sum_of_subset_of_nonneg ha fun i _ _ => ?_
  apply intervalIntegral.integral_nonneg_of_forall _ hH
  linarith [edge_succ n i, (by positivity : 0 ≤ 1/(n:ℝ))]

theorem moment_bathtub {n : ℕ} (hn : 0 < n) {A : Finset ℤ}
    (ha : A ⊆ Finset.Icc 1 (2*(n:ℤ))) (hA : A.card = n)
    {H : ℝ → ℝ} (hc : Continuous H) (l : ℝ) :
    l - (∫ t in (-1 : ℝ)..1, max 0 (l-H t)) ≤ moment n A H := by
  let g := fun t => max 0 (l - H t)
  have hg : Continuous g := continuous_const.max (continuous_const.sub hc)
  have hdom := moment_le_full hn ha hg (fun t => le_max_left _ _)
  have h := moment_mono (n := n) A (f := fun t => l-g t) (continuous_const.sub hg) hc
    (fun t => by dsimp [g]; linarith [le_max_right 0 (l-H t)])
  rw [moment_sub n A (f := fun _ => l) (g := g) continuous_const hg, moment_const hn hA] at h
  change l - (∫ t in (-1:ℝ)..1, g t) ≤ _
  linarith

end Erdos36Lower
