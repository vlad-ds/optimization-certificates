import Erdos36Lower.Bathtub

/-! The test-function inequality coupling the overlap, its autocorrelation and the profile. -/
open Real MeasureTheory intervalIntegral
namespace Erdos36Lower

theorem stepOverlap_nonneg (n : ℕ) (A B : Finset ℤ) (x : ℝ) : 0 ≤ stepOverlap n A B x :=
  Finset.sum_nonneg fun _ _ => div_nonneg (le_max_left _ _) (Nat.cast_nonneg _)

theorem stepOverlap_swap (n : ℕ) (A B : Finset ℤ) (x : ℝ) :
    stepOverlap n B A (-x) = stepOverlap n A B x := by
  simp only [stepOverlap,Finset.sum_product]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [tent, Int.cast_sub]
  rw [show (n:ℝ)*(-x) - (i-j) = -((n:ℝ)*x-(j-i)) by ring, abs_neg]

theorem stepOverlap_union (n : ℕ) (A : Finset ℤ) {B C : Finset ℤ} (hd : Disjoint B C) (x : ℝ) :
    stepOverlap n A (B ∪ C) x = stepOverlap n A B x + stepOverlap n A C x := by
  simp only [stepOverlap,Finset.sum_product, Finset.sum_union hd, Finset.sum_add_distrib]

noncomputable def window (f : ℝ → ℝ) (t : ℝ) := ∫ x in -1-t..1-t, f x

theorem window_pair {n : ℕ} (hn : 0 < n) {A : Finset ℤ} (ha : A ⊆ Finset.Icc 1 (2*(n:ℤ)))
    {H : ℝ → ℝ} (hc : Continuous H) :
    (∫ x in (-2 : ℝ)..2, stepOverlap n A (Finset.Icc 1 (2*(n:ℤ))) x * H x) =
      moment n A (window H) := by
  rw [pair_moment hn ha (Finset.Subset.refl _) hc]
  congr 1
  funext t
  rw [moment_full hn (H := fun s => H (s-t)) (by fun_prop), integral_comp_sub_right]
  rfl

private theorem even_pair (n : ℕ) (A : Finset ℤ) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    (∫ x in (-2:ℝ)..2, stepOverlap n A A x * ((ψ x + ψ (-x))/2)) =
    ∫ x in (-2:ℝ)..2, stepOverlap n A A x * ψ x := by
  let R := stepOverlap n A A
  have hR : Continuous R := continuous_stepOverlap _ _ _
  let T (x : ℝ) := R x * ψ x
  have hT : Continuous T := hR.mul hψ
  have h (x : ℝ) : R x * ((ψ x + ψ (-x))/2) = (T x + T (-x))/2 := by
    simp only [T,R, stepOverlap_swap]; ring
  change (∫ x in (-2:ℝ)..2, R x * _) = ∫ x in (-2:ℝ)..2, T x
  simp_rw [h]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add (g := fun x => T (-x)) (hT.intervalIntegrable _ _)
    ((hT.comp continuous_neg).intervalIntegrable _ _), integral_comp_neg, neg_neg]
  ring

theorem dual_inequality {n : ℕ} (hn : 0 < n) {A B : Finset ℤ} (hd : Disjoint A B)
    (hu : A ∪ B = Finset.Icc 1 (2*(n:ℤ))) (hA : A.card = n)
    {u v κ : ℝ → ℝ} (huC : Continuous u) (hvC : Continuous v) (hkC : Continuous κ)
    (huP : ∀ x, 0 ≤ u x) (hvP : ∀ x, 0 ≤ v x) (δ : ℝ)
    (hδ : ∀ x ∈ Set.Icc (-2:ℝ) 2, ((u x-v x)+(u (-x)-v (-x)))/2 ≤ κ x+δ) :
    moment n A (window (fun x => u x-v x)) -
      (∫ x in (-2:ℝ)..2, stepOverlap n A A x * κ x) - δ ≤
    ((Erdos36.MaxOverlap A B : ℝ)/n) * ∫ x in (-2:ℝ)..2, u x := by
  let M := stepOverlap n A B
  let R := stepOverlap n A A
  let F := stepOverlap n A (Finset.Icc 1 (2*(n:ℤ)))
  let ψ (x : ℝ) := u x-v x
  let Ω := (Erdos36.MaxOverlap A B : ℝ)/n
  have hM : Continuous M := continuous_stepOverlap _ _ _
  have hR : Continuous R := continuous_stepOverlap _ _ _
  have hψ : Continuous ψ := huC.sub hvC
  have hp : (-(2:ℝ)) ≤ 2 := by norm_num
  have ha : A ⊆ Finset.Icc 1 (2*(n:ℤ)) := hu ▸ Finset.subset_union_left
  have hF (x : ℝ) : F x = R x + M x := by
    unfold F R M; rw [← hu, stepOverlap_union _ _ hd]
  have hwindow := window_pair hn ha hψ
  change (∫ x in (-2:ℝ)..2, F x * ψ x) = _ at hwindow
  simp_rw [hF,add_mul] at hwindow
  rw [intervalIntegral.integral_add (f := fun x => R x*ψ x) (g := fun x => M x*ψ x) ((hR.mul hψ).intervalIntegrable _ _) ((hM.mul hψ).intervalIntegrable _ _)] at hwindow
  have h₁ : (∫ x in (-2:ℝ)..2, M x * ψ x) ≤ Ω * ∫ x in (-2:ℝ)..2, u x := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono hp ((hM.mul hψ).intervalIntegrable _ _)
      ((continuous_const.mul huC).intervalIntegrable _ _)
    intro x
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ (hvP x)) (stepOverlap_nonneg _ _ _ _)).trans
      (mul_le_mul_of_nonneg_right (stepOverlap_le _ _ _ _) (huP x))
  have h₂ := intervalIntegral.integral_mono_on (μ := volume) hp
    ((hR.mul ((hψ.add (hψ.comp continuous_neg)).div_const 2)).intervalIntegrable _ _)
    ((hR.mul (hkC.add continuous_const)).intervalIntegrable _ _)
    (fun x hx => mul_le_mul_of_nonneg_left (hδ x hx) (stepOverlap_nonneg n A A x))
  change (∫ x in (-2:ℝ)..2, stepOverlap n A A x * ((ψ x + ψ (-x))/2)) ≤
      ∫ x in (-2:ℝ)..2, R x * (κ x + δ) at h₂
  rw [even_pair n A hψ] at h₂
  simp_rw [mul_add] at h₂
  rw [intervalIntegral.integral_add (f := fun x => R x*κ x) (g := fun x => R x*δ) ((hR.mul hkC).intervalIntegrable _ _) ((hR.mul continuous_const).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, integral_stepOverlap hn ha ha hA hA,one_mul] at h₂
  change moment n A (window ψ) - (∫ x in (-2:ℝ)..2, R x * κ x) - δ ≤ Ω * _
  change (∫ x in (-2:ℝ)..2, R x * ψ x) ≤ _ at h₂
  linarith

end Erdos36Lower
