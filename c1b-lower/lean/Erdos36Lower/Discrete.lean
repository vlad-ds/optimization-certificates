import FormalConjectures.ErdosProblems.«36»

/-! Linear interpolation of the overlap counts from Erdős problem 36. -/

namespace Erdos36Lower
open Erdos36

noncomputable def tent (n : ℕ) (d : ℤ) (x : ℝ) : ℝ :=
  max 0 (1 - |(n : ℝ) * x - d|) / n

noncomputable def stepOverlap (n : ℕ) (A B : Finset ℤ) (x : ℝ) : ℝ :=
  ∑ p ∈ A ×ˢ B, tent n (p.2 - p.1) x

theorem tent_eq {n : ℕ} (hn : 0 < n) (d : ℤ) (x : ℝ) :
    tent n d x = max 0 (1 / (n : ℝ) - |x - d / n|) := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  unfold tent
  rw [← max_div_div_right h.le, zero_div, sub_div]
  have he : x - d / n = ((n : ℝ) * x - d) / n := by field_simp
  rw [he, abs_div, abs_of_pos h]


private theorem tentWeights (y : ℝ) (d k : ℤ) (h₀ : (k : ℝ) ≤ y)
    (h₁ : y < (k : ℝ) + 1) :
    max 0 (1 - |y - d|) =
    (1 - (y - k)) * (if d = k then 1 else 0) +
    (y - k) * (if d = k + 1 then 1 else 0) := by
  by_cases hk : d = k
  · subst d
    simp [abs_of_nonneg (sub_nonneg.mpr h₀), max_eq_right (by linarith : 0 ≤ 1-(y-k))]
  by_cases hs : d = k + 1
  · subst d
    simp [abs_of_nonpos (by linarith : y - (k + 1 : ℝ) ≤ 0), hk]
    rw [max_eq_right (by linarith)]
    ring
  simp only [if_neg hk, if_neg hs, mul_zero, add_zero, max_eq_left_iff]
  rcases lt_or_gt_of_ne hk with h | h
  · have : (d : ℝ) + 1 ≤ k := by exact_mod_cast (show d + 1 ≤ k by omega)
    rw [abs_of_nonneg (by linarith : 0 ≤ y - d)]; linarith
  · have : (k : ℝ) + 2 ≤ d := by exact_mod_cast (show k + 2 ≤ d by omega)
    rw [abs_of_nonpos (by linarith : y - d ≤ 0)]; linarith

private theorem sumIndicator (A B : Finset ℤ) (k : ℤ) :
    (∑ p ∈ A ×ˢ B, if p.2 - p.1 = k then (1 : ℝ) else 0) = Overlap A B (-k) := by
  simp only [Finset.sum_boole, Overlap, Finset.product_eq_sprod]
  congr 2
  apply Finset.filter_congr
  intro p _
  omega

theorem stepOverlap_eq (n : ℕ) (A B : Finset ℤ) (x : ℝ) :
    let y := (n : ℝ) * x
    let k := ⌊y⌋
    let θ := y - k
    stepOverlap n A B x =
      ((1 - θ) * Overlap A B (-k) + θ * Overlap A B (-(k+1))) / n := by
  dsimp only
  unfold stepOverlap tent
  simp_rw [tentWeights _ _ _ (Int.floor_le _) (Int.lt_floor_add_one _)]
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sumIndicator, sumIndicator]

theorem overlap_le_max (A B : Finset ℤ) (k : ℤ) : Overlap A B k ≤ MaxOverlap A B := by
  apply le_ciSup _ k
  refine ⟨(A ×ˢ B).card, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact Finset.card_filter_le _ _

theorem stepOverlap_le (n : ℕ) (A B : Finset ℤ) (x : ℝ) :
    stepOverlap n A B x ≤ (MaxOverlap A B : ℝ) / n := by
  rw [stepOverlap_eq]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  set y := (n : ℝ) * x
  set k := ⌊y⌋
  have h₀ : 0 ≤ y - k := sub_nonneg.mpr (Int.floor_le _)
  have h₁ : 0 ≤ 1 - (y - k) := by linarith [Int.lt_floor_add_one y]
  have h (j : ℤ) : (Overlap A B j : ℝ) ≤ MaxOverlap A B := by exact_mod_cast overlap_le_max A B j
  nlinarith [mul_le_mul_of_nonneg_left (h (-k)) h₁,
    mul_le_mul_of_nonneg_left (h (-(k+1))) h₀]

end Erdos36Lower
