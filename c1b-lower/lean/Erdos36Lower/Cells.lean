import Erdos36Lower.Rectangle

/-! The integral of a continuous test over a grid cell and over differences of two cells. -/
open intervalIntegral MeasureTheory
namespace Erdos36Lower

noncomputable def edge (n : ℕ) (i : ℤ) : ℝ := -1 + (i : ℝ) / n

noncomputable def cell (n : ℕ) (i : ℤ) (F : ℝ → ℝ) : ℝ :=
  ∫ t in edge n (i-1)..edge n i, F t

noncomputable def moment (n : ℕ) (A : Finset ℤ) (F : ℝ → ℝ) : ℝ :=
  ∑ i ∈ A, cell n i F

lemma edge_succ (n : ℕ) (i : ℤ) : edge n (i-1) + 1/(n : ℝ) = edge n i := by
  simp [edge, sub_div]
  ring

lemma cell_one (n : ℕ) (i : ℤ) : cell n i (fun _ => 1) = 1/(n : ℝ) := by
  simp [cell, ← edge_succ n i]

lemma continuous_tent (n : ℕ) (d : ℤ) : Continuous (tent n d) := by unfold tent; fun_prop
lemma continuous_stepOverlap (n : ℕ) (A B : Finset ℤ) : Continuous (stepOverlap n A B) :=
  continuous_finsetSum _ fun p _ => continuous_tent n (p.2-p.1)

theorem cell_pairing {n : ℕ} (hn : 0 < n) {i j : ℤ}
    (hi : i ∈ Finset.Icc (1 : ℤ) (2*n)) (hj : j ∈ Finset.Icc (1 : ℤ) (2*n))
    {H : ℝ → ℝ} (hc : Continuous H) :
    (∫ x in (-2 : ℝ)..2, tent n (j-i) x * H x) =
    cell n i (fun t => cell n j (fun s => H (s-t))) := by
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set w := 1/(n : ℝ)
  have hd : edge n (j-1) - edge n (i-1) = (↑(j-i : ℤ) : ℝ) / n := by
    simp only [edge, Int.cast_sub, Int.cast_one]; ring
  have hi' := Finset.mem_Icc.mp hi
  have hj' := Finset.mem_Icc.mp hj
  have hL : (-2 : ℝ) ≤ (↑(j-i : ℤ) : ℝ)/n - w := by
    unfold w
    rw [← sub_div, le_div_iff₀ hp]
    exact_mod_cast (show -2*(n : ℤ) ≤ (j-i)-1 by omega)
  have hU : (↑(j-i : ℤ) : ℝ)/n + w ≤ 2 := by
    unfold w
    rw [← add_div, div_le_iff₀ hp]
    exact_mod_cast (show (j-i)+1 ≤ 2*(n : ℤ) by omega)
  have h := rectangle_pairing hc (edge n (i-1)) (edge n (j-1)) w
  dsimp only at h
  rw [hd, edge_succ, edge_succ] at h
  simp_rw [tent_eq hn]
  exact (triangle_pairing hc _ w _ _ (by positivity) hL hU).trans h.symm

theorem pair_sum {n : ℕ} (hn : 0 < n) {A B : Finset ℤ}
    (ha : A ⊆ Finset.Icc 1 (2*(n:ℤ))) (hb : B ⊆ Finset.Icc 1 (2*(n:ℤ)))
    {H : ℝ → ℝ} (hc : Continuous H) :
    (∫ x in (-2 : ℝ)..2, stepOverlap n A B x * H x) =
      ∑ i ∈ A, ∑ j ∈ B, cell n i (fun t => cell n j (fun s => H (s-t))) := by
  simp only [stepOverlap, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum (fun p _ => ((continuous_tent n (p.2-p.1)).mul hc).intervalIntegrable _ _),
    Finset.sum_product]
  exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => cell_pairing hn (ha hi) (hb hj) hc

theorem integral_stepOverlap {n : ℕ} (hn : 0 < n) {A B : Finset ℤ}
    (ha : A ⊆ Finset.Icc 1 (2*(n:ℤ))) (hb : B ⊆ Finset.Icc 1 (2*(n:ℤ)))
    (hA : A.card = n) (hB : B.card = n) :
    (∫ x in (-2 : ℝ)..2, stepOverlap n A B x) = 1 := by
  have h := pair_sum hn ha hb (H := fun _ => 1) continuous_const
  simp only [mul_one,cell_one] at h
  rw [h]
  have hconst (i : ℤ) : cell n i (fun _ => 1/(n : ℝ)) = (1/(n : ℝ))^2 := by
    rw [cell, intervalIntegral.integral_const, smul_eq_mul]
    rw [show edge n i - edge n (i-1) = 1/(n:ℝ) by linarith [edge_succ n i]]
    ring
  simp only [hconst, Finset.sum_const, nsmul_eq_mul, hA, hB]
  field_simp

end Erdos36Lower
