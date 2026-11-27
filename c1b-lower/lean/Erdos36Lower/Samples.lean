import Erdos36Lower.Table
import Erdos36Lower.RowCheck

/-! Periodic lookup gives rigorous cosine and sine intervals at every integer grid index. -/
namespace Erdos36Lower
open Erdos36Lower.Ball Real

private theorem scaled_error {v y : ℤ} {r : ℕ} {z : ℝ}
    (h : (v*(SC:ℤ)-y*100000000).natAbs+r*100000000 ≤ 2*SC)
    (hz : |z-(y:ℝ)/SC| ≤ (r:ℝ)/SC) : |z-(v:ℝ)/100000000| ≤ 2/100000000 := by
  have h' : |(v:ℝ)*(SC:ℝ)-(y:ℝ)*100000000|+(r:ℝ)*100000000 ≤ 2*(SC:ℝ) := by
    have hh := Int.ofNat_le.mpr h
    push_cast at hh
    exact_mod_cast hh
  have hdiff : |(y:ℝ)/SC-v/100000000| =
      |(v:ℝ)*(SC:ℝ)-(y:ℝ)*100000000| / (100000000*(SC:ℝ)) := by
    rw [← abs_sub_comm, show (v:ℝ)/100000000-y/SC =
      (v*SC-y*100000000)/(100000000*(SC:ℝ)) by field_simp [SC_pos.ne'], abs_div,abs_of_pos (mul_pos (by norm_num) SC_pos)]
  calc _ ≤ |z-(y:ℝ)/SC| + |(y:ℝ)/SC-v/100000000| := abs_sub_le _ _ _
       _ ≤ _ := by rw [hdiff]; norm_num [SC] at hz h' ⊢; linarith

theorem samples_enclose (k : ℤ) :
    |cos (π*(k/576))-(trigRead k).1/100000000| ≤ 2/100000000 ∧
    |sin (π*(k/576))-(trigRead k).2/100000000| ≤ 2/100000000 := by
  let i := (k%1152).toNat
  have hi : i < 1152 := by dsimp [i]; omega
  have h := sampleOK_all i hi
  change decide (_ ∧ _) = true at h
  have hh := of_decide_eq_true h
  have ht := trigBall_bounds (i:ℤ) (by decide : 0 < 576) (by simp; omega)
  have he : π*((k:ℝ)/576) = π*((i:ℝ)/576)+(k/1152:ℤ)*(2*π) := by
    have h' : (k:ℝ) = (i:ℝ)+((k/1152:ℤ):ℝ)*1152 := by exact_mod_cast (show k=(i:ℤ)+(k/1152)*1152 by dsimp [i]; omega)
    linear_combination π/576*h'
  rw [he,cos_add_int_mul_two_pi,sin_add_int_mul_two_pi]
  push_cast at ht
  exact ⟨scaled_error hh.1 ht.1,scaled_error hh.2 ht.2⟩

end Erdos36Lower
