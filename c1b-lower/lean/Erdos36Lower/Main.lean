import Erdos36Lower.Verified
import Erdos36Lower.Infeasible
import Erdos36Lower.Row1
import Erdos36Lower.Row2
import Erdos36Lower.Row3
import Erdos36Lower.Row4
import Erdos36Lower.Row5
import Erdos36Lower.Row6
import Erdos36Lower.Row7
import Erdos36Lower.Row8
import Erdos36Lower.Row9
import Erdos36Lower.Row10
import Erdos36Lower.Row11
import Erdos36Lower.Row12
import Erdos36Lower.Row13
import Erdos36Lower.Row14
import Erdos36Lower.Row15
import Erdos36Lower.Row16
import Erdos36Lower.Row17
import Erdos36Lower.Row18
import Erdos36Lower.Row19
import Erdos36Lower.Row20
import Erdos36Lower.Row21
import Erdos36Lower.Row22
import Erdos36Lower.Row23
import Erdos36Lower.Row24
import Erdos36Lower.Row25
import Erdos36Lower.Row26
import Erdos36Lower.Row27

/-! The uniform lower bound and its asymptotic consequences for Erdős problem 36. -/
namespace Erdos36Lower
open Erdos36 Filter Real

private theorem normalized_bound {n : ℕ} (hn : 0<n) {C D : Finset ℤ} (hd : Disjoint C D)
    (hu : C ∪ D = Finset.Icc (1:ℤ) (2*n)) (hC : C.card=n)
    (he : 0 ≤ moment n C id) (hp : 0 ≤ moment n C (fun t => cos (π*t))) :
    (0.3800 : ℝ) ≤ (MaxOverlap C D:ℝ)/n := by
  have hc : C ⊆ Finset.Icc (1:ℤ) (2*n) := hu ▸ Finset.subset_union_left
  have p := abs_le.mp (moment_abs_le_one hn hC (continuous_cs 2) (fun _ => abs_cos_le_one _))
  have q := abs_le.mp (moment_abs_le_one hn hC (continuous_sn 2) (fun _ => abs_sin_le_one _))
  have hf : (cs 2) = fun t => cos (π*t) := by funext t; simp [cs]
  have hg : (sn 2) = fun t => sin (π*t) := by funext t; simp [sn]
  obtain ⟨i,hi⟩ := boxes_cover _ _ _ he (mean_le_half hn hc) (by simpa only [hf] using hp) p.2 q.1 q.2
  fin_cases i
  · rw [hg] at hi
    exact (leaf_zero_impossible hn hc _ hi).elim
  · apply row_applies hn hd hu hC row1 row1_checked
    have hbox : BoxOf row1.box = leafBox 1 := by norm_num [BoxOf, row1, leafBox]
    rwa [hbox]
  · apply row_applies hn hd hu hC row2 row2_checked
    have hbox : BoxOf row2.box = leafBox 2 := by norm_num [BoxOf, row2, leafBox]
    rwa [hbox]
  · apply row_applies hn hd hu hC row3 row3_checked
    have hbox : BoxOf row3.box = leafBox 3 := by norm_num [BoxOf, row3, leafBox]
    rwa [hbox]
  · apply row_applies hn hd hu hC row4 row4_checked
    have hbox : BoxOf row4.box = leafBox 4 := by norm_num [BoxOf, row4, leafBox]
    rwa [hbox]
  · apply row_applies hn hd hu hC row5 row5_checked
    have hbox : BoxOf row5.box = leafBox 5 := by norm_num [BoxOf, row5, leafBox]
    rwa [hbox]
  · apply row_applies hn hd hu hC row6 row6_checked
    have hbox : BoxOf row6.box = leafBox 6 := by norm_num [BoxOf, row6, leafBox]
    rwa [hbox]
  · apply row_applies hn hd hu hC row7 row7_checked
    have hbox : BoxOf row7.box = leafBox 7 := by norm_num [BoxOf, row7, leafBox]
    rwa [hbox]
  · apply row_applies hn hd hu hC row8 row8_checked
    have hbox : BoxOf row8.box = leafBox 8 := by norm_num [BoxOf, row8, leafBox]
    rwa [hbox]
  · apply row_applies hn hd hu hC row9 row9_checked
    have hbox : BoxOf row9.box = leafBox 9 := by norm_num [BoxOf, row9, leafBox]
    rwa [hbox]
  · apply row_applies hn hd hu hC row10 row10_checked
    have hbox : BoxOf row10.box = leafBox 10 := by norm_num [BoxOf, row10, leafBox]
    rwa [hbox]
  · apply row_applies hn hd hu hC row11 row11_checked
    have hbox : BoxOf row11.box = leafBox 11 := by norm_num [BoxOf, row11, leafBox]
    rwa [hbox]
  · apply row_applies hn hd hu hC row12 row12_checked
    have hbox : BoxOf row12.box = leafBox 12 := by norm_num [BoxOf, row12, leafBox]
    rwa [hbox]
  · apply row_applies hn hd hu hC row13 row13_checked
    have hbox : BoxOf row13.box = leafBox 13 := by norm_num [BoxOf, row13, leafBox]
    rwa [hbox]
  · apply row_applies hn hd hu hC row14 row14_checked
    have hbox : BoxOf row14.box = leafBox 14 := by norm_num [BoxOf, row14, leafBox]
    rwa [hbox]
  · apply row_applies hn hd hu hC row15 row15_checked
    have hbox : BoxOf row15.box = leafBox 15 := by norm_num [BoxOf, row15, leafBox]
    rwa [hbox]
  · apply row_applies hn hd hu hC row16 row16_checked
    have hbox : BoxOf row16.box = leafBox 16 := by norm_num [BoxOf, row16, leafBox]
    rwa [hbox]
  · apply row_applies hn hd hu hC row17 row17_checked
    have hbox : BoxOf row17.box = leafBox 17 := by norm_num [BoxOf, row17, leafBox]
    rwa [hbox]
  · apply row_applies hn hd hu hC row18 row18_checked
    have hbox : BoxOf row18.box = leafBox 18 := by norm_num [BoxOf, row18, leafBox]
    rwa [hbox]
  · apply row_applies hn hd hu hC row19 row19_checked
    have hbox : BoxOf row19.box = leafBox 19 := by norm_num [BoxOf, row19, leafBox]
    rwa [hbox]
  · apply row_applies hn hd hu hC row20 row20_checked
    have hbox : BoxOf row20.box = leafBox 20 := by norm_num [BoxOf, row20, leafBox]
    rwa [hbox]
  · apply row_applies hn hd hu hC row21 row21_checked
    have hbox : BoxOf row21.box = leafBox 21 := by norm_num [BoxOf, row21, leafBox]
    rwa [hbox]
  · apply row_applies hn hd hu hC row22 row22_checked
    have hbox : BoxOf row22.box = leafBox 22 := by norm_num [BoxOf, row22, leafBox]
    rwa [hbox]
  · apply row_applies hn hd hu hC row23 row23_checked
    have hbox : BoxOf row23.box = leafBox 23 := by norm_num [BoxOf, row23, leafBox]
    rwa [hbox]
  · apply row_applies hn hd hu hC row24 row24_checked
    have hbox : BoxOf row24.box = leafBox 24 := by norm_num [BoxOf, row24, leafBox]
    rwa [hbox]
  · apply row_applies hn hd hu hC row25 row25_checked
    have hbox : BoxOf row25.box = leafBox 25 := by norm_num [BoxOf, row25, leafBox]
    rwa [hbox]
  · apply row_applies hn hd hu hC row26 row26_checked
    have hbox : BoxOf row26.box = leafBox 26 := by norm_num [BoxOf, row26, leafBox]
    rwa [hbox]
  · apply row_applies hn hd hu hC row27 row27_checked
    have hbox : BoxOf row27.box = leafBox 27 := by
      change BoxOf row27.box = ⟨1/4, 1/2, 0, 1, -1, 1⟩
      norm_num [BoxOf, row27]
    rwa [hbox]

theorem minOverlap_ge_03800 : ∀ n : ℕ, 1 ≤ n → (0.3800 : ℝ) ≤ MinOverlapQuotient n := by
  apply quotient_lower_of_partitions
  intro n hn A B hd hu hA hB
  obtain ⟨C,D,hdis,hunion,hC,_,he,hp,hmax⟩ := normalized_partition hn A B hd hu hA hB
  exact (normalized_bound hn hdis hunion hC he hp).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast hmax) (Nat.cast_nonneg n))

theorem white_2022_proved : (0.379005 : ℝ) ≤ atTop.liminf MinOverlapQuotient :=
  (by norm_num : (0.379005 : ℝ) ≤ 0.3800).trans (le_liminf_of_uniform minOverlap_ge_03800)

theorem beats_white_2022 : ∃ c : ℝ, (0.379005 : ℝ) < c ∧ c ≤ atTop.liminf MinOverlapQuotient :=
  ⟨0.3800, by norm_num, le_liminf_of_uniform minOverlap_ge_03800⟩

end Erdos36Lower
