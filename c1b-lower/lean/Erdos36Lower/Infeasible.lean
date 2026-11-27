import Erdos36Lower.Bathtub
import Erdos36Lower.Coverage
import Erdos36Lower.Trig

/-! The first leaf is excluded by a 64-cell estimate on the sine moment. -/
open Real MeasureTheory intervalIntegral Erdos36Lower.Ball
namespace Erdos36Lower

private def midNum (i : ℕ) : ℤ := 2*(i:ℤ)-63
private def cellUpper (i : ℕ) : ℤ :=
  let b := trigBall (midNum i) 64
  max 0 ((midNum i+5)*288230376151711744 - b.im + b.r)

private lemma upperSum : (∑ i ∈ Finset.range 64, cellUpper i) < 16*(SC : ℤ) := by
  decide +kernel

private noncomputable def grid (i : ℕ) : ℝ := -1+(i:ℝ)/32

private theorem neg_sine_integral :
    (∫ t in (-1 : ℝ)..1, max 0 (t-sin (π*t))) < 1/2 := by
  let f := fun t : ℝ => max 0 (t-sin (π*t))
  have hc : Continuous f := by dsimp [f]; fun_prop
  have localBound (i : ℕ) (hi : i < 64) :
      (∫ t in grid i..grid (i+1), f t) ≤ (cellUpper i:ℝ)/SC /32 := by
    have hgrid : grid (i+1) - grid i = 1/32 := by simp [grid]; ring
    have hinterval : grid i ≤ grid (i+1) := by linarith
    have hp : (midNum i).natAbs ≤ 32*64 := by
      unfold midNum
      omega
    have hs := (trigBall_bounds (midNum i) (by decide : 0 < 64) hp).2
    let b := trigBall (midNum i) 64
    have hub : ((midNum i + 5 : ℤ) : ℝ)*288230376151711744 - b.im + b.r ≤ (cellUpper i:ℝ) := by
      exact_mod_cast (le_max_right 0 ((midNum i+5)*288230376151711744 - b.im + (b.r:ℤ)))
    have hz : (0:ℝ) ≤ (cellUpper i : ℝ) := by exact_mod_cast (le_max_left 0 _ : 0 ≤ cellUpper i)
    have hval (t : ℝ) (ht : t ∈ Set.Icc (grid i) (grid (i+1))) : f t ≤ (cellUpper i:ℝ)/SC := by
      let m := (midNum i : ℝ)/64
      have hdist : |t-m| ≤ 1/64 := by
        obtain ⟨h₀,h₁⟩ := ht
        simp [grid] at h₀ h₁
        dsimp [m, midNum]; push_cast; rw [abs_le]; constructor <;> linarith
      have hs' := Real.abs_sin_sub_sin_le (π*m) (π*t)
      rw [← mul_sub,abs_mul,abs_of_pos pi_pos,abs_sub_comm m t] at hs'
      have hh : |sin (π*m)-sin (π*t)| ≤ 4*(1/64) := hs'.trans
        (mul_le_mul Real.pi_lt_four.le hdist (abs_nonneg _) (by norm_num))
      have h := (abs_le.mp hs).1
      change -((b.r:ℝ)/SC) ≤ sin (π*m)-(b.im:ℝ)/SC at h
      simp only [Int.cast_add,Int.cast_ofNat] at hub
      change max 0 _ ≤ _
      apply max_le (div_nonneg hz SC_pos.le)
      have htm := (abs_le.mp hdist).2
      have hsm := (abs_le.mp hh).2
      dsimp [m] at *
      norm_num [SC] at h ⊢
      linarith
    have h := intervalIntegral.integral_mono_on (μ := volume) hinterval (hc.intervalIntegrable _ _)
      intervalIntegrable_const hval
    rw [intervalIntegral.integral_const,smul_eq_mul,hgrid] at h
    linarith
  have htot := Finset.sum_le_sum (s := Finset.range 64) (fun i hi => localBound i (Finset.mem_range.mp hi))
  rw [sum_integral_adjacent_intervals (fun i _ => hc.intervalIntegrable _ _),
    ← Finset.sum_div, ← Finset.sum_div, ← Int.cast_sum] at htot
  have hg₀ : grid 0 = -1 := by norm_num [grid]
  have hg₁ : grid 64 = 1 := by norm_num [grid]
  rw [hg₀,hg₁] at htot
  apply htot.trans_lt
  have hh : ((∑ i ∈ Finset.range 64,cellUpper i : ℤ):ℝ) < 16*(SC : ℝ) := by exact_mod_cast upperSum
  rw [div_lt_iff₀ (by norm_num : (0:ℝ)<32),div_lt_iff₀ SC_pos]
  linarith

theorem leaf_zero_impossible {n : ℕ} (hn : 0 < n) {A : Finset ℤ}
    (ha : A ⊆ Finset.Icc 1 (2*(n:ℤ))) (p : ℝ) :
    ¬ (leafBox 0).Contains (moment n A id) p (moment n A (fun t => sin (π*t))) := by
  rintro ⟨he,_,_,_,_,hb⟩
  change 0 ≤ moment n A id at he
  change moment n A (fun t => sin (π*t)) ≤ -1/2 at hb
  let f := fun t : ℝ => max 0 (t-sin (π*t))
  have hc : Continuous f := by dsimp [f]; fun_prop
  have hs := moment_mono (n := n) A (f := fun t => t-sin (π*t)) (by fun_prop) hc
    (fun t => le_max_right 0 _)
  rw [moment_sub _ _ (f := fun t : ℝ => t) (g := fun t => sin (π*t)) continuous_id (by fun_prop)] at hs
  change moment n A id - _ ≤ _ at hs
  have hsum := moment_le_full hn ha hc (fun t => le_max_left 0 _)
  exact (not_lt_of_ge (by linarith : (1/2:ℝ) ≤ ∫ t in (-1:ℝ)..1, f t)) neg_sine_integral

end Erdos36Lower
