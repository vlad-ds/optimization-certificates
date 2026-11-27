import Erdos36Lower.Cells
import Erdos36Lower.Reduction

/-! Balanced step profiles on half-open cells and their translated correlation. -/
open MeasureTheory Set
namespace Erdos36Lower

noncomputable def pulse (a b : ℝ) : ℝ → ℝ := (Ioc a b).indicator (fun _ => 1)
noncomputable def profile (n : ℕ) (A : Finset ℤ) (x : ℝ) : ℝ :=
  ∑ i ∈ A, pulse (edge n (i-1)) (edge n i) x

theorem measurable_pulse (a b : ℝ) : Measurable (pulse a b) := measurable_const.indicator measurableSet_Ioc
theorem integrable_pulse (a b : ℝ) : Integrable (pulse a b) :=
  (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp [Real.volume_Ioc]))
theorem integral_pulse (a b : ℝ) : ∫ x, pulse a b x = max (b-a) 0 := by
  simp [pulse,Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal']
theorem integral_profile {n : ℕ} (hn : 0 < n) (A : Finset ℤ) (hA : A.card = n) :
    ∫ x, profile n A x = 1 := by
  unfold profile
  rw [integral_finsetSum _ fun _ _ => integrable_pulse _ _]
  simp_rw [integral_pulse, show ∀ i : ℤ, edge n i - edge n (i-1) = 1/(n:ℝ) from
    fun i => by linarith [edge_succ n i], max_eq_left (by positivity : 0 ≤ 1/(n:ℝ))]
  simp [hA, hn.ne']

private theorem clipped_mul (a b c d x : ℝ) : (fun t => pulse a b t * pulse c d (t+x)) =
    pulse (max a (c-x)) (min b (d-x)) := by
  funext t
  simp only [pulse, indicator_apply, mem_Ioc, max_lt_iff, le_min_iff]
  have hiff : ((a < t ∧ c-x < t) ∧ t ≤ b ∧ t ≤ d-x) ↔ ((a < t ∧ t ≤ b) ∧ (c < t+x ∧ t+x ≤ d)) := by
    constructor <;> rintro ⟨⟨_,_⟩,_,_⟩ <;> exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  simp only [hiff]
  split_ifs <;> simp_all

theorem pulse_pair (a b w x : ℝ) :
    (∫ t, pulse a (a+w) t * pulse b (b+w) (t+x)) = max 0 (w-|x-(b-a)|) := by
  rw [clipped_mul, integral_pulse, max_comm]
  congr 1
  rcases le_total x (b-a) with h | h
  · rw [max_eq_right (by linarith), min_eq_left (by linarith), abs_of_nonpos (by linarith)]
    ring
  · rw [max_eq_left (by linarith), min_eq_right (by linarith), abs_of_nonneg (by linarith)]
    ring

theorem profile_correlation {n : ℕ} (hn : 0 < n) (A B : Finset ℤ) (x : ℝ) :
    (∫ t, profile n A t * profile n B (t+x)) = stepOverlap n A B x := by
  let f (i j : ℤ) (t : ℝ) := pulse (edge n (i-1)) (edge n i) t *
    pulse (edge n (j-1)) (edge n j) (t+x)
  have hf (i j : ℤ) : Integrable (f i j) := by
    unfold f
    rw [clipped_mul]
    exact integrable_pulse _ _
  have h (t : ℝ) : profile n A t * profile n B (t+x) = ∑ i ∈ A, ∑ j ∈ B, f i j t := by
    simp [profile,f,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_comm
  simp_rw [h]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hf i j]
  simp_rw [integral_finsetSum _ fun j _ => hf _ j]
  rw [stepOverlap,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold f
  have h := pulse_pair (edge n (i-1)) (edge n (j-1)) (1/(n:ℝ)) x
  rw [edge_succ, edge_succ] at h
  rw [h,tent_eq hn]
  congr 3
  simp [edge,sub_div]

theorem profile_lookup {n : ℕ} (hn : 0 < n) (A : Finset ℤ) (t : ℝ) :
    profile n A t = if ⌈(t+1)*n⌉ ∈ A then 1 else 0 := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have he (i : ℤ) : t ∈ Ioc (edge n (i-1)) (edge n i) ↔ ⌈(t+1)*n⌉ = i := by
    rw [Int.ceil_eq_iff]
    simp only [mem_Ioc, edge, Int.cast_sub, Int.cast_one]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨(div_lt_iff₀ hp).mp (by linarith), (le_div_iff₀ hp).mp (by linarith)⟩
    · rintro ⟨h₁,h₂⟩
      constructor
      · linarith [(div_lt_iff₀ hp).mpr h₁]
      · linarith [(le_div_iff₀ hp).mpr h₂]
  simp [profile,pulse,indicator_apply,he]

theorem full_profile {n : ℕ} (hn : 0 < n) (t : ℝ) :
    profile n (Finset.Icc (1:ℤ) (2*n)) t = pulse (-1) 1 t := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [profile_lookup hn]
  simp only [Finset.mem_Icc,pulse,Set.indicator_apply,Set.mem_Ioc]
  congr 1
  rw [show (1:ℤ) ≤ ⌈(t+1)*n⌉ ↔ 0 < (t+1)*n by
    have h := (Int.lt_ceil (a := (t+1)*n) (z := 0))
    simpa only [Int.cast_zero, ← Int.add_one_le_iff, zero_add] using h, Int.ceil_le]
  push_cast
  apply propext
  constructor
  · rintro ⟨h₁,h₂⟩
    constructor
    · nlinarith [(mul_pos_iff_of_pos_right hp).mp h₁]
    · nlinarith [(le_of_mul_le_mul_right h₂ hp)]
  · rintro ⟨h₁,h₂⟩
    exact ⟨mul_pos (by linarith) hp, mul_le_mul_of_nonneg_right (by linarith) hp.le⟩

theorem profile_union {n : ℕ} {A B : Finset ℤ} (hd : Disjoint A B) (t : ℝ) :
    profile n (A ∪ B) t = profile n A t + profile n B t :=
  Finset.sum_union hd

/-- Uniform continuous lower bounds transfer to every positive discrete size. -/
theorem quotient_of_profile_bound {c : ℝ}
    (hc : ∀ f : ℝ → ℝ, Measurable f →
      (∀ t, 0 ≤ f t ∧ f t ≤ pulse (-1) 1 t) →
      (∫ t, f t) = 1 →
      c ≤ sSup (Set.range (fun x : ℝ => ∫ t, f t * (pulse (-1) 1 (t+x)-f (t+x))))) :
    ∀ n : ℕ, 1 ≤ n → c ≤ Erdos36.MinOverlapQuotient n := by
  apply quotient_lower_of_partitions
  intro n hn A B hd hu hA hB
  have hab (t : ℝ) : profile n A t + profile n B t = pulse (-1) 1 t := by
    rw [← profile_union hd, hu, full_profile hn]
  have pos (S : Finset ℤ) (t : ℝ) : 0 ≤ profile n S t := by
    rw [profile_lookup hn]; split <;> norm_num
  have h := hc (profile n A) (Finset.measurable_sum _ fun _ _ => measurable_pulse _ _)
    (fun t => ⟨pos A t, by linarith [pos B t, hab t]⟩) (integral_profile hn A hA)
  apply h.trans
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨x,rfl⟩
  simp_rw [show ∀ t, pulse (-1) 1 (t+x) - profile n A (t+x) = profile n B (t+x) from
    fun t => by linarith [hab (t+x)], profile_correlation hn]
  exact stepOverlap_le _ _ _ _

end Erdos36Lower
