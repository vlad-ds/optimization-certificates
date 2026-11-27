import Erdos36Lower.Dual

/-! Reflection of the grid and exchange of the two colors normalize the signs of the moments. -/
namespace Erdos36Lower
open Real intervalIntegral

def reverseIndex (n : ℕ) : ℤ ↪ ℤ := ⟨fun i => 2*(n:ℤ)+1-i, fun _ _ h => by dsimp at h; omega⟩
@[simp] theorem reverse_apply (n : ℕ) (i : ℤ) : reverseIndex n i = 2*(n:ℤ)+1-i := rfl

def reverseSet (n : ℕ) (A : Finset ℤ) := A.map (reverseIndex n)

theorem reverse_full (n : ℕ) :
    reverseSet n (Finset.Icc (1:ℤ) (2*n)) = Finset.Icc (1:ℤ) (2*n) := by
  ext i
  simp only [reverseSet, Finset.mem_map,Finset.mem_Icc,reverse_apply]
  constructor
  · rintro ⟨j,⟨_,_⟩,rfl⟩; constructor <;> omega
  · rintro ⟨_,_⟩; exact ⟨2*(n:ℤ)+1-i, ⟨by omega,by omega⟩,by omega⟩

theorem reverse_moment {n : ℕ} (hn : 0 < n) (A : Finset ℤ) (H : ℝ → ℝ) :
    moment n (reverseSet n A) H = moment n A (fun t => H (-t)) := by
  simp only [reverseSet,moment,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i _
  rw [cell,cell, integral_comp_neg]
  congr 1 <;> simp only [reverse_apply,edge,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Int.cast_one] <;> field_simp <;> ring

theorem reverse_overlap (n : ℕ) (A B : Finset ℤ) (x : ℝ) :
    stepOverlap n (reverseSet n A) (reverseSet n B) x = stepOverlap n A B (-x) := by
  simp only [stepOverlap,Finset.sum_product,reverseSet,Finset.sum_map,reverse_apply]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  unfold tent
  simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Int.cast_one]
  rw [show (n:ℝ)*x-((2*n+1-j)-(2*n+1-i)) = -((n:ℝ)*(-x)-(j-i)) by ring, abs_neg]

theorem moment_union (n : ℕ) {A B : Finset ℤ} (hd : Disjoint A B) (H : ℝ → ℝ) :
    moment n (A ∪ B) H = moment n A H + moment n B H := Finset.sum_union hd

theorem neg_moment (n : ℕ) (A : Finset ℤ) (H : ℝ → ℝ) :
    moment n A (fun t => -H t) = -moment n A H := by
  simp [moment,cell,intervalIntegral.integral_neg]

theorem moment_abs_le_one {n : ℕ} (hn : 0 < n) {A : Finset ℤ} (ha : A.card=n)
    {H : ℝ → ℝ} (hc : Continuous H) (h : ∀ t, |H t| ≤ 1) : |moment n A H| ≤ 1 := by
  rw [abs_le]
  constructor
  · simpa only [moment_const hn ha] using
      moment_mono (n := n) A (f := fun _ => -1) continuous_const hc (fun t => (abs_le.mp (h t)).1)
  · simpa only [moment_const hn ha] using
      moment_mono (n := n) A (g := fun _ => 1) hc continuous_const (fun t => (abs_le.mp (h t)).2)

theorem mean_le_half {n : ℕ} (hn : 0 < n) {A : Finset ℤ}
    (ha : A ⊆ Finset.Icc (1:ℤ) (2*n)) : moment n A id ≤ 1/2 := by
  let f (x:ℝ) := max 0 x
  have hc : Continuous f := continuous_const.max continuous_id
  have h := (moment_mono (n := n) A continuous_id hc (fun t => le_max_right 0 t)).trans
    (moment_le_full hn ha hc (fun t => le_max_left 0 t))
  apply h.trans
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0) (hc.intervalIntegrable 0 1)]
  have hl : (∫ t in (-1:ℝ)..0, f t) = 0 := by
    calc _ = ∫ _ in (-1:ℝ)..0, (0:ℝ) := by
            apply integral_congr; intro t ht; rw [Set.uIcc_of_le (by norm_num)] at ht
            exact max_eq_left ht.2
         _ = 0 := by simp
  have hr : (∫ t in (0:ℝ)..1, f t) = ∫ t in (0:ℝ)..1, t := by
    apply integral_congr; intro t ht; rw [Set.uIcc_of_le (by norm_num)] at ht
    exact max_eq_right ht.1
  rw [hl,hr,integral_id]; norm_num

theorem stepOverlap_at {n : ℕ} (hn : 0 < n) (A B : Finset ℤ) (k : ℤ) :
    stepOverlap n A B (-(k:ℝ)/n) = (Erdos36.Overlap A B k:ℝ)/n := by
  rw [stepOverlap_eq]
  have hp : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hx : (n:ℝ)*(-(k:ℝ)/n) = ((-k:ℤ):ℝ) := by push_cast; field_simp
  simp only [hx, Int.floor_intCast, sub_self, sub_zero, one_mul, zero_mul, add_zero, neg_neg]

private theorem max_le_of_step {n : ℕ} (hn : 0 < n) {A B C D : Finset ℤ}
    (h : ∀ x, stepOverlap n A B x ≤ (Erdos36.MaxOverlap C D:ℝ)/n) :
    Erdos36.MaxOverlap A B ≤ Erdos36.MaxOverlap C D := by
  apply ciSup_le
  intro k
  have h' := h (-(k:ℝ)/n)
  rw [stepOverlap_at hn] at h'
  exact_mod_cast ((div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hn)).mp h')

theorem normalized_partition {n : ℕ} (hn : 0 < n) (A B : Finset ℤ)
    (hd : Disjoint A B) (hu : A ∪ B = Finset.Icc (1:ℤ) (2*n)) (hA : A.card=n) (hB : B.card=n) :
    ∃ C D : Finset ℤ, Disjoint C D ∧ C ∪ D = Finset.Icc (1:ℤ) (2*n) ∧ C.card=n ∧ D.card=n ∧
      0 ≤ moment n C id ∧ 0 ≤ moment n C (fun t => cos (π*t)) ∧ Erdos36.MaxOverlap C D ≤ Erdos36.MaxOverlap A B := by
  let P := fun t => cos (π*t)
  have hP : Continuous P := by dsimp [P]; fun_prop
  have hsym (C D : Finset ℤ) (hd' : Disjoint C D) (hu' : C ∪ D = Finset.Icc (1:ℤ) (2*n))
      (hC : C.card=n) (hD : D.card=n) (hp : 0 ≤ moment n C P)
      (hmax : Erdos36.MaxOverlap C D ≤ Erdos36.MaxOverlap A B) :
      ∃ C D : Finset ℤ, Disjoint C D ∧ C ∪ D = Finset.Icc (1:ℤ) (2*n) ∧ C.card=n ∧ D.card=n ∧
        0 ≤ moment n C id ∧ 0 ≤ moment n C P ∧ Erdos36.MaxOverlap C D ≤ Erdos36.MaxOverlap A B := by
    rcases le_total 0 (moment n C id) with he | he
    · exact ⟨C,D,hd',hu',hC,hD,he,hp,hmax⟩
    refine ⟨reverseSet n C,reverseSet n D,(Finset.disjoint_map _).mpr hd',?_,by simpa [reverseSet] using hC,
      by simpa [reverseSet] using hD,?_,?_,?_⟩
    · rw [reverseSet,reverseSet,← Finset.map_union,hu']; exact reverse_full _
    · rw [reverse_moment hn]
      change 0 ≤ moment n C (fun t => -id t)
      rw [neg_moment]; linarith
    · simpa [reverse_moment hn,P] using hp
    · apply le_trans _ hmax
      apply max_le_of_step hn
      intro x; rw [reverse_overlap]; exact stepOverlap_le _ _ _ _
  rcases le_total 0 (moment n A P) with hp | hp
  · exact hsym A B hd hu hA hB hp le_rfl
  · have hzero : (∫ t in (-1:ℝ)..1, P t) = 0 := by
      dsimp [P]
      rw [intervalIntegral.integral_comp_mul_left _ pi_ne_zero, integral_cos]
      simp
    have hneg := moment_union n hd P
    rw [hu,moment_full hn hP,hzero] at hneg
    refine hsym B A hd.symm (by simpa [Finset.union_comm] using hu) hB hA (by linarith) ?_
    apply max_le_of_step hn
    intro x
    rw [show x = -(-x) by ring,stepOverlap_swap]
    exact stepOverlap_le _ _ _ _

end Erdos36Lower
