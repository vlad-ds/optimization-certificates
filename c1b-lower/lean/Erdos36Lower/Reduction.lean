import FormalConjectures.ErdosProblems.«36»

/-! Transfer from a bound on all balanced partitions to the upstream minimum and liminf. -/
open Filter Erdos36

namespace Erdos36Lower

theorem minimum_attained (n : ℕ) :
    ∃ A B : Finset ℤ, Disjoint A B ∧ A ∪ B = Finset.Icc 1 (2 * (n : ℤ)) ∧
      A.card = n ∧ B.card = n ∧ MaxOverlap A B = M n := by
  have ex : Set.Nonempty {m | ∃ A B : Finset ℤ, Disjoint A B ∧
      A ∪ B = Finset.Icc 1 (2 * (n : ℤ)) ∧ A.card = B.card ∧ MaxOverlap A B = m} := by
    let A := Finset.Icc (1 : ℤ) n
    let S := Finset.Icc (1 : ℤ) (2*n)
    have hA : A ⊆ S := Finset.Icc_subset_Icc le_rfl (by omega)
    refine ⟨_, A, S \ A, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hA, ?_, rfl⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA]
    dsimp [S, A]
    simp only [Int.card_Icc]
    omega
  obtain ⟨A,B,hd,hu,hc,hm⟩ := Nat.sInf_mem ex
  have hs := Finset.card_union_of_disjoint hd
  rw [hu, Int.card_Icc] at hs
  refine ⟨A,B,hd,hu,by omega,by omega,hm.trans ?_⟩
  unfold M
  congr 1
  ext m
  constructor
  · rintro ⟨A,B,hd,hu,hc,h⟩
    exact ⟨A,B,hd,hu,hc,h⟩
  · rintro ⟨A,B,hd,hu,hc,h⟩
    exact ⟨A,B,hd,hu,hc,h⟩

theorem quotient_lower_of_partitions {c : ℝ}
    (H : ∀ (n : ℕ) (_ : 1 ≤ n) (A B : Finset ℤ), Disjoint A B →
      A ∪ B = Finset.Icc 1 (2 * (n : ℤ)) → A.card = n → B.card = n →
      c ≤ (MaxOverlap A B : ℝ) / n) (n : ℕ) (hn : 1 ≤ n) :
    c ≤ MinOverlapQuotient n := by
  obtain ⟨A,B,hd,hu,ha,hb,hm⟩ := minimum_attained n
  simpa [MinOverlapQuotient, hm] using H n hn A B hd hu ha hb

theorem quotient_le_one (n : ℕ) : MinOverlapQuotient n ≤ 1 := by
  obtain ⟨A,B,_,_,ha,_,hm⟩ := minimum_attained n
  have h : MaxOverlap A B ≤ A.card := by
    apply ciSup_le
    intro k
    refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p hp q hq h => ?_)
    · exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · obtain ⟨-,h₁⟩ := Finset.mem_filter.mp hp
      obtain ⟨-,h₂⟩ := Finset.mem_filter.mp hq
      exact Prod.ext h (by omega)
  rw [hm, ha] at h
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [MinOverlapQuotient]
  · exact (div_le_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast h)

theorem le_liminf_of_uniform {c : ℝ} (h : ∀ n : ℕ, 1 ≤ n → c ≤ MinOverlapQuotient n) :
    c ≤ atTop.liminf MinOverlapQuotient :=
  le_liminf_of_le (isCoboundedUnder_ge_of_le (x := 1) _ quotient_le_one) (eventually_atTop.2 ⟨1,h⟩)

end Erdos36Lower
