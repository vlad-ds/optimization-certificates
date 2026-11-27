import Erdos36Lower.CellBounds
import Erdos36Lower.Master

/-! Soundness of the integer checker for every ordinary leaf. -/
namespace Erdos36Lower
open Real Set intervalIntegral MeasureTheory
noncomputable section

private lemma denom_pos : (0:ℝ) < denom := by norm_num [denom,scale]

private theorem grid_covers {x : ℝ} (hx : x ∈ Icc (0:ℝ) 2) :
    ∃ i : ℕ, i<576 ∧ ∃ θ ∈ Icc (0:ℝ) 1, x = xNode i+θ/288 := by
  rcases lt_or_eq_of_le hx.2 with h | rfl
  · let i := ⌊288*x⌋₊
    have hh : 0 ≤ 288*x := mul_nonneg (by norm_num) hx.1
    have hi : i<576 := (Nat.floor_lt hh).mpr (by push_cast; linarith)
    have hl := Nat.floor_le hh
    have hu := Nat.lt_floor_add_one (288*x)
    refine ⟨i,hi,288*x-i, ⟨by dsimp [i]; linarith,by dsimp [i]; linarith⟩,?_⟩
    unfold xNode; ring
  · exact ⟨575,by decide,1, ⟨by norm_num,le_rfl⟩,by norm_num [xNode]⟩

private theorem k_node_pass {r : Row} (hr : rowOK r) {i : ℕ} (hi : i ≤ 576) :
    curvatureK r - kNode r i ≤ r.δ := by
  rcases lt_or_eq_of_le hi with h | rfl
  · have hb := hr.2 ⟨i/24,by omega⟩
    simp only [cellsOK,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hb
    have h' := hb.1 (i%24) (by omega)
    simpa only [Fin.val_mk,show 24*(i/24)+i%24=i by omega] using h'
  · have h := hr.1
    simp only [dataOK,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1.1.2

private theorem k_pos_half {r : Row} (hr : rowOK r) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 2) :
    -(r.δ:ℝ)/denom ≤ kFun r x := by
  obtain ⟨i,hi,θ,hθ,rfl⟩ := grid_covers hx
  have h := k_cell r hi θ hθ
  have hnode (j : ℕ) (hj : j ≤ 576) :
      ((curvatureK r:ℝ)-(r.δ:ℝ))/denom ≤ (kNode r j:ℝ)/denom := by
    apply div_le_div_of_nonneg_right _ denom_pos.le
    have t : (curvatureK r:ℝ)-(kNode r j:ℝ) ≤ r.δ := by exact_mod_cast k_node_pass hr hj
    linarith
  have h₀ := mul_le_mul_of_nonneg_left (hnode i hi.le) (sub_nonneg.mpr hθ.2)
  have h₁ := mul_le_mul_of_nonneg_left (hnode (i+1) hi) hθ.1
  norm_num [denom,scale] at h h₀ h₁ ⊢
  linarith

private theorem waves_even (ms : List Mode) (x : ℝ) :
    waves ms Mode.k (fun _ => 0) (-x) = waves ms Mode.k (fun _ => 0) x := by
  simp [waves,harm,unitR,cs]
private theorem delta_pass {r : Row} (hr : rowOK r) :
    ∀ x ∈ Icc (-2:ℝ) 2, (psiFun r x+psiFun r (-x))/2 ≤ kapFun r x+(r.δ:ℝ)/denom := by
  intro x hx
  rcases le_total 0 x with hp | hm
  · have h := k_pos_half hr (x := x) ⟨hp,hx.2⟩; unfold kFun at h; rw [neg_div] at h; linarith
  · have h := k_pos_half hr (x := -x) ⟨by linarith,by linarith [hx.1]⟩
    unfold kFun kapFun at h
    rw [neg_neg, waves_even,neg_sq, neg_div] at h
    unfold kapFun; linarith

private theorem gap_step {r : Row} (hpre : prefixOK r=true) {i : ℕ} (hi : i<576) :
    (∫ t in tNode i..tNode (i+1), max 0 (unitR r.lam-phiFun r t)) ≤
    (defect r i : ℝ)/denom/576 := by
  have h := integral_gap (continuous_phi r) (f_cell r hpre hi) (unitR r.lam)
  rw [show tNode (i+1) = tNode i+1/288 by simp [tNode,add_div]; ring]
  apply h.trans_eq
  unfold defect
  push_cast
  rw [add_div]
  have he (v : ℤ) : unitR r.lam - (v:ℝ)/denom + (curvatureF r i:ℝ)/denom =
      ((2:ℝ)*scale*576^2*r.lam+curvatureF r i-v)/denom := by
    norm_num [unitR,denom,scale]; ring
  simp only [he]
  simp_rw [show ∀ u : ℝ, max 0 (u/denom) = max 0 u / denom from fun u => by
    rw [← max_div_div_right denom_pos.le,zero_div]]
  norm_num; ring

private theorem sum_chunks (f : ℕ → ℤ) (n : ℕ) :
    ∑ i ∈ Finset.range (24*n), f i = ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range 24, f (24*j+k) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,Finset.sum_range_add,Finset.sum_range_succ (n := n),ih]

private theorem defect_sum_pass {r : Row} (hr : rowOK r) :
    ∑ i ∈ Finset.range 576, defect r i ≤ r.totalI := by
  have ht := hr.1
  simp only [dataOK,Bool.and_eq_true,decide_eq_true_eq,list_range_sum] at ht
  refine le_trans ?_ ht.1.2
  rw [show 576=24*24 by decide,sum_chunks]
  refine Finset.sum_le_sum fun j hj => ?_
  have h := hr.2 ⟨j,Finset.mem_range.mp hj⟩
  simp only [cellsOK,Bool.and_eq_true,decide_eq_true_eq,list_range_sum] at h
  exact h.2

private theorem gap_pass {r : Row} (hr : rowOK r) (hpre : prefixOK r=true) :
    (∫ t in (-1:ℝ)..1, max 0 (unitR r.lam-phiFun r t)) ≤ (r.totalI:ℝ)/denom/576 := by
  have hsum := Finset.sum_le_sum (s := Finset.range 576) fun i hi => gap_step hpre (Finset.mem_range.mp hi)
  have hc : Continuous (fun t => max 0 (unitR r.lam-phiFun r t)) := by fun_prop
  rw [sum_integral_adjacent_intervals (fun i _ => hc.intervalIntegrable _ _),
    ← Finset.sum_div,← Finset.sum_div,← Int.cast_sum] at hsum
  rw [show tNode 0 = -1 by norm_num [tNode],show tNode 576 = 1 by norm_num [tNode]] at hsum
  apply hsum.trans
  gcongr
  · exact denom_pos.le
  · exact_mod_cast defect_sum_pass hr

theorem row_applies {n : ℕ} (hn : 0<n) {A B : Finset ℤ} (hd : Disjoint A B)
    (hu : A ∪ B = Finset.Icc (1:ℤ) (2*n)) (hA : A.card=n) (r : Row) (hr : rowOK r)
    (hb : (BoxOf r.box).Contains (moment n A id) (moment n A (cs 2)) (moment n A (sn 2))) :
    (0.3800 : ℝ) ≤ (Erdos36.MaxOverlap A B:ℝ)/n := by
  have h := hr.1
  simp only [dataOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hc,hpre⟩,_⟩,_⟩,hw,_,hcost⟩ := h
  have hM := master_inequality hn hd hu hA r hb hc _ _ (delta_pass hr) (gap_pass hr hpre)
  rw [weight_eq] at hM
  have hw' : (0:ℝ)<(weight r:ℝ)/(96*100000000) := by positivity
  apply (le_of_mul_le_mul_right _ hw')
  apply le_trans _ hM
  have hc' : (38:ℝ)*weight r*576*denom ≤
      100*96*(576*(2*(scale:ℝ)*576^2*(r.floorC+(r.lam:ℝ))-r.δ)-r.totalI)*scale := by
    exact_mod_cast hcost
  norm_num [denom,scale,unitR] at hc' ⊢
  linarith

end
end Erdos36Lower
