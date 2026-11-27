import Erdos36Lower.Grid

/-! Lower evaluations of the Fourier forms and the two test functions at the quadrature nodes. -/
namespace Erdos36Lower
open Real
noncomputable section

private theorem coord_lower (c v : ℤ) {x : ℝ} (h : |x-(v:ℝ)/100000000| ≤ 2/100000000) :
    (c:ℝ)*v-2*|(c:ℝ)| ≤ (c:ℝ)*x*100000000 := by
  have h' := mul_le_mul_of_nonneg_left h (abs_nonneg (c:ℝ))
  rw [← abs_mul] at h'
  have hneg := (abs_le.mp h').1
  linarith

lemma trigTerm_lower (k c s : ℤ) :
    (trigTerm k c s:ℝ)/(100000000:ℝ)^2 ≤
    unitR c*cos (π*((k:ℝ)/576))+unitR s*sin (π*((k:ℝ)/576)) := by
  have h := samples_enclose k
  have h₁ := coord_lower c _ h.1
  have h₂ := coord_lower s _ h.2
  unfold trigTerm unitR
  push_cast
  linarith

lemma waves_node (z : ℤ) (ms : List Mode) (c s : Mode → ℤ) :
    (((ms.map (fun m => trigTerm (m.freq*z) (c m) (s m))).sum : ℤ):ℝ)/100000000^2 ≤
    waves ms c s ((z:ℝ)/288) := by
  induction ms with
  | nil => simp [waves]
  | cons m ms ih =>
    have h := trigTerm_lower (m.freq*z) (c m) (s m)
    have he : π*((↑((m.freq:ℤ)*z):ℝ)/576) = π*m.freq/2*((z:ℝ)/288) := by push_cast; ring
    rw [he] at h
    change _ ≤ harm m.freq _ _ _ + waves ms c s _
    simp only [List.map_cons,List.sum_cons,Int.cast_add,add_div]
    exact add_le_add h ih

theorem kNode_lower (r : Row) {i : ℕ} (hi : i ≤ 576) :
    (kNode r i:ℝ)/denom ≤ kapFun r (xNode i) - (psiFun r (xNode i)+psiFun r (-xNode i))/2 := by
  have h := waves_node (i:ℤ) r.modes Mode.k (fun _ => 0)
  have hp : xNode i = yNode (576+i) := by simp [xNode,yNode]; ring
  have hm : -xNode i = yNode (576-i) := by simp [xNode,yNode,Nat.cast_sub hi]; ring
  rw [show psiFun r (xNode i) = (interp r.psi (576+i):ℝ)/(6*100000000) by
    rw [hp,psi_at r (by omega)], hm,psi_at r (by omega)]
  unfold kNode kapFun unitR xNode denom scale
  push_cast at h ⊢
  linarith

theorem fNode_lower (r : Row) (hpre : prefixOK r=true) {i : ℕ} (hi : i ≤ 576) :
    (fNode r i:ℝ)/denom ≤ phiFun r (tNode i) := by
  have h := waves_node ((i:ℤ)-288) r.modes Mode.c Mode.s
  have he : ((↑((i:ℤ)-288):ℝ)/288) = tNode i := by unfold tNode; push_cast; ring
  rw [he] at h
  unfold phiFun
  rw [window_at r hpre hi]
  unfold fNode unitR tNode denom scale at *
  push_cast at h ⊢
  linarith

end
end Erdos36Lower
