import Erdos36Lower.Forms

/-! Exact interpolation and primitive at all fine-grid nodes. -/
namespace Erdos36Lower
open intervalIntegral
noncomputable section

def yNode (i : ℕ) : ℝ := -2+(i:ℝ)/288
def xNode (i : ℕ) : ℝ := (i:ℝ)/288
def tNode (i : ℕ) : ℝ := -1+(i:ℝ)/288
def cumFun (r : Row) (y : ℝ) := ∫ x in (-2:ℝ)..y, psiFun r x
def localPrimitive (r : Row) (j : ℕ) (t : ℝ) :=
  ((node r.cumulative j:ℝ) + 2*t*node r.psi j+
    t^2*((node r.psi (j+1):ℝ)-node r.psi j))/(96*100000000)

lemma prefix_value (r : Row) (h : prefixOK r = true) {j : ℕ} (hj : j ≤ 192) :
    node r.cumulative j = ∑ i ∈ Finset.range j, (node r.psi i + node r.psi (i+1)) := by
  simp only [prefixOK,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at h
  induction j with
  | zero => simpa using h.1
  | succ j ih => rw [h.2 j (by omega), ih (by omega), Finset.sum_range_succ,add_assoc]

theorem cum_knot (r : Row) (h : prefixOK r = true) {j : ℕ} (hj : j ≤ 192) :
    cumFun r (knot j) = (node r.cumulative j:ℝ)/(96*100000000) := by
  rw [cumFun,psiFun,spline_integral_cells _ hj,prefix_value r h hj]
  simp only [pval,unitR,Int.cast_sum,Int.cast_add,← add_div,← Finset.sum_div]; ring

theorem cum_segment (r : Row) (h : prefixOK r = true) {j : ℕ} (hj : j<192)
    {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    cumFun r (knot j+t/48) = localPrimitive r j t := by
  have ih := cum_knot r h hj.le
  unfold cumFun at ih ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals ((continuous_psi r).intervalIntegrable (-2) (knot j))
    ((continuous_psi r).intervalIntegrable _ _), ih,psiFun,spline_integral_partial _ hj h₀ h₁]
  unfold localPrimitive pval unitR
  ring

private theorem yNode_eq (i : ℕ) :
    yNode i = knot (i/6) + ((i%6:ℕ):ℝ)/6/48 := by
  have h : (i:ℝ) = 6*((i/6:ℕ):ℝ)+((i%6:ℕ):ℝ) := by exact_mod_cast (show i=6*(i/6)+i%6 by omega)
  unfold yNode knot
  linarith

theorem cum_at (r : Row) (h : prefixOK r = true) {i : ℕ} (hi : i ≤ 1152) :
    cumFun r (yNode i) = (primitive r i:ℝ)/(96*36*100000000) := by
  rcases lt_or_eq_of_le hi with hi | rfl
  · rw [yNode_eq, cum_segment r h (by omega) (by positivity) (by
      have : (↑(i%6):ℝ) ≤ 6 := by exact_mod_cast (show i%6 ≤ 6 by omega)
      linarith)]
    unfold primitive localPrimitive
    push_cast
    rw [show ((i:ℤ)%6) = ((i%6:ℕ):ℤ) by omega,Int.cast_natCast]
    ring
  · rw [show yNode 1152 = knot 192 by norm_num [yNode,knot],cum_knot r h (by decide)]
    norm_num [primitive]; ring

theorem psi_at (r : Row) {i : ℕ} (hi : i ≤ 1152) :
    psiFun r (yNode i) = (interp r.psi i:ℝ)/(6*100000000) := by
  rcases lt_or_eq_of_le hi with hi | rfl
  · rw [yNode_eq,psiFun,spline_segment _ (by omega) (by positivity) (by
      have : (↑(i%6):ℝ) ≤ 6 := by exact_mod_cast (show i%6 ≤ 6 by omega)
      linarith)]
    unfold pval unitR interp
    push_cast
    rw [show ((i:ℤ)%6) = ((i%6:ℕ):ℤ) by omega,Int.cast_natCast]
    ring
  · rw [show yNode 1152 = knot 191+1/48 by norm_num [yNode,knot],psiFun,
      spline_segment _ (j := 191) (by decide) (t := 1) (by norm_num) (by norm_num)]
    norm_num [pval,unitR,interp]; ring

theorem window_cum (r : Row) (t : ℝ) :
    window (psiFun r) t = cumFun r (1-t) - cumFun r (-1-t) := by
  unfold window cumFun
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    ((continuous_psi r).intervalIntegrable (-2) (-1-t)) ((continuous_psi r).intervalIntegrable (-1-t) (1-t))
  linarith

theorem window_at (r : Row) (h : prefixOK r=true) {i : ℕ} (hi : i ≤ 576) :
    window (psiFun r) (tNode i) =
      ((primitive r (1152-i):ℝ)-primitive r (576-i))/(96*36*100000000) := by
  have h₁ : 1-tNode i = yNode (1152-i) := by
    unfold tNode yNode; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h₂ : -1-tNode i = yNode (576-i) := by
    unfold tNode yNode; rw [Nat.cast_sub hi]; push_cast; ring
  rw [window_cum,h₁,h₂,cum_at r h (by omega),cum_at r h (by omega)]; ring

lemma list_range_sum {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih, Finset.sum_range_succ]

theorem weight_eq (r : Row) : (∫ x in (-2:ℝ)..2, posFun r x) =
    (weight r:ℝ)/(96*100000000) := by
  have h := spline_integral_cells (fun j => max 0 (pval r j)) (j := 192) (by decide)
  rw [show knot 192 = 2 by norm_num [knot]] at h
  rw [posFun,h,weight,list_range_sum,Int.cast_sum]
  simp only [pval,unitR,Int.cast_add,Int.cast_max,Int.cast_zero]
  simp_rw [show ∀ x : ℝ, max 0 (x/100000000) = max 0 x/100000000 from fun x => by
    rw [← max_div_div_right (by norm_num : (0:ℝ) ≤ 100000000),zero_div]]
  simp only [← add_div,← Finset.sum_div]; ring

end
end Erdos36Lower
