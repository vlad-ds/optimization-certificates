import Erdos36Lower.Local

/-! Chord lower bounds and positive-part integral bounds for the six-subcell grid. -/
namespace Erdos36Lower
open Real Set intervalIntegral MeasureTheory
noncomputable section

def CellLower (f : ℝ → ℝ) (l a b ε : ℝ) :=
  ∀ θ ∈ Icc (0:ℝ) 1, (1-θ)*a+θ*b-ε ≤ f (l+θ/288)

private theorem cell_chord {f g : ℝ → ℝ} {l a b C ε : ℝ}
    (hg : ∀ x ∈ Icc l (l+1/288), f x=g x) (hc : ChordBound g C) (hC : 0≤C)
    (he : C/576^2 ≤ ε) (ha : a ≤ f l) (hb : b ≤ f (l+1/288)) : CellLower f l a b ε := by
  intro θ hθ
  obtain ⟨h₀,h₁⟩ := hθ
  have ht : l+θ/288 ∈ Icc l (l+1/288) := ⟨by linarith,by linarith⟩
  have h := hc l (l+1/288) (1-θ) θ (by linarith) h₀ (by ring)
  rw [show (1-θ)*l+θ*(l+1/288) = l+θ/288 by ring, ← hg _ ht,
    ← hg _ ⟨le_rfl,by linarith⟩,← hg _ ⟨by linarith,le_rfl⟩] at h
  have he': C*(1-θ)*θ*((l+1/288)-l)^2 ≤ C/576^2 := by
    rw [show (l+1/288)-l=(1:ℝ)/288 by ring]
    nlinarith [mul_nonneg hC (sq_nonneg (θ-1/2))]
  linarith [mul_le_mul_of_nonneg_left ha (by linarith : 0≤1-θ),
    mul_le_mul_of_nonneg_left hb h₀]

private theorem x_succ (i : ℕ) : xNode (i+1)= xNode i+1/288 := by simp [xNode,add_div]
private theorem t_succ (i : ℕ) : tNode (i+1)= tNode i+1/288 := by simp [tNode,add_div]; ring

private theorem curv_nonneg (ms : List Mode) (c s : Mode → ℤ) : 0 ≤ unitR (curvW ms c s) := by
  unfold unitR
  apply div_nonneg _ (by norm_num)
  have h : 0 ≤ curvW ms c s := by
    induction ms with
    | nil => simp [curvW]
    | cons m ms ih =>
      change 0 ≤ 2*(m.freq:ℤ)^2*(|c m|+|s m|) + curvW ms c s
      exact add_nonneg (by positivity) ih
  exact_mod_cast h

theorem k_cell (r : Row) {i : ℕ} (hi : i<576) :
    CellLower (kFun r) (xNode i) ((kNode r i:ℝ)/denom) ((kNode r (i+1):ℝ)/denom)
      ((curvatureK r:ℝ)/denom) := by
  obtain ⟨z,y,h⟩ := kFun_poly r hi
  rw [x_succ] at h
  apply cell_chord h (chord_add (chord_poly z y (unitR r.beta))
    (chord_waves r.modes Mode.k (fun _ => 0)))
  · apply add_nonneg (abs_nonneg _)
    exact curv_nonneg _ _ _
  · simp [curvatureK,curvW,unitR,denom,scale,abs_div]; ring_nf; norm_num
  · exact kNode_lower r hi.le
  · rw [← x_succ]; exact kNode_lower r (by omega)

theorem f_cell (r : Row) (hpre : prefixOK r=true) {i : ℕ} (hi : i<576) :
    CellLower (phiFun r) (tNode i) ((fNode r i:ℝ)/denom) ((fNode r (i+1):ℝ)/denom)
      ((curvatureF r i:ℝ)/denom) := by
  obtain ⟨z,y,h⟩ := phiFun_poly r hpre hi
  rw [t_succ] at h
  apply cell_chord h (chord_add (chord_poly z y (unitR (qCoef r i)))
    (chord_waves r.modes Mode.c Mode.s))
  · apply add_nonneg (abs_nonneg _)
    exact curv_nonneg _ _ _
  · change _ ≤ ((2*scale*(|qCoef r i|+curvW r.modes Mode.c Mode.s):ℤ):ℝ)/denom
    simp [unitR,denom,scale,abs_div]; ring_nf; norm_num
  · exact fNode_lower r hpre hi.le
  · rw [← t_succ]; exact fNode_lower r hpre (by omega)

private theorem integral_linear (l a b : ℝ) :
    (∫ x in l..l+1/288, a+(x-l)*(288*(b-a))) = (a+b)/576 := by
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (g := fun x => (x-l)*(288*(b-a))) ((by fun_prop : Continuous (fun x : ℝ => (x-l)*(288*(b-a)))).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_sub (f := fun x : ℝ => x)
      (g := fun _ => l) (continuous_id.intervalIntegrable _ _) intervalIntegrable_const,
    integral_id,intervalIntegral.integral_const,intervalIntegral.integral_const]
  simp only [smul_eq_mul]; ring

theorem integral_gap {f : ℝ → ℝ} (hf : Continuous f) {l a b ε : ℝ}
    (h : CellLower f l a b ε) (level : ℝ) :
    (∫ x in l..l+1/288, max 0 (level-f x)) ≤
      (max 0 (level-a+ε)+max 0 (level-b+ε))/576 := by
  let A := max 0 (level-a+ε)
  let B := max 0 (level-b+ε)
  rw [← integral_linear l A B]
  apply intervalIntegral.integral_mono_on (by linarith)
    ((continuous_const.max (continuous_const.sub hf)).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun x : ℝ => A+(x-l)*(288*(B-A)))).intervalIntegrable _ _)
  intro x hx
  let θ := 288*(x-l)
  have h₀ : 0 ≤ θ := by dsimp [θ]; linarith [hx.1]
  have h₁ : 0 ≤ 1-θ := by dsimp [θ]; linarith [hx.2]
  have ht := h θ ⟨h₀,by linarith⟩
  rw [show l+θ/288=x by dsimp [θ]; ring] at ht
  rw [show A+(x-l)*(288*(B-A)) = (1-θ)*A+θ*B by dsimp [θ]; ring]
  apply max_le (add_nonneg (mul_nonneg h₁ (le_max_left _ _)) (mul_nonneg h₀ (le_max_left _ _)))
  change level-f x ≤ (1-θ)*A+θ*B
  have hA : level-a+ε ≤ A := le_max_right _ _
  have hB : level-b+ε ≤ B := le_max_right _ _
  linarith [mul_le_mul_of_nonneg_left hA h₁,mul_le_mul_of_nonneg_left hB h₀]

end
end Erdos36Lower
