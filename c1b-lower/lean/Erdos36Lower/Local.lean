import Erdos36Lower.Nodes

/-! Polynomial descriptions on each fine cell, including the exact quadratic coefficient. -/
namespace Erdos36Lower
open Real Set
noncomputable section

def kFun (r : Row) (x : ℝ) := kapFun r x-(psiFun r x+psiFun r (-x))/2
def qCoef (r : Row) (i : ℕ) : ℤ :=
  let hi := 191-i/6
  let lo := 95-i/6
  24*(node r.psi (hi+1)-node r.psi hi-node r.psi (lo+1)+node r.psi lo)-2*r.beta

private theorem grid_div {i : ℕ} {y : ℝ} (hy : i/288 ≤ y) (hz : y ≤ ((i:ℝ)+1)/288) :
    0 ≤ 48*y-((i/6:ℕ):ℝ) ∧ 48*y-((i/6:ℕ):ℝ) ≤ 1 := by
  have h₁ : 6*((i/6:ℕ):ℝ) ≤ i := by exact_mod_cast (show 6*(i/6) ≤ i by omega)
  have h₂ : (i:ℝ)+1 ≤ 6*(((i/6:ℕ):ℝ)+1) := by exact_mod_cast (show i+1 ≤ 6*(i/6+1) by omega)
  constructor <;> linarith

theorem kFun_poly (r : Row) {i : ℕ} (hi : i<576) :
    ∃ z y : ℝ, ∀ x ∈ Icc (xNode i) (xNode (i+1)),
      kFun r x = z+y*x+unitR r.beta*x^2+waves r.modes Mode.k (fun _ => 0) x := by
  let j := i/6
  let a := 96+j
  let b := 95-j
  have hj : j < 96 := by dsimp [j]; omega
  let S (x:ℝ) := 48*x-(j:ℝ)
  let L (x:ℝ) := unitR r.k₀ - ((1-S x)*pval r a+S x*pval r (a+1)+
    (1-(1-S x))*pval r b+(1-S x)*pval r (b+1))/2
  refine ⟨L 0,L 1-L 0,?_⟩
  intro x hx
  have hs := grid_div (i := i) (y := x) hx.1 (by simpa [xNode] using hx.2)
  have ha : psiFun r x = (1-S x)*pval r a+S x*pval r (a+1) := by
    have h := spline_segment (pval r) (j := a) (by dsimp [a]; omega) hs.1 hs.2
    have ex : knot a+(48*x-(↑(i/6:ℕ):ℝ))/48 = x := by simp [knot,a,j]; ring
    rw [ex] at h; exact h
  have hb : psiFun r (-x) = (1-(1-S x))*pval r b+(1-S x)*pval r (b+1) := by
    have h := spline_segment (pval r) (j := b) (by dsimp [b]; omega)
      (t := 1-S x) (by change 0 ≤ 1-(48*x-↑(i/6:ℕ)); linarith [hs.2])
      (by change 1-(48*x-↑(i/6:ℕ)) ≤ 1; linarith [hs.1])
    have ex : knot b+(1-S x)/48 = -x := by
      simp [knot,b,S,Nat.cast_sub (show j≤95 by omega)]; ring
    rw [ex] at h; exact h
  unfold kFun kapFun
  rw [ha,hb]
  dsimp only [L,S]; ring

theorem phiFun_poly (r : Row) (hpre : prefixOK r=true) {i : ℕ} (hi : i<576) :
    ∃ z y : ℝ, ∀ x ∈ Icc (tNode i) (tNode (i+1)),
      phiFun r x = z+y*x+unitR (qCoef r i)*x^2+waves r.modes Mode.c Mode.s x := by
  let j := i/6
  let a := 191-j
  let b := 95-j
  have hj : j<96 := by dsimp [j]; omega
  let S (x:ℝ) := 1-(48*(x+1)-(j:ℝ))
  let L (x:ℝ) := localPrimitive r a (S x)-localPrimitive r b (S x) +
    x^2*(-2*unitR r.beta)+x*unitR r.slope
  refine ⟨L 0,L 1-L 0-unitR (qCoef r i),?_⟩
  intro x hx
  have hs := grid_div (i := i) (y := x+1) (by dsimp [tNode] at hx; linarith [hx.1])
    (by dsimp [tNode] at hx; push_cast at hx; linarith [hx.2])
  have hs₀ : 0 ≤ S x := by dsimp [S,j]; linarith [hs.2]
  have hs₁ : S x ≤ 1 := by dsimp [S,j]; linarith [hs.1]
  have ea : knot a+S x/48 = 1-x := by
    simp [knot,a,S,Nat.cast_sub (show j≤191 by omega)]; ring
  have eb : knot b+S x/48 = -1-x := by
    simp [knot,b,S,Nat.cast_sub (show j≤95 by omega)]; ring
  have ha := cum_segment r hpre (j := a) (by dsimp [a]; omega) hs₀ hs₁
  have hb := cum_segment r hpre (j := b) (by dsimp [b]; omega) hs₀ hs₁
  rw [ea] at ha
  rw [eb] at hb
  unfold phiFun
  rw [window_cum,ha,hb]
  change _ = L 0+(L 1-L 0-unitR (24*(node r.psi (a+1)-node r.psi a-node r.psi (b+1)+node r.psi b)-2*r.beta))*x+
    unitR (24*(node r.psi (a+1)-node r.psi a-node r.psi (b+1)+node r.psi b)-2*r.beta)*x^2+_
  dsimp only [L,localPrimitive,S,unitR]
  push_cast; ring

end
end Erdos36Lower
