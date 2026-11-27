import Mathlib

/-! Coordinatewise minimization of the quadratic terms in a certificate row. -/
namespace Erdos36Lower

def quadFloor (a b l u z : ℚ) : ℚ :=
  if 0 ≤ a then
    min ((2*a*z-b)*l) ((2*a*z-b)*u) - a*z^2
  else
    min ((a*(l+u)-b)*l) ((a*(l+u)-b)*u) - a*l*u

private theorem linearLower (s : ℝ) {l x u : ℝ} (hl : l ≤ x) (hu : x ≤ u) :
    min (s*l) (s*u) ≤ s*x := by
  rcases le_total 0 s with hs | hs
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hl hs)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hu hs)

theorem quadFloor_le (a b l u z : ℚ) {x : ℝ} (hl : (l : ℝ) ≤ x) (hu : x ≤ u) :
    (quadFloor a b l u z : ℝ) ≤ a*x^2-b*x := by
  unfold quadFloor
  split_ifs with ha
  · push_cast
    have ha' : 0 ≤ (a : ℝ) := by exact_mod_cast ha
    have h := linearLower (2*(a:ℝ)*z-b) hl hu
    nlinarith [mul_nonneg ha' (sq_nonneg (x-(z:ℝ)))]
  · push_cast
    have ha' : (a : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge ha)
    have h := linearLower ((a:ℝ)*(l+u)-b) hl hu
    nlinarith [mul_nonpos_of_nonpos_of_nonneg ha' (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu))]

end Erdos36Lower
