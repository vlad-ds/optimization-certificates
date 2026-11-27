import Erdos36Lower.Ball

/-! Rational enclosures of both trigonometric coordinates at certificate grid points. -/
namespace Erdos36Lower
open Erdos36Lower.Ball Complex Real

def doubleAngle (b : CB) : ℕ → CB
  | 0 => b
  | k+1 => let c := doubleAngle b k; c.mulU c

private theorem doubleAngle_mem {b : CB} {t : ℝ}
    (hb : b.mem (Complex.exp ((t : ℂ)*I))) (k : ℕ) :
    (doubleAngle b k).mem (Complex.exp ((((2:ℝ)^k * t : ℝ) : ℂ)*I)) := by
  induction k with
  | zero => simpa [doubleAngle] using hb
  | succ k ih =>
    have h := CB.mem_mulU ih ih (le_of_eq (Complex.norm_exp_ofReal_mul_I _))
    rw [← Complex.exp_add] at h
    simp only [doubleAngle]
    convert h using 2
    push_cast
    ring

/-- Seven doublings allow angles throughout the grid for all fourteen frequencies. -/
def trigBall (p : ℤ) (q : ℕ) : CB := doubleAngle (piBall p (128*q) 20) 7

theorem trigBall_mem (p : ℤ) {q : ℕ} (hq : 0 < q) (hp : p.natAbs ≤ 32*q) :
    (trigBall p q).mem (Complex.exp (((π*((p:ℝ)/q) : ℝ) : ℂ)*I)) := by
  have h₁ : (piN * p).natAbs ≤ piD * (128*q) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    calc piN*p.natAbs ≤ piN*(32*q) := Nat.mul_le_mul_left _ hp
      _ ≤ piD*(128*q) := by unfold piN piD; omega
  have h := doubleAngle_mem (mem_piBall p (by omega : 0 < 128*q) h₁ (by decide : 0 < 20)) 7
  unfold trigBall
  convert h using 2
  push_cast
  norm_num
  ring

theorem trigBall_bounds (p : ℤ) {q : ℕ} (hq : 0 < q) (hp : p.natAbs ≤ 32*q) :
    let b := trigBall p q
    |Real.cos (π*(p/q)) - b.re/SC| ≤ b.r/SC ∧ |Real.sin (π*(p/q)) - b.im/SC| ≤ b.r/SC := by
  have h := trigBall_mem p hq hp
  have hr := (Complex.abs_re_le_norm _).trans h
  have hi := (Complex.abs_im_le_norm _).trans h
  simpa only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, CB.c] using And.intro hr hi

end Erdos36Lower
