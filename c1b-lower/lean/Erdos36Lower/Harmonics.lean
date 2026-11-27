import Erdos36Lower.Samples
import Erdos36Lower.Chord
import Erdos36Lower.Symmetry

/-! Fourier test functions and the two linear functionals appearing in the dual inequality. -/
namespace Erdos36Lower
open Real intervalIntegral MeasureTheory
noncomputable section

def unitR (z : ℤ) : ℝ := (z:ℝ)/100000000
def cs (m : ℕ) (t : ℝ) := cos ((π*m/2)*t)
def sn (m : ℕ) (t : ℝ) := sin ((π*m/2)*t)
def harm (m : ℕ) (c s : ℤ) (t : ℝ) := unitR c*cs m t + unitR s*sn m t
def waves (ms : List Mode) (c s : Mode → ℤ) (t : ℝ) :=
  (ms.map (fun m => harm m.freq (c m) (s m) t)).sum

@[fun_prop] theorem continuous_cs (m : ℕ) : Continuous (cs m) := by unfold cs; fun_prop
@[fun_prop] theorem continuous_sn (m : ℕ) : Continuous (sn m) := by unfold sn; fun_prop
@[fun_prop] theorem continuous_harm (m : ℕ) (c s : ℤ) : Continuous (harm m c s) := by unfold harm; fun_prop
@[fun_prop] theorem continuous_waves (ms : List Mode) (c s : Mode → ℤ) : Continuous (waves ms c s) := by
  induction ms with
  | nil => exact (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))
  | cons m ms ih => exact (continuous_harm _ _ _).add ih

def curvW (ms : List Mode) (c s : Mode → ℤ) : ℤ :=
  (ms.map (fun m => 2*(m.freq:ℤ)^2*(|c m|+|s m|))).sum

theorem chord_waves (ms : List Mode) (c s : Mode → ℤ) :
    ChordBound (waves ms c s) (unitR (curvW ms c s)) := by
  induction ms with
  | nil =>
    intro l u a b ha hb hab
    simp [waves,curvW,unitR]
  | cons m ms ih =>
    have h := chord_add (chord_mode m.freq (unitR (c m)) (unitR (s m))) ih
    change ChordBound (fun t => harm m.freq (c m) (s m) t + waves ms c s t) _
    convert h using 1
    · rfl
    · simp [curvW,unitR,abs_div]; ring

theorem moment_waves (n : ℕ) (A : Finset ℤ) (ms : List Mode) (c s : Mode → ℤ) :
    moment n A (waves ms c s) =
    (ms.map (fun m => unitR (c m)*moment n A (cs m.freq) + unitR (s m)*moment n A (sn m.freq))).sum := by
  induction ms with
  | nil => simp [waves,moment,cell]
  | cons m ms ih =>
    change moment n A (fun t => harm m.freq _ _ t + waves ms c s t) = _ + _
    rw [moment_add _ _ (continuous_harm _ _ _) (continuous_waves _ _ _), ih]
    unfold harm
    simp_rw [mul_comm (unitR (c m)) _,mul_comm (unitR (s m)) _]
    rw [moment_add _ _ (f := fun t => cs m.freq t * _) (g := fun t => sn m.freq t * _)
      (by fun_prop) (by fun_prop),moment_mul_const,moment_mul_const]
    rfl

theorem autocorr_waves {n : ℕ} (hn : 0 < n) {A : Finset ℤ} (ha : A ⊆ Finset.Icc (1:ℤ) (2*n))
    (ms : List Mode) :
    (∫ t in (-2:ℝ)..2, stepOverlap n A A t * waves ms Mode.k (fun _ => 0) t) =
    (ms.map (fun m => unitR m.k * ((moment n A (cs m.freq))^2+(moment n A (sn m.freq))^2))).sum := by
  induction ms with
  | nil => simp [waves]
  | cons m ms ih =>
    change (∫ t in (-2:ℝ)..2, stepOverlap n A A t * (harm m.freq m.k 0 t + waves ms _ _ t)) = _ + _
    conv_lhs => simp only [mul_add]
    rw [intervalIntegral.integral_add (f := fun t => stepOverlap n A A t * harm _ _ _ t)
      (g := fun t => stepOverlap n A A t * waves ms _ _ t)
      (((continuous_stepOverlap _ _ _).mul (continuous_harm _ _ _)).intervalIntegrable _ _)
      (((continuous_stepOverlap _ _ _).mul (continuous_waves _ _ _)).intervalIntegrable _ _), ih]
    congr 1
    simp only [harm,show unitR 0=0 by norm_num [unitR],zero_mul,add_zero]
    simp_rw [show ∀ t, stepOverlap n A A t*(unitR m.k*cs m.freq t) =
      unitR m.k*(stepOverlap n A A t*cs m.freq t) by intro; ring]
    rw [intervalIntegral.integral_const_mul]
    unfold cs sn
    rw [cosine_moment hn ha]

end
end Erdos36Lower
