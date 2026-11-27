import Erdos36Lower.Harmonics
import Erdos36Lower.Spline
import Erdos36Lower.Coverage

/-! Component functions for an ordinary leaf, with its exact scalar moment bound. -/
namespace Erdos36Lower
open Real intervalIntegral MeasureTheory
noncomputable section

def pval (r : Row) (j : ℕ) := unitR (node r.psi j)
def psiFun (r : Row) := spline (pval r)
def posFun (r : Row) := spline (fun j => max 0 (pval r j))
def negFun (r : Row) := spline (fun j => max 0 (-pval r j))
def kapFun (r : Row) (t : ℝ) :=
  unitR r.k₀ + t^2*unitR r.beta + waves r.modes Mode.k (fun _ => 0) t
def phiFun (r : Row) (t : ℝ) :=
  window (psiFun r) t + t^2*(-2*unitR r.beta) + t*unitR r.slope + waves r.modes Mode.c Mode.s t
def BoxOf (b : Bounds) : Box := ⟨b.elo,b.ehi,b.plo,b.phi,b.qlo,b.qhi⟩

lemma psi_eq (r : Row) (x : ℝ) : posFun r x - negFun r x = psiFun r x := by
  unfold posFun negFun psiFun
  rw [spline_sub]
  congr 1
  funext j; rcases le_total 0 (pval r j) with h | h <;> simp [*]

@[fun_prop] theorem continuous_window {f : ℝ → ℝ} (hf : Continuous f) : Continuous (window f) := by
  let G (x : ℝ) := ∫ y in (0 : ℝ)..x, f y
  have hg (x : ℝ) : HasDerivAt G (f x) x :=
    integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hG : Continuous G := continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
  have h : window f = fun t => G (1-t)-G (-1-t) := by
    funext t
    exact integral_eq_sub_of_hasDerivAt (fun x _ => hg x) (hf.intervalIntegrable _ _)
  rw [h]; fun_prop

@[fun_prop] theorem continuous_psi (r : Row) : Continuous (psiFun r) := continuous_spline _
@[fun_prop] theorem continuous_kap (r : Row) : Continuous (kapFun r) := by unfold kapFun; fun_prop
@[fun_prop] theorem continuous_phi (r : Row) : Continuous (phiFun r) := by unfold phiFun; fun_prop

lemma unitR_cast (z : ℤ) : ((realUnit z : ℚ):ℝ) = unitR z := by simp [realUnit,unitR]

lemma bestQuad_le (a b l u : ℚ) {x : ℝ} (hl : (l:ℝ) ≤ x) (hu : x ≤ u) :
    ((bestQuad a b l u : ℚ) : ℝ) ≤ a*x^2-b*x := quadFloor_le _ _ _ _ _ hl hu

lemma modeFloor_le {n : ℕ} (hn : 0<n) {A : Finset ℤ} (hA : A.card=n) {b : Bounds}
    (hb : (BoxOf b).Contains (moment n A id) (moment n A (cs 2)) (moment n A (sn 2)))
    (m : Mode) :
    ((modeFloor b m : ℚ):ℝ) ≤ -unitR m.k *((moment n A (cs m.freq))^2+(moment n A (sn m.freq))^2)
    - (unitR m.c * moment n A (cs m.freq) + unitR m.s * moment n A (sn m.freq)) := by
  obtain ⟨_,_,hp₀,hp₁,hq₀,hq₁⟩ := hb
  have hc := abs_le.mp (moment_abs_le_one hn hA (continuous_cs m.freq) (fun _ => abs_cos_le_one _))
  have hs := abs_le.mp (moment_abs_le_one hn hA (continuous_sn m.freq) (fun _ => abs_sin_le_one _))
  unfold modeFloor
  by_cases he : m.freq=2
  · simp only [he,if_true,Rat.cast_add]
    have p := bestQuad_le (-realUnit m.k) (realUnit m.c) b.plo b.phi hp₀ hp₁
    have q := bestQuad_le (-realUnit m.k) (realUnit m.s) b.qlo b.qhi hq₀ hq₁
    simp only [Rat.cast_neg,unitR_cast] at p q
    linarith
  · simp only [he,if_false,Rat.cast_add]
    have p := bestQuad_le (-realUnit m.k) (realUnit m.c) (-1) 1
      (by simpa using hc.1) (by simpa using hc.2)
    have q := bestQuad_le (-realUnit m.k) (realUnit m.s) (-1) 1
      (by simpa using hs.1) (by simpa using hs.2)
    simp only [Rat.cast_neg,unitR_cast] at p q
    linarith

theorem scalar_budget {n : ℕ} (hn : 0<n) {A : Finset ℤ} (hA : A.card=n) (r : Row)
    (hb : (BoxOf r.box).Contains (moment n A id) (moment n A (cs 2)) (moment n A (sn 2)))
    (hc : constantOK r = true) :
    unitR r.floorC ≤ -unitR r.k₀ + 2*unitR r.beta*(moment n A id)^2 - unitR r.slope*moment n A id
    - (r.modes.map (fun m => unitR m.k*((moment n A (cs m.freq))^2+(moment n A (sn m.freq))^2))).sum
    - (r.modes.map (fun m => unitR m.c*moment n A (cs m.freq)+unitR m.s*moment n A (sn m.freq))).sum := by
  have he := bestQuad_le (2*realUnit r.beta) (realUnit r.slope) r.box.elo r.box.ehi hb.1 hb.2.1
  have hm (ms : List Mode) : (((ms.map (modeFloor r.box)).sum:ℚ):ℝ) ≤
      - (ms.map (fun m => unitR m.k*((moment n A (cs m.freq))^2+(moment n A (sn m.freq))^2))).sum
      - (ms.map (fun m => unitR m.c*moment n A (cs m.freq)+unitR m.s*moment n A (sn m.freq))).sum := by
    induction ms with
    | nil => simp
    | cons m ms ih =>
      simp only [List.map_cons,List.sum_cons,Rat.cast_add]
      linarith [modeFloor_le hn hA hb m]
  have h := of_decide_eq_true hc
  apply (Rat.cast_le (K := ℝ)).mpr at h
  simp only [Rat.cast_mul,Rat.cast_ofNat,unitR_cast] at he
  simp only [Rat.cast_add,Rat.cast_neg,unitR_cast] at h
  linarith [hm r.modes]

end
end Erdos36Lower
