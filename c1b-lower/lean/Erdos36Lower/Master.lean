import Erdos36Lower.Forms

/-! The ordinary-row certificate inequality for the original finite partitions. -/
namespace Erdos36Lower
open Real MeasureTheory intervalIntegral
noncomputable section

private def rho (n : ℕ) (A : Finset ℤ) (H : ℝ → ℝ) :=
  ∫ t in (-2:ℝ)..2, stepOverlap n A A t*H t

private theorem rho_add (n : ℕ) (A : Finset ℤ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    rho n A (fun t => f t+g t) = rho n A f+rho n A g := by
  unfold rho
  simp only [mul_add]
  exact intervalIntegral.integral_add (((continuous_stepOverlap _ _ _).mul hf).intervalIntegrable _ _)
    (((continuous_stepOverlap _ _ _).mul hg).intervalIntegrable _ _)

private theorem rho_scale (n : ℕ) (A : Finset ℤ) (f : ℝ → ℝ) (c : ℝ) :
    rho n A (fun t => f t*c) = rho n A f * c := by
  unfold rho; simp only [← mul_assoc, intervalIntegral.integral_mul_const]

private theorem kap_integral {n : ℕ} (hn : 0<n) {A : Finset ℤ} (ha : A ⊆ Finset.Icc (1:ℤ) (2*n))
    (hA : A.card=n) (r : Row) :
    rho n A (kapFun r) = unitR r.k₀+(2*moment n A (fun t => t^2)-2*(moment n A id)^2)*unitR r.beta
      + (r.modes.map (fun m => unitR m.k*((moment n A (cs m.freq))^2+(moment n A (sn m.freq))^2))).sum := by
  unfold kapFun
  rw [rho_add _ _ (f := fun t => unitR r.k₀+t^2*unitR r.beta) (by fun_prop) (continuous_waves _ _ _),
    rho_add _ _ (f := fun _ => unitR r.k₀) continuous_const (by fun_prop),rho_scale]
  unfold rho
  rw [intervalIntegral.integral_mul_const,integral_stepOverlap hn ha ha hA hA,one_mul,
    quadratic_moment hn ha hA, autocorr_waves hn ha]

private theorem phi_moment (n : ℕ) (A : Finset ℤ) (r : Row) :
    moment n A (phiFun r) = moment n A (window (psiFun r)) +
      moment n A (fun t => t^2)*(-2*unitR r.beta) + moment n A id*unitR r.slope +
      (r.modes.map (fun m => unitR m.c*moment n A (cs m.freq)+unitR m.s*moment n A (sn m.freq))).sum := by
  unfold phiFun
  rw [moment_add _ _ (f := fun t => window (psiFun r) t+t^2*(-2*unitR r.beta)+t*unitR r.slope)
    (by fun_prop) (continuous_waves _ _ _),
    moment_add _ _ (f := fun t => window (psiFun r) t+t^2*(-2*unitR r.beta)) (by fun_prop) (by fun_prop),
    moment_add _ _ (f := window (psiFun r)) (by fun_prop) (by fun_prop),
    moment_mul_const,moment_mul_const,moment_waves]
  rfl

theorem master_inequality {n : ℕ} (hn : 0<n) {A B : Finset ℤ} (hd : Disjoint A B)
    (hu : A ∪ B = Finset.Icc (1:ℤ) (2*n)) (hA : A.card=n) (r : Row)
    (hb : (BoxOf r.box).Contains (moment n A id) (moment n A (cs 2)) (moment n A (sn 2)))
    (hc : constantOK r = true) (δ I : ℝ)
    (hk : ∀ x ∈ Set.Icc (-2:ℝ) 2, (psiFun r x + psiFun r (-x))/2 ≤ kapFun r x + δ)
    (hi : (∫ t in (-1:ℝ)..1, max 0 (unitR r.lam-phiFun r t)) ≤ I) :
    unitR r.floorC + unitR r.lam - I - δ ≤
    ((Erdos36.MaxOverlap A B:ℝ)/n) * ∫ x in (-2:ℝ)..2, posFun r x := by
  have ha : A ⊆ Finset.Icc (1:ℤ) (2*n) := hu ▸ Finset.subset_union_left
  have h := dual_inequality hn hd hu hA (u := posFun r) (v := negFun r)
    (continuous_spline _) (continuous_spline _) (continuous_kap r)
    (spline_nonneg fun _ => le_max_left _ _) (spline_nonneg fun _ => le_max_left _ _) δ
    (by simpa only [psi_eq] using hk)
  simp_rw [psi_eq] at h
  change moment n A (window (psiFun r)) - rho n A (kapFun r) - δ ≤ _ at h
  rw [kap_integral hn ha hA] at h
  have hφ := moment_bathtub hn ha hA (continuous_phi r) (unitR r.lam)
  rw [phi_moment] at hφ
  linarith [scalar_budget hn hA r hb hc]

end
end Erdos36Lower
