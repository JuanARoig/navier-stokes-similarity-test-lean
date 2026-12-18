import HeldPoint

/-! Projection of the actual upstream defect on a smooth solenoidal test.
All integrals are over real time and space. The HH pairing automatically
periodizes the compactly supported test. -/
noncomputable section
open Breakdown Breakdown.Cert MeasureTheory
open Breakdown.Cert.Internal.HeldWeakEquation Breakdown.Cert.Internal.ExtendedHeldWeakEquation
namespace IndependentAudit.Correction

variable {k : ℕ} {d : ExtendedCertificateData k} {q : Fin k → ℝ}
    {φ : ℝ → Space → Space}

def raw (P : ℝ) (W φ : ℝ → Space → Space) : ℝ :=
  ∫ z, barPart P W φ z

def response (d : ExtendedCertificateData k) (q : Fin k → ℝ) (φ : ℝ → Space → Space) : ℝ :=
  inner ℝ (actuatorH d.toCertificateData (d.multiplier q)) (testInHH φ)

theorem hessian_fixed (hd : IsExtendedCertificate d) (hq : q ∈ d.params)
    (ht : IsSpaceTimeTestField φ) :
    (∫ z, secondDerivPair φ (d.profileSecondDeriv q) z) =
    -(∫ z, gradPair (d.profile q) φ z) :=
  by linarith only [(ssp_zero hd hq ht).2]

theorem pressure_zero (hd : IsExtendedCertificate d) (hq : q ∈ d.params)
    (ht : IsSpaceTimeTestField φ) :
    (∫ z : ℝ × Space, inner ℝ (d.pressureGrad q z.1 z.2) (φ z.1 z.2)) = 0 :=
  hd.pressureGrad_orthogonal q hq φ ht

set_option maxHeartbeats 1200000 in
theorem projection_formula (hd : IsExtendedCertificate d) (hq : q ∈ d.params)
    (ht : IsSpaceTimeTestField φ) :
    inner ℝ (d.defectH q) (testInHH φ) =
      raw (d.period q) (d.profile q) φ + response d q φ := by
  let A := fun z : ℝ × Space => inner ℝ
    (∑ i, d.multiplier q i • d.actuator i z.1 z.2) (φ z.1 z.2)
  let D := fun z : ℝ × Space => inner ℝ (d.defect q z.1 z.2) (φ z.1 z.2)
  let S := fun z : ℝ × Space => inner ℝ
    (restSmooth (d.period q) (d.profile q) z) (φ z.1 z.2)
  let H := secondDerivPair φ (d.profileSecondDeriv q)
  have data := projected_data d hd q hq
  have iD : Integrable D := pairing_integrable data.1 ht.1.continuous ht.2.1
  have iA : Integrable A := actuator_pair_integrable hd _ ht
  obtain ⟨iS,_,hs⟩ := bar_rest_identity (d.period q) (profile_joint hd q)
    (hd.profile_divergence q hq) ht
  have iH : Integrable H := (ssp_zero hd hq ht).1
  have hp : (∫ z, (D - A - S + H) z) = 0 := by
    rw [← pressure_zero hd hq ht]
    apply integral_congr_ae
    filter_upwards with z
    simp only [Pi.add_apply, Pi.sub_apply, D, A, S, H, defect_parts, inner_add_left,
      inner_sub_left, secondDerivPair]
    ring
  have iS' : Integrable S := iS
  rw [integral_add' ((iD.sub iA).sub iS') iH, integral_sub' (iD.sub iA) iS',
    integral_sub' iD iA] at hp
  unfold response raw
  rw [data.2.1 φ ht, data.2.2.2.1 _ φ ht, hs]
  change (∫ z, D z) = (∫ z, S z) + (∫ z, gradPair (d.profile q) φ z) + ∫ z, A z
  have hh : (∫ z, H z) = _ := hessian_fixed hd hq ht
  linarith only [hh,hp]

theorem response_bound (hd : IsExtendedCertificate d) (hq : q ∈ d.params) (φ : ℝ → Space → Space) :
    |response d q φ| ≤ d.actuatorBound * vecNorm (d.multiplier q) * ‖testInHH φ‖ :=
  (abs_real_inner_le_norm _ (testInHH φ)).trans (mul_le_mul_of_nonneg_right
    ((projected_data d hd q hq).2.2.2.2.1 (d.multiplier q)) (norm_nonneg (testInHH φ)))

theorem cancellation_required (hd : IsExtendedCertificate d) (hq : q ∈ d.params)
    (ht : IsSpaceTimeTestField φ) :
    |raw (d.period q) (d.profile q) φ + response d q φ| ≤ d.defectBound q * ‖testInHH φ‖ := by
  rw [← projection_formula hd hq ht]
  exact (abs_real_inner_le_norm _ (testInHH φ)).trans (mul_le_mul_of_nonneg_right
    (projected_data d hd q hq).2.2.1 (norm_nonneg (testInHH φ)))

theorem actuator_off_test (hd : IsExtendedCertificate d) (hq : q ∈ d.params)
    (ht : IsSpaceTimeTestField φ)
    (hoff : ∀ σ y, φ σ y ≠ 0 → ∀ i, d.actuator i σ y = 0) : response d q φ = 0 := by
  unfold response
  rw [(projected_data d hd q hq).2.2.2.1 _ φ ht]
  apply integral_eq_zero_of_ae
  filter_upwards with z
  by_cases h : φ z.1 z.2 = 0
  · simp [h]
  · simp [hoff _ _ h]

end IndependentAudit.Correction
namespace IndependentAudit
#print axioms Correction.hessian_fixed
#print axioms Correction.pressure_zero
#print axioms Correction.projection_formula
#print axioms Correction.response_bound
#print axioms Correction.cancellation_required
#print axioms Correction.actuator_off_test
end IndependentAudit
