import Breakdown.CellReduction.CellLayerBreakdownClosed
import WeakCorrection
import Bounds

/-! Use the actual cell inputs to recover the analytic certificate.
The theorem dependencies are the ones in CellLayerBreakdownClosed. -/
noncomputable section
open Breakdown Breakdown.Cert Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellLayerSystem Breakdown.CellReduction.Instantiation
open Breakdown.CertReduction Breakdown.AdjointDefect
namespace IndependentAudit.Correction

variable {k : ℕ} {C : Type} {nE nM : ℕ} {D : CellLayerData k C nE nM}
    {X : Instance.InstanceData k C nE nM} {R : CellCalculus.CellCalculusEntry D}
    {T : TreeEntry D R} {Y : CellLayerEntries D R T} {N : CoerciveNumbers}
    {B : ReductionEntries k}

theorem analytic_data (h : CellSystemCondition D X R T Y N B) :
    ∃ c : ℝ, IsExtendedCertificate ({ D.cert with decay := c } : ExtendedCertificateData k) := by
  have profile : InstantiationHolds := instantiation_holds_of_open stepPhase_holds movedFieldJointSmooth_holds
    movedFieldUniformDecay_holds pinValueContinuous_holds pressureFieldRegular_holds
  have offsets : OffsetClauseHolds := offsetClause_holds_of stepPhase_holds pressureFieldRegular_holds
    offsetBallIdentity_holds
  have quad : AdjointQuadraticBridgeHolds := adjointQuadraticBridge_of
    (adjointQuadTerm_of matrixFacts perturbationSliceHolds energyBoundsHolds_proof
      cubicWeightProductHolds periodGlue) periodGlue
  have dual : DualBoundedBoundHolds := dualBoundedBound_of_parts remainderPlainHolds_proof remainderAzimuthalHolds_proof
  have adj : AdjointDefectBridgeHolds := adjointDefectBridge_of_pieces
    (representationHolds_of_density testFieldDensityHolds_proof)
    potentialBoundHolds_proof dual pinChargeHolds_proof freeShiftBoundHolds_proof
  have structureData : AdjointStructureHolds := adjointStructure_holds_of
    (adjointField_holds_of fieldDecayOrder_holds fieldPotential_holds classicalDivergenceWeak_holds)
    (profilePiecesFlow_of stepPhase_holds movedFieldUniformDecay_holds)
  exact isExtendedCertificate_of_parts profile offsets gapTransferBridgeHolds_proof
    formShiftBridgeHolds_proof (frozenFormBridgeHolds_of_convection convectionIdentity_holds)
    quad adj structureData smoothShiftPiecesHolds PotentialShape.potentialParts_holds h

theorem no_pin_gap (h : CellSystemCondition D X R T Y N B) (q : Fin k → ℝ) :
    D.cert.targetGap q = 0 := by
  funext i
  exact sub_eq_zero.mpr (h.instantiation.1.target_eq q i)

theorem force_radius (h : CellSystemCondition D X R T Y N B) :
    ∃ H : ℝ, ∀ s y, H < ‖y‖ → ∀ i, D.cert.actuator i s y = 0 := by
  obtain ⟨F,_,H,_,ha⟩ := h.cell.given_shape
  refine ⟨H,fun s y hy i => ?_⟩
  rw [ha.actuator_eq i]
  exact compactFieldSupportRadius_holds _ _ _ (ha.actuatorParams_valid i)
    (ha.actuators_valid i) (ha.edge_break i) s y ((ha.radius_le i).trans_lt hy)

theorem cell_response (h : CellSystemCondition D X R T Y N B)
    {q : Fin k → ℝ} (hq : q ∈ D.cert.params)
    {φ : ℝ → Space → Space} (ht : IsSpaceTimeTestField φ) (hn : ‖testInHH φ‖ ≤ 1) :
    |raw (D.cert.period q) (D.cert.profile q) φ + response D.cert q φ| < 0.00044892 := by
  obtain ⟨_,hd⟩ := analytic_data h
  exact ((cancellation_required hd hq ht).trans
    (mul_le_of_le_one_right (h.certificate.defect_nonneg q hq).1 hn)).trans_lt
      (residual_limits h hq).1

theorem outside_force (h : CellSystemCondition D X R T Y N B) :
    ∃ H : ℝ, ∀ q ∈ D.cert.params, ∀ φ, IsSpaceTimeTestField φ → ‖testInHH φ‖ ≤ 1 →
      (∀ s y, φ s y ≠ 0 → H < ‖y‖) → |raw (D.cert.period q) (D.cert.profile q) φ| < 0.00044892 := by
  obtain ⟨H,hs⟩ := force_radius h
  obtain ⟨_,hd⟩ := analytic_data h
  refine ⟨H,fun q hq φ ht hn he => ?_⟩
  have ho := actuator_off_test hd hq ht (fun s y hy => hs s y (he s y hy))
  have hzero : response D.cert q φ = 0 := ho
  have hr := cell_response h hq ht hn
  rwa [hzero,add_zero] at hr

end IndependentAudit.Correction
namespace IndependentAudit
#print axioms Correction.analytic_data
#print axioms Correction.no_pin_gap
#print axioms Correction.force_radius
#print axioms Correction.cell_response
#print axioms Correction.outside_force
end IndependentAudit
