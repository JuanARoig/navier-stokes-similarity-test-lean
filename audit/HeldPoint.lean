import Breakdown.Cert.ExtendedMain

/-! Expose the parameter and the small perturbation before the last existential
elimination in the upstream ExtendedMain proof. The dependency ordering follows
Breakdown.Cert.ExtendedAssembly and the inputs are upstream theorems. -/
noncomputable section
open Breakdown Breakdown.Cert
namespace IndependentAudit.Correction

theorem projection : ProjectionHolds :=
  ⟨exists_projSpec, norm_solProj_le, inner_solProj, solProj_toPhysH⟩

theorem energy : ReadingEnergyHolds :=
  readingEnergyHolds_of (fun x => halfSsp_of_xbar x)

theorem projected_data : ExtendedDataHolds :=
  extendedDataHolds_of projection testPairingHolds_proof energy

theorem nonlinear : ProductBoundHolds :=
  productBoundHolds_of (sliceSupBoundHolds_of (fun x => halfSsp_of_xbar x))
    readingExistsHolds_proof energy

/-- The zero is of the *sum* of multipliers. The approximate force need
not vanish at this parameter. -/
theorem zero_point : ExtendedExistsZeroHeldHolds := by
  have graph : GraphClosedHolds := fun x => halfSsp_of_xbar x
  have prop : PropagatorBoundHolds :=
    ⟨fun t ht x => by simpa only [neg_div] using norm_slicePropagator_le t ht x,
      fun x => GradInv.Internal.continuousOn_slicePropagator x⟩
  have inv : GradInvHolds := fun p _ =>
    ⟨integrable_propagatorIntegrand p, exists_gradInvSpec p⟩
  have free := freeInvHolds_of prop inv graph
  have equiv := freeEquivariantHolds_of free
  have pert := freePerturbationHolds_of free equiv readingExistsHolds_proof projection
    testPairingHolds_proof prop inv graph
  have conv : ExtendedConvectionHolds := extendedConvectionHolds_of readingExistsHolds_proof projection testPairingHolds_proof
  have adj : ExtendedAdjointEnclosureHolds := extendedAdjointEnclosureHolds_of
    (extendedAdjointPairingHolds_of projection testPairingHolds_proof)
    pert readingExistsHolds_proof energy conv projected_data nonlinear
    testPairingHolds_proof projection Held.adjointEnclosure
  have compact := localCompactnessHolds_of
    (timeModulusHolds_of free readingExistsHolds_proof projection prop inv graph)
    (spaceModulusHolds_of readingExistsHolds_proof graph) translationCriterionHolds_proof free
    readingExistsHolds_proof
  have bilinear := productPairingHolds_of nonlinear projection testPairingHolds_proof
    readingExistsHolds_proof
  have lim : ExtendedHeldLimitHolds := extendedHeldLimitHolds_of (periodContinuityHolds_of free) compact
    (extendedConvectionContinuityHolds_of conv) (extendedDataContinuityHolds_of projected_data)
    bilinear nonlinear free projected_data readingExistsHolds_proof testDenseHolds_proof
  have symm : ExtendedInvarianceHolds := extendedInvarianceHolds_of conv projection testPairingHolds_proof testDenseHolds_proof
  have coerc : ExtendedCoerciveBorderedHolds := extendedCoerciveBorderedHolds_of readingExistsHolds_proof energy pert conv
    projected_data testPairingHolds_proof
  have border : ExtendedBorderedInvertibleHolds := extendedBorderedInvertibleHolds_of
    (extendedConvectionCompactHolds_of compact conv free) coerc symm equiv
  have loc := freeEnergyLocalHolds_of prop inv graph free
  have frozen : ExtendedFrozenBridgeHolds := extendedFrozenBridgeHolds_of
    (sliceReadingHolds_of loc readingExistsHolds_proof graph inv free) equiv projection
  have est : ExtendedSupBoundHolds := extendedSupBoundHolds_of loc frozen symm projected_data energy conv equiv
  have fixed : ExtendedHeldExistsUniqueHolds := extendedHeldExistsUniqueHolds_of contractionFixedPointHolds_proof
    (extendedHeldMetricHolds_of graph energy)
    (extendedHeldMapsToHolds_of border coerc est nonlinear bilinear projected_data symm equiv rowNormHolds)
    (extendedHeldContractsHolds_of border coerc est nonlinear bilinear
      (productSubHolds_of readingExistsHolds_proof nonlinear) projected_data symm equiv rowNormHolds)
    border equiv symm
  intro k d hd
  exact extendedExistsZeroHeldHolds_of fixed (extendedMultiplierContinuityHolds_of lim fixed)
    adj extendedStiffEnclosureHolds Held.testSetZero d hd

variable {k : ℕ} {d : ExtendedCertificateData k}

theorem normalized (hd : IsExtendedCertificate d) :
    IsNormalExtendedCertificate d.withUnitWeight.atProfile :=
  ⟨extendedAtProfileHolds (extendedUnitWeightHolds hd), rfl, rfl, rfl, rfl⟩

theorem selected (hd : IsExtendedCertificate d) :
    ∃ q ∈ d.params, ∃ f κ, d.withUnitWeight.atProfile.IsHeldSolution q f κ ∧
      d.withUnitWeight.atProfile.multiplier q + κ = 0 :=
  zero_point _ (normalized hd)

end IndependentAudit.Correction
namespace IndependentAudit
#print axioms Correction.projection
#print axioms Correction.energy
#print axioms Correction.projected_data
#print axioms Correction.nonlinear
#print axioms Correction.zero_point
#print axioms Correction.normalized
#print axioms Correction.selected
end IndependentAudit
