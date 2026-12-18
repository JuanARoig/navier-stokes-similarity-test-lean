import HeldPoint
import Breakdown.CellReduction.AdjointAssemblyFields
import Breakdown.CellReduction.AdjointRemainderPlain
import Breakdown.CellReduction.AdjointPotentialBound
import Breakdown.CellReduction.AdjointRepresentation
import Breakdown.CellReduction.AdjointTestDensity

/-! A quantitative bound for the response to an arbitrary periodic
adjoint probe. No membership in the certificate's list of adjoints is needed. -/
noncomputable section
open Breakdown Breakdown.Cert Breakdown.AdjointDefect MeasureTheory
open Breakdown.AdjointDefect.Internal
namespace IndependentAudit.Correction

set_option maxHeartbeats 900000

open Breakdown.Cert.Internal.TestPairing in
theorem probe_pairing {F φ : ℝ → Space → Space}
    (hF : IsPeriodicField F) (ht : IsSpaceTimeTestField φ) :
    inner ℝ (physToHH F) (testInHH φ) = periodPairing F (periodize φ) := by
  obtain ⟨R,_,hr⟩ := exists_bound ht.2.1
  obtain ⟨a,ha,ha'⟩ := exists_curve F hF
  obtain ⟨b,hb,hb'⟩ := exists_curve _ (periodize_isPeriodicField ht.1 ht.2.1 hr)
  refine (inner_eq_of_ae ha hb).trans ?_
  unfold periodPairing
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [ha',hb'] with s hs ht'
  rw [← hs.2, ← ht'.2]
  obtain ⟨hsm,hc,hdiv⟩ := periodize_slice ht.1 hr ht.2.2 s
  exact inner_solField_test _ hsm hc hdiv _ hs.1

theorem perturbation : FreePerturbationHolds := by
  have hg : GraphClosedHolds := fun x => halfSsp_of_xbar x
  have hb : PropagatorBoundHolds :=
    ⟨fun t ht x => by simpa only [neg_div] using norm_slicePropagator_le t ht x,
      fun x => GradInv.Internal.continuousOn_slicePropagator x⟩
  have hi : GradInvHolds := fun p _ =>
    ⟨integrable_propagatorIntegrand p, exists_gradInvSpec p⟩
  have hf := freeInvHolds_of hb hi hg
  exact freePerturbationHolds_of hf (freeEquivariantHolds_of hf)
    readingExistsHolds_proof projection testPairingHolds_proof hb hi hg

variable {k : ℕ} {W ζ A : ℝ → Space → Space} {D C γ β ρ B P : ℝ}
    {Γ : Set Symmetry} {v : VelField} {G : GradField} {H : SecondField}
    {g F : ℝ → Space → Space} {b : Fin k → ℝ → Space → Space}

theorem periodic_dual (hw : IsFlowPiece W D)
    (hz : IsAdjointField ζ C γ) (ha : IsCurlPotential ζ A C β)
    (hv : IsPerturbation Γ P v G H g) (hf : IsPeriodicField F)
    (he : IsRightSide W b 0 v G g F)
    (ht : RemainderDualBound (adjointTransport P W ζ) ρ)
    (hb : 0 ≤ B)
    (hm : periodLIntegral (fun s y => matSq (fderiv ℝ (ζ s) y)) ≤ ENNReal.ofReal (B^2)) :
    |periodPairing F ζ| ≤ (ρ+B)*gradientNorm G := by
  let M := fun s y => fderiv ℝ (ζ s) y
  let T := adjointTransport P W ζ
  have hM : AEStronglyMeasurable (fun z : ℝ × Space => M z.1 z.2) volume :=
    (slice_fderiv_continuous hz.smooth).aestronglyMeasurable
  have iM := matrix_integrable hv (M := M) (β := γ+1)
    (by linarith only [hz.rate_gt]) hM (fun s y => (hz.decay s y).2.2)
  have iT := pairing_integrable weightedPairingIntegrable_proof hv hz.rate_gt
    (continuous_adjointTransport P hw.smooth hz.smooth).aestronglyMeasurable (norm_adjointTransport_le P hw hz)
  have boundT := (ht v G hv.measurable_velocity
    hv.measurable_gradient hv.weak_gradient hv.sixth_power hv.gradient_finite).2.2
  have hvG : periodLIntegral (fun s y => matSq (G s y)) ≤
      ENNReal.ofReal (gradientNorm G ^ 2) := by
    rw [gradientNorm,Real.sq_sqrt ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hv.gradient_finite.ne]
  have boundM := PotentialBound.period_matrix_bound hv.measurable_gradient hM iM
    (Real.sqrt_nonneg _) hb hvG hm
  have rep := representationHolds_of_density testFieldDensityHolds_proof Γ P D C γ β W ζ A
    b v g F G H hw hz ha hv hf.1 hf.2.1 hf.2.2 he
  have split : periodPairing F ζ = periodInnerIntegral v T + periodMatrixIntegral G M := by
    unfold periodInnerIntegral periodMatrixIntegral
    rw [rep]
    exact (iterated_eq (f := fun s y => inner ℝ (v s y) (T s y) + matInner (G s y) (M s y))
      (iT.add iM)).trans ((integral_add iT iM).trans
        (congrArg₂ (· + ·)
        (iterated_eq (f := fun s y => inner ℝ (v s y) (T s y)) iT).symm
        (iterated_eq (f := fun s y => matInner (G s y) (M s y)) iM).symm))
  rw [split,add_mul,mul_comm B]
  exact (abs_add_le _ _).trans (add_le_add boundT boundM)

end IndependentAudit.Correction
namespace IndependentAudit
#print axioms Correction.probe_pairing
#print axioms Correction.perturbation
#print axioms Correction.periodic_dual
end IndependentAudit
