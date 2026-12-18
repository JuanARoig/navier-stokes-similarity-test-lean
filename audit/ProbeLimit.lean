import ProbePair
import ForceLimit

/-! Reduce the operator bound to two explicit integrals of a periodic
probe. The curl potential here belongs to the probe, not to the velocity. -/
noncomputable section
open Breakdown Breakdown.Cert Breakdown.AdjointDefect MeasureTheory
open Breakdown.Cert.Internal.ExtendedAdjointEnclosure
namespace IndependentAudit.Correction
set_option maxHeartbeats 1600000

variable {k : ℕ} {d : ExtendedCertificateData k} {q : Fin k → ℝ}
    {φ A : ℝ → Space → Space} {C γ β ρ B : ℝ}

theorem flow_piece (hd : IsExtendedCertificate d) (hq : q ∈ d.params) :
    IsFlowPiece (d.profile q) d.decay := by
  have hp := Breakdown.Cert.Internal.ExtendedHeldWeakEquation.decay_nonneg hd hq
  refine ⟨Breakdown.Cert.Internal.ExtendedHeldWeakEquation.profile_joint hd q,
    hd.profile_periodic q,hd.profile_divergence q hq,fun s y => ?_⟩
  have hy := norm_nonneg y
  have h := hd.profile_decay q hq s y
  refine ⟨h.1.trans (div_le_self hp (by linarith)),
    h.2.1.trans (div_le_div_of_nonneg_left hp (by positivity) ?_)⟩
  nlinarith only [hy,sq_nonneg ‖y‖]

open Breakdown.Cert.Internal.TestPairing in
theorem unit_test (ht : IsSpaceTimeTestField φ)
    (hn : periodLIntegral (fun s y => ‖periodize φ s y‖ ^ 2) ≤ 1) : ‖testInHH φ‖ ≤ 1 := by
  obtain ⟨R,_,hr⟩ := exists_bound ht.2.1
  have h := Breakdown.Cert.Internal.Data.norm_physToHH_sq_le projection
    (periodize_isPeriodicField ht.1 ht.2.1 hr)
  have e := h.trans (ENNReal.toReal_mono ENNReal.one_ne_top hn)
  rw [ENNReal.toReal_one] at e
  exact le_of_sq_le_sq (by rw [one_pow]; exact e) zero_le_one

theorem variation_rep (hd : IsExtendedCertificate d) (hq : q ∈ d.params)
    (f : HH) (F : ℝ → Space → Space) (hF : IsPeriodicField F) (he : physToHH F = firstVariation d q f)
    (v : VelField) (G : GradField) (H : SecondField) (g : ℝ → Space → Space)
    (hread : IsReadingOf (freeInv (d.period q) f) v G H)
    (hpert : IsPerturbation d.symmetries (d.period q) v G H g)
    (hg : ∀ ψ, IsSpaceTimeTestField ψ → ∫ z : ℝ × Space,
      (inner ℝ (g z.1 z.2) (ψ z.1 z.2) + matInner (G z.1 z.2) (fderiv ℝ (ψ z.1) z.2)) =
      inner ℝ f (testInHH ψ)) :
    IsRightSide (d.profile q) d.actuator 0 v G g F ∧
      gradientNorm G = ‖gradCLM (freeInv (d.period q) f)‖ := by
  have hc := (extendedConvectionHolds_of readingExistsHolds_proof projection testPairingHolds_proof
    d hd q hq).2.2 _ v G H hread
  have hside : IsRightSide (d.profile q) d.actuator 0 v G g F := by
    refine isRightSide_zero d.actuator (continuous_profile_slice hd q)
      (continuous_fderiv_profile_slice hd q) f (convection d.toCertificateData q (freeInv (d.period q) f)) F hread hpert ?_ hg hc
    intro ψ hψ
    exact (testPairingHolds_proof F hF ψ hψ).symm.trans
      (congrArg (fun z => inner ℝ z (testInHH ψ)) he)
  have hadm : IsAdmissibleWeight d.weightFn d.weight :=
    ⟨hd.weight_pos, hd.weightFn_measurable, hd.weightFn_lower, d.weightMax, hd.weightFn_upper⟩
  have eG : gradientNorm G = ‖gradCLM (freeInv (d.period q) f)‖ :=
    (congrArg Real.sqrt (energy _ _ hadm _ v G H hread).2.1).trans
      (Real.sqrt_sq (norm_nonneg (gradCLM (freeInv (d.period q) f))))
  exact ⟨hside,eG⟩

theorem has_reading (u : XX) :
    ∃ v G H, IsReadingOf u v G H :=
  (readingExistsHolds_proof u).elim fun v hv => hv.elim fun G hG =>
    hG.elim fun H hH => ⟨v,G,H,hH.1⟩

theorem realized (hd : IsExtendedCertificate d) (hq : q ∈ d.params)
    (f : HH) (hinv : f ∈ invariantHH d.symmetries) :
    ∃ (v : VelField) (G : GradField) (H : SecondField) (g F : ℝ → Space → Space),
      IsPerturbation d.symmetries (d.period q) v G H g ∧ IsPeriodicField F ∧
      IsRightSide (d.profile q) d.actuator 0 v G g F ∧
      physToHH F = firstVariation d q f ∧ gradientNorm G = ‖gradCLM (freeInv (d.period q) f)‖ := by
  refine (has_reading (freeInv (d.period q) f)).elim fun v hv => hv.elim fun G hG =>
    hG.elim fun H hread => ?_
  refine (perturbation d.symmetries (d.period q) (hd.period_pos q hq) f hinv v G H hread).elim
    fun g hg => ?_
  refine (exists_representative projection (firstVariation d q f)).elim fun F hF => ?_
  have h := variation_rep hd hq f F hF.1 hF.2 v G H g hread hg.1 hg.2
  exact ⟨v,G,H,g,F,hg.1,hF.1,h.1,hF.2,h.2⟩

theorem probe_estimate (hd : IsExtendedCertificate d) (hq : q ∈ d.params)
    (ht : IsSpaceTimeTestField φ) (hz : IsAdjointField (periodize φ) C γ)
    (ha : IsCurlPotential (periodize φ) A C β)
    (hr : RemainderDualBound (adjointTransport (d.period q) (d.profile q) (periodize φ)) ρ)
    (hb : 0 ≤ B)
    (hm : periodLIntegral (fun s y => matSq (fderiv ℝ (periodize φ s) y)) ≤ ENNReal.ofReal (B^2)) :
    adjointBound d q φ (ρ+B) := by
  intro f hinv
  obtain ⟨v,G,H,g,F,hp,hF,hside,he,hG⟩ := realized hd hq f hinv
  have eF : inner ℝ (firstVariation d q f) (testInHH φ) = periodPairing F (periodize φ) :=
    (congrArg (fun z => inner ℝ z (testInHH φ)) he.symm).trans (probe_pairing hF ht)
  exact (congrArg abs eF).le.trans ((periodic_dual (flow_piece hd hq) hz ha hp hF
    hside hr hb hm).trans_eq (congrArg (fun z => (ρ+B)*z) hG))

end IndependentAudit.Correction
namespace IndependentAudit
#print axioms Correction.flow_piece
#print axioms Correction.unit_test
#print axioms Correction.variation_rep
#print axioms Correction.has_reading
#print axioms Correction.realized
#print axioms Correction.probe_estimate
end IndependentAudit
