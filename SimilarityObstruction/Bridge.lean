import SimilarityObstruction.Region

/-!
Relate the strong similarity residual to the corrected defect. The test
pressure is arbitrary and its gradient discrepancy is retained. In particular
the input weak Hessian is never silently replaced by a pointwise Hessian.
-/
noncomputable section
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CellLayerSystem
open MeasureTheory
namespace IndependentAudit

variable {k : ℕ}

def physicalResidual (P : ℝ) (W : ℝ → Space → Space) (p : ℝ → Space → ℝ)
    (σ : ℝ) (y : Space) :=
  SimilarityResidual (fun t => W (P⁻¹*t)) (fun t => p (P⁻¹*t)) (P*σ) y

theorem normalized_formula {P : ℝ} (hP : P ≠ 0)
    (W : ℝ → Space → Space) (p : ℝ → Space → ℝ) (σ : ℝ) (y : Space) :
    physicalResidual P W p σ y =
      (1/P) • deriv (fun t => W t y) σ + (1/2 : ℝ) • W σ y +
      (1/2 : ℝ) • fderiv ℝ (W σ) y y - sumSecondPartialsAt (W σ) y +
      advectionAt (W σ) y + gradientAt (p σ) y := by
  have h : deriv (fun t => W (P⁻¹*t) y) (P*σ) =
      P⁻¹ • deriv (fun t => W t y) (P⁻¹*(P*σ)) :=
    deriv_comp_mul_left P⁻¹ (fun t => W t y) (P*σ)
  unfold physicalResidual SimilarityResidual
  dsimp only
  rw [h,inv_mul_cancel_left₀ hP,one_div P]

theorem trace_identity (u : Space → Space) (y : Space) :
    sumSecondPartialsAt u y = secondDerivTrace (fderiv ℝ (fderiv ℝ u) y) := by
  unfold sumSecondPartialsAt secondDerivTrace
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_two_apply]
  rfl

def correctionField (d : ExtendedCertificateData k) (q : Fin k → ℝ)
    (p : ℝ → Space → ℝ) (σ : ℝ) (y : Space) : Space :=
  (sumSecondPartialsAt (d.profile q σ) y - secondDerivTrace (d.profileSecondDeriv q σ y)) +
  (d.pressureGrad q σ y - gradientAt (p σ) y) +
  ∑ i, d.multiplier q i • d.actuator i σ y

theorem corrected_formula (d : ExtendedCertificateData k) (q : Fin k → ℝ)
    (hp : d.period q ≠ 0) (p : ℝ → Space → ℝ) (σ : ℝ) (y : Space) :
    d.defect q σ y =
      physicalResidual (d.period q) (d.profile q) p σ y + correctionField d q p σ y := by
  rw [normalized_formula hp]
  unfold ExtendedCertificateData.defect weakDefectField correctionField
  abel

theorem correction_bound (d : ExtendedCertificateData k) (q : Fin k → ℝ)
    (p : ℝ → Space → ℝ) (σ : ℝ) (y : Space) :
    ‖correctionField d q p σ y‖ ≤
      ‖sumSecondPartialsAt (d.profile q σ) y - secondDerivTrace (d.profileSecondDeriv q σ y)‖ +
      ‖d.pressureGrad q σ y - gradientAt (p σ) y‖ +
      ∑ i, |d.multiplier q i| * ‖d.actuator i σ y‖ := by
  unfold correctionField
  apply le_trans (norm_add_le _ _)
  apply add_le_add (norm_add_le _ _)
  simpa only [norm_smul, Real.norm_eq_abs] using
    (norm_sum_le (Finset.univ : Finset (Fin k)) (fun i => d.multiplier q i • d.actuator i σ y))

theorem raw_floor (d : ExtendedCertificateData k) (q : Fin k → ℝ)
    (hp : d.period q ≠ 0) (p : ℝ → Space → ℝ) (σ : ℝ) (y : Space) :
    ‖physicalResidual (d.period q) (d.profile q) p σ y‖ - ‖correctionField d q p σ y‖ ≤
      ‖d.defect q σ y‖ := by
  rw [corrected_formula d q hp p]
  exact sub_le_iff_le_add.mpr (by
    simpa using norm_sub_le
      (physicalResidual (d.period q) (d.profile q) p σ y + correctionField d q p σ y)
      (correctionField d q p σ y))

variable {C : Type} {nE nM : ℕ} {D : CellLayerData k C nE nM}
    {X : Instance.InstanceData k C nE nM} {R : CellCalculus.CellCalculusEntry D}
    {T : TreeEntry D R} {Y : CellLayerEntries D R T} {N : CoerciveNumbers}
    {B : ReductionEntries k}

/-- Local lower bound on the strong residual, allowing an upper bound
on the discrepancy. Works for every admissible parameter and test pressure. -/
theorem raw_region_budget (h : CellSystemCondition D X R T Y N B)
    {q : Fin k → ℝ} (hq : q ∈ D.cert.params) (p : ℝ → Space → ℝ)
    {I : Set ℝ} {A : Set Space} (hI : MeasurableSet I) (hA : MeasurableSet A)
    (hsub : I ⊆ Set.Icc 0 1) {lo hi : ℝ} (hgap : hi ≤ lo)
    (hl : ∀ s ∈ I, ∀ y ∈ A,
      lo ≤ ‖physicalResidual (D.cert.period q) (D.cert.profile q) p s y‖)
    (hu : ∀ s ∈ I, ∀ y ∈ A, ‖correctionField D.cert q p s y‖ ≤ hi) :
    ENNReal.ofReal ((lo-hi)^2) * volume A * volume I < ENNReal.ofReal (0.00044892^2) := by
  apply region_budget h hq hI hA hsub (sub_nonneg.mpr hgap)
  intro s hs y hy
  exact (sub_le_sub (hl s hs y hy) (hu s hs y hy)).trans
    (raw_floor D.cert q (h.shape_valueSets.period_pos q hq).ne' p s y)

end IndependentAudit
