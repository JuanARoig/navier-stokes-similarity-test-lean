import SimilarityObstruction.Bounds

/-! Local rejection tests on the actual corrected certificate defect.
There is no assumption that the candidate or the defect is continuous. -/
noncomputable section
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CellLayerSystem
open MeasureTheory
open scoped ENNReal

namespace IndependentAudit

theorem region_lower {I : Set ℝ} {A : Set Space} {F : ℝ → Space → Space}
    (hI : MeasurableSet I) (hA : MeasurableSet A) (hsub : I ⊆ Set.Icc 0 1)
    {d : ℝ} (hd : 0 ≤ d) (hl : ∀ s ∈ I, ∀ y ∈ A, d ≤ ‖F s y‖) :
    ENNReal.ofReal (d^2) * volume A * volume I ≤
      periodLIntegral (fun s y => ‖F s y‖^2) := by
  let G := fun s y => ENNReal.ofReal (‖F s y‖ ^ 2)
  calc
    _ = ∫⁻ _ in I, ENNReal.ofReal (d^2) * volume A := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ s in I, ∫⁻ y, G s y := by
      apply setLIntegral_mono' hI
      intro s hs
      rw [← setLIntegral_const]
      apply le_trans _ (setLIntegral_le_lintegral A (G s))
      exact setLIntegral_mono' hA (fun y hy =>
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hd (hl s hs y hy) 2))
    _ ≤ _ := lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl

variable {k : ℕ} {C : Type} {nE nM : ℕ} {D : CellLayerData k C nE nM}
    {X : Instance.InstanceData k C nE nM} {R : CellCalculus.CellCalculusEntry D}
    {T : TreeEntry D R} {Y : CellLayerEntries D R T} {N : CoerciveNumbers}
    {B : ReductionEntries k}

theorem region_budget (h : CellSystemCondition D X R T Y N B)
    {q : Fin k → ℝ} (hq : q ∈ D.cert.params)
    {I : Set ℝ} {A : Set Space} (hI : MeasurableSet I) (hA : MeasurableSet A)
    (hsub : I ⊆ Set.Icc 0 1) {d : ℝ} (hd : 0 ≤ d)
    (hl : ∀ s ∈ I, ∀ y ∈ A, d ≤ ‖D.cert.defect q s y‖) :
    ENNReal.ofReal (d^2) * volume A * volume I < ENNReal.ofReal (0.00044892^2) :=
  lt_of_le_of_lt (region_lower hI hA hsub hd hl) (residual_integral h hq)

/-- A single rigorous obstruction at the zero parameter suffices. -/
theorem reject_at_origin {I : Set ℝ} {A : Set Space}
    (hI : MeasurableSet I) (hA : MeasurableSet A) (hsub : I ⊆ Set.Icc 0 1)
    {d : ℝ} (hd : 0 ≤ d)
    (hl : ∀ s ∈ I, ∀ y ∈ A, d ≤ ‖D.cert.defect 0 s y‖)
    (hbig : ENNReal.ofReal (0.00044892^2) ≤ ENNReal.ofReal (d^2) * volume A * volume I) :
    ¬ CellSystemCondition D X R T Y N B :=
  fun h => (not_lt_of_ge hbig) (region_budget h (origin_mem h) hI hA hsub hd hl)

end IndependentAudit
