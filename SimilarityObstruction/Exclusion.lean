import SimilarityObstruction.Corrected

/-! Direct consequences for the trial period and a zero-parameter test.
The corrected test has an explicit hypothesis on the total correction. -/
noncomputable section
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CellLayerSystem
open MeasureTheory
open scoped ContDiff ENNReal
namespace IndependentAudit.Tail.Mode

theorem trial_frequency : (17:ℝ) ≤ 2*Real.pi/0.36 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 0.36)]
  norm_num
  linarith [Real.pi_gt_d2]

/-- An exact similarity solution cannot retain even one of the two
specified restrictions of our analytic trial. -/
theorem no_exact_zone (Q : Zone) (W : ℝ → Space → Space)
    (he : agrees Q W (2*Real.pi/0.36)) (p : ℝ → Space → ℝ)
    (hp : ∀ t, ContDiff ℝ ∞ (p t)) :
    ¬ (∀ t x, SimilarityResidual W p t x = 0) := by
  intro hz
  have hm : Measurable (Function.uncurry (SimilarityResidual W p)) := by
    have heq : Function.uncurry (SimilarityResidual W p) = fun _ => (0:Space) :=
      funext fun y => hz y.1 y.2
    rw [heq]
    exact measurable_const
  have hv := raw_period_floor Q (by norm_num : (0:ℝ) < 0.36) trial_frequency he p hp hm
  have hzero : periodLIntegral (fun σ y => ‖SimilarityResidual W p (0.36*σ) y‖^2) = 0 := by
    simp [periodLIntegral,hz]
  rw [hzero] at hv
  exact (not_le.mpr (ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ) < 0.0000072))) hv

variable {k : ℕ} {C : Type} {nE nM : ℕ} {D : CellLayerData k C nE nM}
    {X : Instance.InstanceData k C nE nM} {R : CellCalculus.CellCalculusEntry D}
    {T : TreeEntry D R} {Y : CellLayerEntries D R T} {N : CoerciveNumbers}
    {B : ReductionEntries k}

theorem reject_small_correction (Q : Zone) (p : ℝ → Space → ℝ)
    (hp : ∀ s, ContDiff ℝ ∞ (p s))
    (hP : D.cert.period 0 = 0.36)
    (he : agrees Q (fun s => D.cert.profile 0 ((D.cert.period 0)⁻¹*s)) (2*Real.pi/D.cert.period 0))
    (hm : Measurable (Function.uncurry (SimilarityResidual
      (fun s => D.cert.profile 0 ((D.cert.period 0)⁻¹*s))
      (fun s => p ((D.cert.period 0)⁻¹*s)))))
    (hc : Measurable (Function.uncurry (correctionField D.cert 0 p)))
    (hs : budget (correctionField D.cert 0 p) ≤ ENNReal.ofReal (0.00223^2)) :
    ¬ CellSystemCondition D X R T Y N B := by
  intro h
  have hk : 17 ≤ 2*Real.pi/D.cert.period 0 := by rw [hP]; exact trial_frequency
  exact (not_lt_of_ge hs) (cell_correction_floor Q h (origin_mem h) p hp hk he hm hc)

end IndependentAudit.Tail.Mode
