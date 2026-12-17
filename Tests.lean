import SimilarityObstruction

/-! Apply the exclusions directly to the upstream Cartesian residual. -/
open Breakdown IndependentAudit.Tail IndependentAudit.Tail.Mode
open scoped ContDiff ENNReal

-- The zone assumption is satisfied by the explicit field itself.
example (p : ℝ → Space → ℝ) (hp : ∀ t, ContDiff ℝ ∞ (p t)) :
    ¬ (∀ s x, SimilarityResidual (trial (wave (2*Real.pi/0.36)) A) p s x = 0) :=
  no_exact_zone .core _ (fun _ _ _ => rfl) p hp

-- The shell test permits unrestricted changes to the center.
example (W : ℝ → Space → Space)
    (he : ∀ s x, 64 < ‖x‖ ∧ ‖x‖ < 80 →
      W s x = trial (wave (2*Real.pi/0.36)) A s x)
    (p : ℝ → Space → ℝ) (hp : ∀ t, ContDiff ℝ ∞ (p t))
    (hm : Measurable (Function.uncurry (SimilarityResidual W p))) :
    ENNReal.ofReal 0.0000072 ≤
      periodLIntegral (fun σ y => ‖SimilarityResidual W p (0.36*σ) y‖^2) :=
  raw_period_floor .shell (by norm_num : (0:ℝ) < 0.36) trial_frequency he p hp hm
