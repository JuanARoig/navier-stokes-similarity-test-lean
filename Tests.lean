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

-- A constant positive tangential coefficient is impossible on this shell,
-- regardless of the prescribed radial coefficient with zero endpoints.
example (A : ℝ → ℝ) (ha : Differentiable ℝ A) (hl : A 22 = 0) (hr : A 40 = 0) :
    ¬ ∃ v w, ZonalRealizes 22 40 A (fun _ => 1) v w := by
  rw [zonal_range (by norm_num) (by norm_num) ha continuous_const hl hr]
  simp only [mul_one]
  exact ne_of_gt (intervalIntegral.integral_pos (by norm_num) continuousOn_id
    (fun x hx => (show (0 : ℝ) ≤ 22 by norm_num).trans hx.1.le)
    ⟨31,by norm_num,by norm_num⟩)

-- The orbit average does not discard the second harmonic of advection.
example {u : ℂ} (hu : u^19 = 1) (hn : u ≠ 1) (F S : ℝ) (H Q : ℂ) :
    (∑ j ∈ Finset.range 19, (F+(u^j*H).re+(S+((u^j)^2*Q).re))^2)/19 =
      F^2 + (Complex.normSq H/2+2*F*S) + (S^2+Complex.normSq Q/2) := by
  simpa using orbit_square hu hn F S H Q 1
