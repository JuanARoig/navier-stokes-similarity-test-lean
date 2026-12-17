import SimilarityObstruction.Period
import SimilarityObstruction.Bridge

/-! Transfer a bound on the strong residual to a necessary size of the
entire correction, including the weak derivative terms and actuators. -/
noncomputable section
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CellLayerSystem
open MeasureTheory
open scoped ContDiff ENNReal
namespace IndependentAudit.Tail.Mode

def budget (V : ℝ → Space → Space) :=
  periodLIntegral (fun t x => ‖V t x‖^2)

theorem cost_compare (V D C : ℝ → Space → Space)
    (hc : Measurable (Function.uncurry C)) (h : ∀ t x, ‖V t x‖ - ‖C t x‖ ≤ ‖D t x‖) :
    budget V ≤ ENNReal.ofReal 6 * budget D + ENNReal.ofReal 1.2 * budget C := by
  have hcm := (measured_cost C hc).2
  have hc' : Measurable (fun t => ENNReal.ofReal 1.2 * spaceCost C t) := measurable_const.mul hcm
  have hx (t : ℝ) : spaceCost V t ≤
      ENNReal.ofReal 6 * spaceCost D t + ENNReal.ofReal 1.2 * spaceCost C t := by
    have hm : Measurable (fun x => ENNReal.ofReal 1.2 * ENNReal.ofReal (‖C t x‖^2)) :=
      measurable_const.mul ((((measured_cost C hc).1 t).norm.pow_const 2).ennreal_ofReal)
    unfold spaceCost
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_right _ hm]
    refine lintegral_mono fun x => ?_
    dsimp only
    rw [← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have he := pow_le_pow_left₀ (norm_nonneg _) (sub_le_iff_le_add.mp (h t x)) 2
    nlinarith only [he,sq_nonneg (5*‖D t x‖-‖C t x‖)]
  change (∫⁻ t in Set.Icc (0:ℝ) 1, spaceCost V t) ≤
    ENNReal.ofReal 6 * (∫⁻ t in Set.Icc (0:ℝ) 1, spaceCost D t) +
    ENNReal.ofReal 1.2 * (∫⁻ t in Set.Icc (0:ℝ) 1, spaceCost C t)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_right _ hc']
  exact lintegral_mono hx

theorem correction_required (V D C : ℝ → Space → Space)
    (hc : Measurable (Function.uncurry C)) (h : ∀ t x, ‖V t x‖ - ‖C t x‖ ≤ ‖D t x‖)
    (hv : ENNReal.ofReal 0.0000072 ≤ budget V)
    (hd : budget D < ENNReal.ofReal (0.00044892^2)) :
    ENNReal.ofReal (0.00223^2) < budget C := by
  by_contra! hl
  have hw := (hv.trans (cost_compare V D C hc h)).trans
    (add_le_add (mul_le_mul_of_nonneg_left hd.le (by positivity)) (mul_le_mul_of_nonneg_left hl (by positivity)))
  rw [← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hw
  norm_num at hw

variable {k : ℕ} {C : Type} {nE nM : ℕ} {D : CellLayerData k C nE nM}
    {X : Instance.InstanceData k C nE nM} {R : CellCalculus.CellCalculusEntry D}
    {T : TreeEntry D R} {Y : CellLayerEntries D R T} {N : CoerciveNumbers}
    {B : ReductionEntries k}

/-- At every admissible parameter, a profile with the specified zone unchanged must use a
correction with squared integral above (0.00223)^2. The condition on the
correction is essential. This is not a rejection of general profiles. -/
theorem cell_correction_floor (Q : Zone) (h : CellSystemCondition D X R T Y N B)
    {q : Fin k → ℝ} (hq : q ∈ D.cert.params) (p : ℝ → Space → ℝ)
    (hp : ∀ s, ContDiff ℝ ∞ (p s))
    (hk : 17 ≤ 2*Real.pi/D.cert.period q)
    (he : agrees Q (fun s => D.cert.profile q ((D.cert.period q)⁻¹*s)) (2*Real.pi/D.cert.period q))
    (hm : Measurable (Function.uncurry (SimilarityResidual
      (fun s => D.cert.profile q ((D.cert.period q)⁻¹*s))
      (fun s => p ((D.cert.period q)⁻¹*s)))))
    (hc : Measurable (Function.uncurry (correctionField D.cert q p))) :
    ENNReal.ofReal (0.00223^2) < budget (correctionField D.cert q p) := by
  have hP := h.shape_valueSets.period_pos q hq
  have hv := raw_period_floor Q hP hk he (fun s => p ((D.cert.period q)⁻¹*s))
    (fun s => hp _) hm
  exact correction_required (physicalResidual (D.cert.period q) (D.cert.profile q) p)
    (D.cert.defect q) (correctionField D.cert q p) hc
    (raw_floor D.cert q hP.ne' p) hv (residual_integral h hq)

end IndependentAudit.Tail.Mode
