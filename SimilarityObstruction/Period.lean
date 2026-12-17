import SimilarityObstruction.Bulk
import Breakdown.Cert.Statement

/-! Use the normalized period integral in the original statement.
No approximation to the integral by a grid is used. -/
noncomputable section
open Breakdown MeasureTheory Set
open scoped ContDiff ENNReal
namespace IndependentAudit.Tail.Mode

theorem shift_quarter (f : ℝ → ℝ≥0∞) (a : ℝ) :
    (∫⁻ s in Ioc (0:ℝ) (1/4), f (s+a)) = ∫⁻ s in Ioc a (a+1/4), f s := by
  rw [← lintegral_indicator measurableSet_Ioc,← lintegral_indicator measurableSet_Ioc,
      ← lintegral_add_right_eq_self ((Ioc a (a+1/4)).indicator f) a]
  apply lintegral_congr
  intro s
  have he : s+a ∈ Ioc a (a+1/4) ↔ s ∈ Ioc (0:ℝ) (1/4) := by
    simp only [mem_Ioc]
    constructor <;> intro h <;> constructor <;> linarith
  by_cases h : s ∈ Ioc (0:ℝ) (1/4)
  · rw [indicator_of_mem h,indicator_of_mem (he.mpr h)]
  · rw [indicator_of_notMem h,indicator_of_notMem (mt he.mp h)]

theorem quarter_bound (f : ℝ → ℝ≥0∞) (hm : Measurable f)
    (h : ∀ t, ENNReal.ofReal 0.0000288 ≤
      (f t + f (t+1/2)) + (f (t+1/4)+f (t+3/4))) :
    ENNReal.ofReal 0.0000072 ≤ ∫⁻ s in Icc (0:ℝ) 1, f s := by
  have hp (a : ℝ) : Measurable (fun s => f (s+a)) :=
    hm.comp (measurable_id.add_const a)
  have hv : (∫⁻ _ in Ioc (0:ℝ) (1/4), ENNReal.ofReal 0.0000288) =
      ENNReal.ofReal 0.0000072 := by
    rw [setLIntegral_const,Real.volume_Ioc,sub_zero,← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hsum (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
      (∫⁻ s in Ioc a b, f s) + (∫⁻ s in Ioc b c, f s) = ∫⁻ s in Ioc a c, f s := by
    rw [← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
      Ioc_union_Ioc_eq_Ioc hab hbc]
  rw [← hv]
  refine le_trans (lintegral_mono (μ := volume.restrict (Ioc (0:ℝ) (1/4))) h) ?_
  erw [lintegral_add_left (hm.add (hp (1/2)))]
  simp only [Pi.add_apply]
  rw [lintegral_add_left hm,lintegral_add_left (hp (1/4)),shift_quarter,shift_quarter,
    shift_quarter,add_add_add_comm]
  norm_num
  rw [hsum _ _ _ (by norm_num) (by norm_num),hsum _ _ _ (by norm_num) (by norm_num),
    hsum _ _ _ (by norm_num) (by norm_num)]
  exact lintegral_mono' (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) le_rfl

theorem measured_cost (F : ℝ → Space → Space) (hm : Measurable (Function.uncurry F)) :
    (∀ s, Measurable (F s)) ∧ Measurable (spaceCost F) := by
  have hm' (s : ℝ) : Measurable (F s) := by
    have hmap : Measurable (fun y : Space => (s,y)) := measurable_const.prodMk measurable_id
    have h := hm.comp hmap
    exact h
  have hg : Measurable (spaceCost F) :=
    Measurable.lintegral_prod_right (f := fun t y => ENNReal.ofReal (‖F t y‖^2))
      ((hm.norm.pow_const 2).ennreal_ofReal)
  exact ⟨hm',hg⟩

/-- All spatially smooth pressures, arbitrary changes away from the chosen zone,
and all positive periods with angular frequency at least 17. -/
theorem raw_period_floor (Q : Zone) {P : ℝ} (hP : 0 < P) (hk : 17 ≤ 2*Real.pi/P)
    {W : ℝ → Space → Space} (he : agrees Q W (2*Real.pi/P))
    (p : ℝ → Space → ℝ) (hp : ∀ t, ContDiff ℝ ∞ (p t))
    (hm : Measurable (Function.uncurry (SimilarityResidual W p))) :
    ENNReal.ofReal 0.0000072 ≤
      periodLIntegral (fun σ y => ‖SimilarityResidual W p (P*σ) y‖^2) := by
  let F := SimilarityResidual W p
  obtain ⟨hm',hg⟩ := measured_cost F hm
  have hmap : Measurable (fun t : ℝ => P*t) := measurable_const.mul measurable_id
  apply quarter_bound (fun t => spaceCost F (P*t)) (hg.comp hmap)
  intro t
  have h := spatial_four Q hk he p hp hm' (P*t)
  have ha : Real.pi/(2*Real.pi/P) = P/2 := by field_simp
  have hb : Real.pi/(2*(2*Real.pi/P)) = P/4 := by field_simp; norm_num
  dsimp only at h
  rw [ha,hb,show P*t+P/4+P/2 = P*(t+3/4) by ring,
    show P*t+P/2 = P*(t+1/2) by ring, show P*t+P/4 = P*(t+1/4) by ring] at h
  exact h

end IndependentAudit.Tail.Mode
