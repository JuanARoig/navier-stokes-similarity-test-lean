import Breakdown.CertCell.StatementDefs

/-! Necessary numerical conditions, derived from the unmodified cell-system
hypothesis at ad53419de079eb8f95f60313473374624a348546. No input arrays or
existence of such data are assumed globally. All decimal fractions are exact. -/

noncomputable section
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CellLayerSystem
open Breakdown.CellCert.GivenFields (heightRatio chartT)

namespace IndependentAudit

variable {k : ℕ} {C : Type} {nE nM : ℕ} {D : CellLayerData k C nE nM}
  {X : Instance.InstanceData k C nE nM} {R : CellCalculus.CellCalculusEntry D}
  {T : TreeEntry D R} {Y : CellLayerEntries D R T} {N : CoerciveNumbers}
  {B : ReductionEntries k}

theorem origin_mem (h : CellSystemCondition D X R T Y N B) :
    (0 : Fin k → ℝ) ∈ D.cert.params := by
  constructor
  · intro i hi
    simpa using h.certificate.radius_nonneg i hi
  · simpa using sq_nonneg D.cert.stiffRadius

theorem exact_weight (h : CellSystemCondition D X R T Y N B) : D.cert.weight = 39 / 50 := by
  rw [← h.shape_valueSets.weight_const (0 : Space), h.cell.weightFn_eq]

theorem enclosure_nonneg (h : CellSystemCondition D X R T Y N B) :
    0 ≤ N.epsSup ∧ 0 ≤ N.epsGradSup ∧ 0 ≤ N.ratio ∧ 0 < (D.pieces 0).cμ := by
  have z := origin_mem h
  have e := h.enclosure_numbers 0 z
  have w := h.cell.instance_entry.weights
  refine ⟨le_trans ?_ (e.eps_sum_le 0), le_trans ?_ (e.eps_grad_sum_le 0), e.ratio_nonneg, ?_⟩
  · apply Finset.sum_nonneg
    intro i _
    rw [w.pieces_eq 0 z]
    change 0 ≤ (X.weights.eps i).weight.eval X.weights.chart 0
    have hp := (w.values.eps_nonneg i 0 0 le_rfl zero_le_one le_rfl zero_le_one).1
    simpa [Instance.ChartScalar.eval, chartT, heightRatio] using hp
  · exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  · rw [w.pieces_eq 0 z]
    exact w.values.cμ_pos

/-- The three lower bounds of (B.22) with the multiplier errors dropped. -/
theorem lower_constants (h : CellSystemCondition D X R T Y N B) :
    50 / 3 ≤ D.cert.coerciveL2 ∧ 81.6498 < D.cert.rowBound ∧
    129.099 < D.cert.coercivePin := by
  have hc := h.cell.coercivity_eq
  obtain ⟨he, hg, hr, hm⟩ := enclosure_nonneg h
  refine ⟨le_trans ?_ h.coerciveL2_ge, ?_, lt_of_lt_of_le ?_ h.coercivePin_ge⟩
  · rw [hc, le_div_iff₀ (by positivity : (0:ℝ) < Real.sqrt (3/50))]
    have ha : 1 ≤ 1 + N.epsSup + N.epsGradSup / Real.sqrt D.cert.weight :=
      le_trans (le_add_of_nonneg_right he)
        (le_add_of_nonneg_right (div_nonneg hg (Real.sqrt_nonneg _)))
    have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) ha 2
    have hsq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/50)
    apply Real.le_sqrt_of_sq_le
    nlinarith only [hs, hsq, div_nonneg hr hm.le]
  · have ha := h.cell.instance_entry.rows.rowBound_ge
    rw [hc, h.cell.rowWeightMax_eq] at ha
    norm_num at ha
    nlinarith only [ha, h.certificate.rowBound_nonneg]
  · rw [hc, h.cell.pinWeight_eq]
    apply Real.lt_sqrt_of_sq_lt
    norm_num

theorem factor_bounds : 0.30017 < supBoundFactor (39 / 50) ∧
    supBoundFactor (39 / 50) < 0.30018 := by
  unfold supBoundFactor
  have hw : 0.88317 < Real.sqrt (39 / 50) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hu : Real.sqrt (39 / 50) < 0.88318 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  have hlo := mul_lt_mul_of_pos_right Real.pi_gt_d4 (by norm_num : (0:ℝ) < 0.88317)
  have hup := mul_lt_mul_of_pos_right Real.pi_lt_d4 (by norm_num : (0:ℝ) < 0.88318)
  have pi0 := Real.pi_pos
  have H := Real.sq_sqrt (by positivity :
    0 ≤ 2 * Real.pi * (2 * Real.sqrt (39 / 50)))
  have hp : 0 < Real.sqrt (2 * Real.pi * (2 * Real.sqrt (39 / 50))) := by positivity
  constructor
  · rw [lt_div_iff₀ hp]
    nlinarith only [H, hp, hup, mul_lt_mul_of_pos_left hu pi0]
  · rw [div_lt_iff₀ hp]
    nlinarith only [H, hp, hlo, mul_lt_mul_of_pos_left hw pi0]

/-- The same transfer error consumes part of the contraction margin. -/
theorem joint_budget (h : CellSystemCondition D X R T Y N B) :
    98.3164 < D.cert.coerciveTotal ∧
    98.3164 * (D.cert.gapSize + 0.60034 * D.cert.supBound) < 1 := by
  obtain ⟨hl, hr, _⟩ := lower_constants h
  have c := h.certificate
  have hs : 98.3164 < D.cert.coerciveL2 + D.cert.rowBound := by linarith
  have hloss : 0 ≤ D.cert.transferLoss :=
    mul_nonneg (add_nonneg c.coerciveL2_nonneg c.rowBound_nonneg) c.gapSize_nonneg
  have ha := c.coerciveTotal_ge
  have ht := c.coerciveTotal_pos
  have hs' : 98.3164 < D.cert.coerciveTotal := by
    nlinarith only [hs, ha, mul_nonneg hloss ht.le]
  have hm := c.supBound_pos
  have hf := c.small_first
  rw [exact_weight h] at hf
  have hb := mul_lt_mul_of_pos_right factor_bounds.1 hm
  have hp := mul_lt_mul_of_pos_left hb ht
  have ht' : D.cert.coerciveTotal * (0.60034 * D.cert.supBound) < 1 := by
    linarith only [hp, hf]
  have hw : 0 < 0.60034 * D.cert.supBound := by positivity
  have h1 := mul_le_mul_of_nonneg_right ha hw.le
  have h2 := mul_lt_mul_of_pos_left ht' (sub_pos.mpr c.transfer_lt)
  have h3 := mul_lt_mul_of_pos_right hs (add_pos_of_nonneg_of_pos c.gapSize_nonneg hw)
  unfold ExtendedCertificateData.transferLoss at h1 h2
  exact ⟨hs', by linarith only [h1, h2, h3]⟩

theorem size_limits (h : CellSystemCondition D X R T Y N B) :
    D.cert.supBound < 0.016943 ∧ D.cert.sizeBound < 0.007482 := by
  have c := h.certificate
  have hm := c.supBound_pos
  have hx : D.cert.supBound < 0.016943 := by
    linarith only [(joint_budget h).2, c.gapSize_nonneg]
  have hp := (h.shape_valueSets.period_pos 0 (origin_mem h)).trans_le (c.period_le 0 (origin_mem h))
  have hb := (add_nonneg c.modelFormBound_nonneg c.formShift_nonneg).trans c.formBound_ge
  have ht := c.twist_pos
  have hl := c.coerciveTotal_pos
  have ha := c.actuatorBound_nonneg
  have hw := c.multiplierWeight_pos
  have hs := c.small_second
  rw [exact_weight h] at hs
  have hv : (1:ℝ) / (39/50) ≤
      (1 / (39/50) + 2 * (D.cert.periodMax / D.cert.twist) * D.cert.formBound)
      + 2 * (D.cert.periodMax / D.cert.twist) * (D.cert.actuatorBound / D.cert.multiplierWeight)
      + 2 * (D.cert.periodMax / D.cert.twist) / D.cert.coerciveTotal :=
    le_trans (le_trans (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_right (by positivity))) (le_add_of_nonneg_right (by positivity))
  have hs' := (mul_le_mul_of_nonneg_left hv
    (by positivity : 0 ≤ 4 * D.cert.sizeBound ^ 2)).trans hs
  exact ⟨hx, by nlinarith only [hx, hm, hs']⟩

/-- Joint residual test, valid for EVERY admissible parameter, including zero. -/
theorem residual_budget (h : CellSystemCondition D X R T Y N B)
    {q : Fin k → ℝ} (hq : q ∈ D.cert.params) :
    50 / 3 * D.cert.defectBound q + D.cert.defectRowBound q +
      129.099 * vecNorm (D.cert.targetGap q) < 0.007482 := by
  have c := h.certificate
  obtain ⟨hl, _, hp⟩ := lower_constants h
  have he := mul_le_mul_of_nonneg_right hl (c.defect_nonneg q hq).1
  have hg := mul_le_mul_of_nonneg_right hp.le (show 0 ≤ vecNorm (D.cert.targetGap q)
    from Real.sqrt_nonneg _)
  have hloss : 0 ≤ D.cert.transferLoss :=
    mul_nonneg (add_nonneg c.coerciveL2_nonneg c.rowBound_nonneg) c.gapSize_nonneg
  have hx := mul_nonneg hloss c.sizeBound_nonneg
  linarith only [c.size q hq, (size_limits h).2, he, hg, hx]

theorem residual_limits (h : CellSystemCondition D X R T Y N B)
    {q : Fin k → ℝ} (hq : q ∈ D.cert.params) :
    D.cert.defectBound q < 0.00044892 ∧ vecNorm (D.cert.targetGap q) < 0.00005796 := by
  obtain ⟨ha, hb⟩ := h.certificate.defect_nonneg q hq
  have hg : 0 ≤ vecNorm (D.cert.targetGap q) := Real.sqrt_nonneg _
  constructor <;> linarith only [residual_budget h hq, ha, hb, hg]

/-- The bound on the actual integrated residual cannot be met by assigning
a small number to defectBound unless the underlying field passes the test. -/
theorem residual_integral (h : CellSystemCondition D X R T Y N B)
    {q : Fin k → ℝ} (hq : q ∈ D.cert.params) :
    periodLIntegral (fun σ y => ‖D.cert.defect q σ y‖ ^ 2) <
      ENNReal.ofReal (0.00044892 ^ 2) := by
  apply lt_of_le_of_lt (h.certificate.defect_l2 q hq)
  exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr
    (pow_lt_pow_left₀ (residual_limits h hq).1 (h.certificate.defect_nonneg q hq).1 (by decide))

#print axioms origin_mem
#print axioms exact_weight
#print axioms enclosure_nonneg
#print axioms lower_constants
#print axioms factor_bounds
#print axioms joint_budget
#print axioms size_limits
#print axioms residual_budget
#print axioms residual_limits
#print axioms residual_integral

end IndependentAudit
