import SimilarityObstruction.Projection

/-! A positive-volume lower bound for every phase. Four time samples a
quarter-period apart are used in each inequality. The velocity need only
agree on the specified open ball or shell. -/
noncomputable section
open Breakdown Metric MeasureTheory
open scoped ContDiff ENNReal
namespace IndependentAudit.Tail.Mode

def center : Space := (2:ℝ) • unitVector 1 + (1/2:ℝ) • unitVector 2
def farCenter : Space := (70:ℝ) • unitVector 1 + (16:ℝ) • unitVector 2
def patchBall : Zone → Set Space
  | .core => ball center (1/10)
  | .shell => ball farCenter 6
def strength : Zone → ℝ
  | .core => 0.06
  | .shell => 0.00013
def base (Q : Zone) := (patchBall Q).indicator (fun _ => 2*(strength Q)^2)

theorem patch_ranges {x : Space} (h : x ∈ patchBall .core) :
    3 ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ 5 ∧ 1.9 ≤ ‖w x‖ ∧ 0.4 ≤ ‖z x‖ := by
  have ne02 : (0:Fin 3) ≠ 2 := by decide
  have ne12 : (1:Fin 3) ≠ 2 := by decide
  have ne21 : (2:Fin 3) ≠ 1 := by decide
  have hc : ‖center‖^2 = 17/4 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [Fin.sum_univ_three,center,unitVector,ne02,ne12,ne21]
  have h₀ : ‖center‖ ≤ 2.1 := by nlinarith [norm_nonneg center]
  have hd : ‖center-x‖ < 1/10 := by
    rw [← dist_eq_norm,dist_comm]
    exact h
  have hw : ‖w center‖ = 2 := by
    rw [w_formula]
    norm_num [center,unitVector,ne02,ne12,ne21]
  have hz : ‖z center‖ = 1/2 := by
    rw [z_formula]
    norm_num [center,unitVector,ne02,ne12,ne21]
  have ha := (w_bound (center-x)).trans hd.le
  have hb := (z_bound (center-x)).trans hd.le
  rw [map_sub] at ha hb
  have hwx : 1.9 ≤ ‖w x‖ := by linarith [norm_sub_norm_le (w center) (w x)]
  have hzx : 0.4 ≤ ‖z x‖ := by linarith [norm_sub_norm_le (z center) (z x)]
  have hlo := hwx.trans (w_bound x)
  have hhi : ‖x‖ ≤ 2.2 := by linarith [norm_sub_norm_le center x,norm_sub_rev x center,norm_sub_norm_le x center]
  exact ⟨by nlinarith,by nlinarith,hwx,hzx⟩

theorem patch_size {x : Space} (h : x ∈ patchBall .core) {k : ℝ} (hk : 17 ≤ k) :
    0.06 ≤ alpha k (‖x‖^2) * ‖A x‖ := by
  obtain ⟨hl,hu,hw,hz⟩ := patch_ranges h
  have ha : 0.4 * 1.9^18 ≤ ‖A x‖ := by
    apply le_trans (mul_le_mul hz (pow_le_pow_left₀ (by norm_num) hw 18)
      (by norm_num) (norm_nonneg _))
    rw [← norm_pow,← norm_mul]
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    unfold A poly
    rw [one_mul,one_mul,combined_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hx : 4*3*17^2/6^12 ≤ alpha k (‖x‖^2) := by
    unfold alpha
    apply div_le_div₀ (by positivity) _ (by positivity)
      (pow_le_pow_left₀ (by positivity) (show 1+‖x‖^2 ≤ 6 by linarith) 12)
    apply le_add_of_nonneg_of_le (by positivity)
    exact mul_le_mul (show 4*3 ≤ 4*‖x‖^2 by linarith) (pow_le_pow_left₀ (by norm_num) hk 2)
      (by norm_num) (by positivity)
  exact le_trans (by norm_num : (0.06:ℝ) ≤ (4*3*17^2/6^12)*(0.4*1.9^18))
    (mul_le_mul hx ha (by norm_num) (by unfold alpha; positivity))

theorem shell_ranges {x : Space} (h : x ∈ patchBall .shell) :
    65 ≤ ‖x‖ ∧ ‖x‖ ≤ 78 ∧ 0.94*‖x‖ ≤ ‖w x‖ ∧ 10 ≤ ‖z x‖ := by
  have ne02 : (0:Fin 3) ≠ 2 := by decide
  have ne12 : (1:Fin 3) ≠ 2 := by decide
  have ne21 : (2:Fin 3) ≠ 1 := by decide
  have hc : ‖farCenter‖^2 = 5156 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [Fin.sum_univ_three,farCenter,unitVector,ne02,ne12,ne21]
  have hd : ‖farCenter-x‖ < 6 := by
    rw [← dist_eq_norm,dist_comm]
    exact h
  have hz : ‖z farCenter‖ = 16 := by
    rw [z_formula]
    norm_num [farCenter,unitVector,ne02,ne12,ne21]
  have hb := (z_bound (farCenter-x)).trans hd.le
  rw [map_sub] at hb
  have h₀ : 71 ≤ ‖farCenter‖ := by nlinarith [norm_nonneg farCenter]
  have h₁ : ‖farCenter‖ ≤ 72 := by nlinarith [norm_nonneg farCenter]
  have hlo : 65 ≤ ‖x‖ := by linarith [norm_sub_norm_le farCenter x]
  have hhi : ‖x‖ ≤ 78 := by linarith [norm_sub_rev x farCenter,norm_sub_norm_le x farCenter]
  have hzx : 10 ≤ ‖z x‖ := by linarith [norm_sub_norm_le (z farCenter) (z x)]
  have hzu : ‖z x‖ ≤ 22 := by
    linarith [norm_sub_norm_le (z x) (z farCenter), norm_sub_rev (z x) (z farCenter)]
  refine ⟨hlo,hhi,?_,hzx⟩
  rw [← sq_le_sq₀ (by positivity) (norm_nonneg _)]
  nlinarith only [split_sq x,pow_le_pow_left₀ (by norm_num) hlo 2,
    pow_le_pow_left₀ (norm_nonneg _) hzu 2]

theorem shell_size {x : Space} (h : x ∈ patchBall .shell) {k : ℝ} (hk : 17 ≤ k) :
    0.00013 ≤ alpha k (‖x‖^2) * ‖A x‖ := by
  obtain ⟨hl,hu,hw,hz⟩ := shell_ranges h
  have hr : 0 < ‖x‖ := by linarith
  have ha : 10 * (0.94*‖x‖)^18 ≤ ‖A x‖ := by
    apply le_trans (mul_le_mul hz (pow_le_pow_left₀ (by positivity) hw 18)
      (by positivity) (norm_nonneg _))
    rw [← norm_pow,← norm_mul,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    unfold A poly
    rw [one_mul,one_mul,combined_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hα : 1546*‖x‖^2/(1.001*‖x‖^2)^12 ≤ alpha k (‖x‖^2) := by
    unfold alpha
    apply div_le_div₀ (by positivity) _ (by positivity)
      (pow_le_pow_left₀ (by positivity) (show 1+‖x‖^2 ≤ 1.001*‖x‖^2 by nlinarith) 12)
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hk 2)
      (sq_nonneg ‖x‖)]
  apply le_trans _ (mul_le_mul hα ha (by positivity) (by unfold alpha; positivity))
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have hc : (0.00013:ℝ)*1.001^12*‖x‖^4 ≤ 1546*10*0.94^18 := by
    apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 4)
      (by norm_num : (0:ℝ) ≤ 0.00013*1.001^12))
    norm_num
  linarith only [mul_le_mul_of_nonneg_right hc (pow_nonneg (norm_nonneg x) 20)]

variable (Q : Zone)

theorem zone_data {x : Space} (h : x ∈ patchBall Q) {k : ℝ} (hk : 17 ≤ k) :
    cutoff Q (‖x‖^2) = 1 ∧ strength Q ≤ alpha k (‖x‖^2) * ‖A x‖ := by
  cases Q
  · refine ⟨(cutoff .core).one_of_mem_closedBall ?_,patch_size h hk⟩
    rw [mem_closedBall,Real.dist_eq]
    change |‖x‖^2-0| ≤ 5
    rw [sub_zero,abs_of_nonneg (sq_nonneg _)]
    exact (patch_ranges h).2.1
  · refine ⟨(cutoff .shell).one_of_mem_closedBall ?_,shell_size h hk⟩
    rw [mem_closedBall,Real.dist_eq]
    change |‖x‖^2-5150| ≤ 1000
    obtain ⟨hl,hu,_⟩ := shell_ranges h
    rw [abs_le]
    constructor <;> nlinarith

theorem test_lower {k : ℝ} (hk : 17 ≤ k) (t : ℝ) (x : Space) :
    base Q x ≤ 2*‖test Q k t x‖^2 + 2*‖test Q k (t+Real.pi/(2*k)) x‖^2 := by
  unfold base
  by_cases h : x ∈ patchBall Q
  · rw [Set.indicator_of_mem h]
    obtain ⟨hc,ha⟩ := zone_data Q h hk
    simp only [test,field,hc,one_mul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    have hs := signal_square (show k ≠ 0 by linarith) t (‖x‖^2)
    have hv := pow_le_pow_left₀ (by cases Q <;> norm_num [strength] : 0 ≤ strength Q) ha 2
    rw [mul_pow] at hv
    nlinarith only [hv,congrArg (fun v => v*‖A x‖^2) hs,
      mul_nonneg (sq_nonneg (beta k (‖x‖^2))) (sq_nonneg ‖A x‖)]
  · rw [Set.indicator_of_notMem h]
    positivity

theorem base_int : Integrable (base Q) := by
  cases Q <;> unfold base <;> simp only [patchBall] <;>
    rw [integrable_indicator_iff measurableSet_ball] <;>
    exact integrableOn_const measure_ball_lt_top.ne

theorem base_large : 0.0000288 ≤ ∫ x, base Q x := by
  cases Q <;> unfold base <;> simp only [patchBall,strength] <;>
    rw [integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,
      Measure.real,EuclideanSpace.volume_ball_fin_three] <;>
    simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/10),
      ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 6),
      ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ Real.pi*4/3)] <;>
    linarith [Real.pi_gt_three]

theorem signed_bound {f : Space → ℝ} (hi : Integrable f) :
    ENNReal.ofReal (∫ x, f x) ≤ ∫⁻ x, ENNReal.ofReal (f x) := by
  have h : 0 ≤ᵐ[volume] (fun x => max (f x) 0) := Filter.Eventually.of_forall fun _ => le_max_right _ _
  apply le_trans (ENNReal.ofReal_le_ofReal (integral_mono hi hi.pos_part (fun _ => le_max_left _ _)))
  rw [ofReal_integral_eq_lintegral_ofReal hi.pos_part h]
  simp

def spaceCost (F : ℝ → Space → Space) (t : ℝ) :=
  ∫⁻ x, ENNReal.ofReal (‖F t x‖^2)

theorem spatial_four {k : ℝ} (hk : 17 ≤ k) {W : ℝ → Space → Space} (he : agrees Q W k)
    (p : ℝ → Space → ℝ) (hp : ∀ t, ContDiff ℝ ∞ (p t))
    (hm : ∀ t, Measurable (SimilarityResidual W p t)) (t : ℝ) :
    let F := SimilarityResidual W p
    let u := t + Real.pi/(2*k)
    ENNReal.ofReal 0.0000288 ≤ (spaceCost F t + spaceCost F (t+Real.pi/k)) +
      (spaceCost F u + spaceCost F (u+Real.pi/k)) := by
  intro F u
  let g := fun x => base Q x + 2*cross Q k t p x + 2*cross Q k u p x
  have hi (s : ℝ) : Integrable (fun x => 2*cross Q k s p x) :=
    (pressure_integrable Q k s ((hp s).sub (hp _))).const_mul 2
  have hg : Integrable g := ((base_int Q).add (hi t)).add (hi u)
  have hz (s : ℝ) : (∫ x, 2*cross Q k s p x) = 0 := by
    have hv : (∫ x, cross Q k s p x) = 0 := test_pressure Q k s ((hp s).sub (hp _))
    rw [integral_const_mul,hv,mul_zero]
  have hlarge : 0.0000288 ≤ ∫ x, g x := by
    unfold g
    erw [integral_add ((base_int Q).add (hi t)) (hi u),integral_add (base_int Q) (hi t),hz,hz,add_zero,add_zero]
    exact base_large Q
  refine le_trans ((ENNReal.ofReal_le_ofReal hlarge).trans (signed_bound hg)) ?_
  have hm' (s : ℝ) : Measurable (fun x => ENNReal.ofReal (‖F s x‖^2)) :=
    ((hm s).norm.pow_const _).ennreal_ofReal
  unfold spaceCost
  erw [← lintegral_add_left (hm' t),← lintegral_add_left (hm' u),
      ← lintegral_add_left ((hm' t).add (hm' (t+Real.pi/k)))]
  apply lintegral_mono
  intro x
  simp only [Pi.add_apply]
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ← ENNReal.ofReal_add (add_nonneg (sq_nonneg _) (sq_nonneg _)) (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  have hn : k ≠ 0 := by linarith
  have hb : base Q x ≤ 2*‖test Q k t x‖^2 + 2*‖test Q k u x‖^2 := test_lower Q hk t x
  unfold g F
  linarith only [hb,pair_test Q hn he p hp t x,pair_test Q hn he p hp u x]

end IndependentAudit.Tail.Mode
