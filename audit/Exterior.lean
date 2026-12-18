import Angular

/-! Exterior error of the explicit toroidal trial. Integrate the majorant
in three spatial dimensions. The error is the raw similarity residual. -/

noncomputable section
open MeasureTheory Set Metric Breakdown
open scoped ContDiff ENNReal
namespace IndependentAudit.Tail.Mode

def majorant (C R r : ℝ) := (Ioi R).indicator (fun t : ℝ => (C/t^3)^2) r

theorem majorant_integral {R : ℝ} (hr : 0 < R) (C : ℝ) :
    Integrable (fun x : Space => majorant C R ‖x‖) ∧
    (∫ x : Space, majorant C R ‖x‖) = volume.real (ball (0 : Space) 1)*C^2/R^3 := by
  let g := fun r : ℝ => (C/r^3)^2*r^2
  have hi : IntegrableOn g (Ioi R) := by
    have h := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) hr).const_mul (C^2)
    refine Integrable.congr h ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hmem
    have hpos : 0 < r := hr.trans hmem
    change C^2 * r^(-4 : ℝ) = (C/r^3)^2*r^2
    rw [Real.rpow_neg hpos.le]
    norm_num
    field_simp
  have hdim : Module.finrank ℝ Space - 1 = 2 := by simp
  have he : (fun r : ℝ => r^2 • majorant C R r) = (Ioi R).indicator g := by
    funext r
    by_cases h : R < r <;> simp [majorant, g, h, mul_comm]
  have hi' : Integrable ((Ioi R).indicator g) := (integrable_indicator_iff measurableSet_Ioi).mpr hi
  constructor
  · rw [integrable_fun_norm_addHaar volume (f := majorant C R), hdim, he]
    exact hi'.integrableOn
  · rw [integral_fun_norm_addHaar volume (majorant C R), hdim, he,
        setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right hr.le]
    unfold g
    rw [radial_majorant_integral C hr]
    simp only [smul_eq_mul, nsmul_eq_mul, finrank_euclideanSpace_fin]
    push_cast
    ring

theorem outside_ball {R C : ℝ} (hr : 0 < R) (G : Space → Space)
    (h : ∀ x : Space, R < ‖x‖ → ‖G x‖ ≤ C/‖x‖^3) :
    (∫⁻ x in {y : Space | R < ‖y‖}, ENNReal.ofReal (‖G x‖^2)) ≤
      ENNReal.ofReal (volume.real (ball (0 : Space) 1)*C^2/R^3) := by
  obtain ⟨hi,hv⟩ := majorant_integral hr C
  have hn : 0 ≤ᵐ[volume] (fun x : Space => majorant C R ‖x‖) := by
    filter_upwards with x
    exact indicator_nonneg (fun _ _ => sq_nonneg _) _
  rw [← hv, ofReal_integral_eq_lintegral_ofReal hi hn]
  refine le_trans ?_ (setLIntegral_le_lintegral {y : Space | R < ‖y‖} _)
  refine setLIntegral_mono' (measurableSet_lt measurable_const measurable_norm) ?_
  intro x hx
  apply ENNReal.ofReal_le_ofReal
  unfold majorant
  rw [indicator_of_mem (show ‖x‖ ∈ Ioi R from hx)]
  exact pow_le_pow_left₀ (norm_nonneg _) (h x hx) 2

theorem tail_budget {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {B M N : ℝ} (hb : ∀ t, |f t| ≤ B)
    (hM : ∀ t, |H f t| ≤ M) (hN : ∀ t, |deriv (H f) t| ≤ N)
    (s : ℝ) {R : ℝ} (hr : 0 < R) :
    (∫⁻ x in {y : Space | R < ‖y‖},
      ENNReal.ofReal (‖SimilarityResidual (trial f A) (fun _ _ => 0) s x‖^2)) ≤
      ENNReal.ofReal (volume.real (ball (0 : Space) 1)*(83*M+4*N+B^2*38)^2/R^3) :=
  outside_ball hr _ (fun x hx => trial_residual hf hb hM hN s x (hr.trans hx))

def wave (freq t : ℝ) := Real.cos (freq*t)

theorem wave_smooth (freq : ℝ) : ContDiff ℝ ∞ (wave freq) := by unfold wave; fun_prop

theorem wave_first (freq t : ℝ) :
    HasDerivAt (wave freq) (-Real.sin (freq*t)*freq) t := by
  unfold wave
  simpa only [mul_one] using (((hasDerivAt_id' t).const_mul freq).cos)

theorem wave_H (freq t : ℝ) :
    H (wave freq) t = 10*Real.cos (freq*t) - Real.sin (freq*t)*freq := by
  rw [H,(wave_first freq t).deriv,wave]
  ring

theorem wave_H_bound (freq t : ℝ) : |H (wave freq) t| ≤ 10+|freq| := by
  rw [wave_H]
  apply le_trans (abs_sub _ _)
  rw [abs_mul,abs_mul]
  norm_num
  exact add_le_add (mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _))
    (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _))

theorem wave_H_deriv_bound (freq t : ℝ) : |deriv (H (wave freq)) t| ≤ (10+|freq|)*|freq| := by
  have hd := (((hasDerivAt_id' t).const_mul freq).cos.const_mul 10).sub
    (((hasDerivAt_id' t).const_mul freq).sin.mul_const freq)
  rw [funext (wave_H freq)]
  erw [hd.deriv]
  simp only [mul_one]
  apply le_trans (abs_sub _ _)
  simp only [abs_mul,abs_neg,add_mul]
  rw [abs_of_pos (by norm_num : (0:ℝ)<10)]
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)) (by norm_num))
    (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)) (abs_nonneg _))

theorem oscillating_period {P : ℝ} (hp : 0 < P) (s : ℝ) (x : Space) :
    trial (wave (2*Real.pi/P)) A (s+P) x = trial (wave (2*Real.pi/P)) A s x := by
  have h (t : ℝ) : 2*Real.pi/P*(s+P-t) = 2*Real.pi/P*(s-t) + 2*Real.pi := by
    field_simp
    ring
  unfold trial field radial wave phase
  rw [h,Real.cos_add_two_pi]

theorem oscillating_nonzero (freq : ℝ) :
    trial (wave freq) A (Real.log 2) (unitVector 1) 2 = 1/1024 := by
  have h : ‖unitVector 1‖ = 1 := by simp [unitVector]
  unfold trial field radial wave phase
  rw [h]
  norm_num [nontrivial]

def cost (freq : ℝ) := 83*(10+|freq|)+4*((10+|freq|)*|freq|)+38

theorem explicit_budget (freq s : ℝ) {R : ℝ} (hr : 0 < R) :
    (∫⁻ x in {y : Space | R < ‖y‖},
      ENNReal.ofReal (‖SimilarityResidual (trial (wave freq) A) (fun _ _ => 0) s x‖^2)) ≤
      ENNReal.ofReal (volume.real (ball (0 : Space) 1)*(cost freq)^2/R^3) := by
  simpa [cost] using tail_budget (wave_smooth freq)
    (B := 1) (fun t => Real.abs_cos_le_one (freq*t)) (wave_H_bound freq) (wave_H_deriv_bound freq) s hr

/-- Integrate over one unit of normalized time. The result is uniform
in the mapping from normalized time to physical similarity time. -/
theorem period_budget (freq : ℝ) (time : ℝ → ℝ) {R : ℝ} (hr : 0 < R) :
    (∫⁻ σ in Icc (0:ℝ) 1, ∫⁻ x in {y : Space | R < ‖y‖},
      ENNReal.ofReal (‖SimilarityResidual (trial (wave freq) A) (fun _ _ => 0) (time σ) x‖^2)) ≤
      ENNReal.ofReal (volume.real (ball (0 : Space) 1)*(cost freq)^2/R^3) := by
  let c := ENNReal.ofReal (volume.real (ball (0 : Space) 1)*(cost freq)^2/R^3)
  have h : (∫⁻ _ in Icc (0:ℝ) 1, c) = c := by simp [Real.volume_Icc]
  exact le_trans (lintegral_mono (fun σ => explicit_budget freq (time σ) hr)) (le_of_eq h)

theorem transverse_axis : w (A (unitVector 1)) = 0 := by
  have h : z (unitVector 1) = 0 := by simp [z,unitVector, show (2:Fin 3) ≠ 1 by decide]
  rw [w_formula]
  unfold A poly
  rw [(components _ _).1,(components _ _).2.1,h]
  simp

theorem axis_transport : advectionAt A (unitVector 1) 2 = 0 := by
  change IndependentAudit.Plane.dir (A (unitVector 1)) (poly 18 19 1 1) (unitVector 1) 2 = 0
  rw [poly_dir,(components _ _).2.2,transverse_axis]
  simp

/-- The field on its own fails the zero-pressure similarity equation
at a specified point. This does not address another pressure choice. -/
theorem nonzero_error (freq : ℝ) :
    0 < SimilarityResidual (trial (wave freq) A) (fun _ _ => 0)
      (Real.log 2) (unitVector 1) 2 := by
  have hf := wave_smooth freq
  have h₀ := hf.differentiable (by simp)
  have h₁ : Differentiable ℝ (H (wave freq)) :=
    (h₀.const_mul 10).add ((contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp))
  have he : deriv (H (wave freq)) 0 = -freq^2 := by
    have hd := (((hasDerivAt_id' (0:ℝ)).const_mul freq).cos.const_mul 10).sub
      (((hasDerivAt_id' (0:ℝ)).const_mul freq).sin.mul_const freq)
    rw [funext (wave_H freq)]
    erw [hd.deriv]
    simp [pow_two]
  have hu : ‖unitVector 1‖ = 1 := by simp [unitVector]
  rw [actual_residual hf explicit_angular,linear_formula h₀ h₁ _ (sq_nonneg _),hu]
  norm_num [nontrivial,axis_transport,phase,he,wave_H]
  nlinarith [sq_nonneg freq]

end IndependentAudit.Tail.Mode

namespace IndependentAudit
#print axioms Tail.Mode.majorant_integral
#print axioms Tail.Mode.outside_ball
#print axioms Tail.Mode.tail_budget
#print axioms Tail.Mode.wave_smooth
#print axioms Tail.Mode.wave_first
#print axioms Tail.Mode.wave_H
#print axioms Tail.Mode.wave_H_bound
#print axioms Tail.Mode.wave_H_deriv_bound
#print axioms Tail.Mode.oscillating_period
#print axioms Tail.Mode.oscillating_nonzero
#print axioms Tail.Mode.explicit_budget
#print axioms Tail.Mode.period_budget
#print axioms Tail.Mode.transverse_axis
#print axioms Tail.Mode.axis_transport
#print axioms Tail.Mode.nonzero_error
end IndependentAudit
