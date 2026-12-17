import SimilarityObstruction.CorePressure

/-! Quantitative pressure-independent lower bound along the circle in
the plane x₁ = 0 at any radius where the analytic trial is unchanged
locally. The bound uses two times. It does not assert a volume lower bound. -/
noncomputable section
open Breakdown MeasureTheory
open scoped ContDiff Topology
namespace IndependentAudit.Tail.Mode

def path (R t : ℝ) : Space :=
  (R*Real.sin t) • unitVector 1 - (R*Real.cos t) • unitVector 2
def velocity (R t : ℝ) : Space :=
  (R*Real.cos t) • unitVector 1 + (R*Real.sin t) • unitVector 2

theorem path_deriv (R t : ℝ) : HasDerivAt (path R) (velocity R t) t := by
  have hd := (((Real.hasDerivAt_sin t).const_mul R).smul_const (unitVector 1)).sub
    (((Real.hasDerivAt_cos t).const_mul R).smul_const (unitVector 2))
  simp only [mul_neg,neg_smul,sub_neg_eq_add] at hd
  exact hd

theorem path_norm {R : ℝ} (hR : 0 < R) (t : ℝ) : ‖path R t‖ = R := by
  apply (sq_eq_sq₀ (norm_nonneg _) hR.le).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_three,path,unitVector]
  nlinarith only [congrArg (fun a => R^2 * a) (Real.sin_sq_add_cos_sq t)]

theorem speed_norm {R : ℝ} (hR : 0 < R) (t : ℝ) : ‖velocity R t‖ = R := by
  apply (sq_eq_sq₀ (norm_nonneg _) hR.le).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_three,velocity,unitVector]
  nlinarith only [congrArg (fun a => R^2 * a) (Real.sin_sq_add_cos_sq t)]

theorem meridian_mode (R t : ℝ) :
    A (path R t) = (R*Real.sin t)^18 • velocity R t := by
  have hw : w (path R t) = Complex.I * (↑(R*Real.sin t) : ℂ) := by
    rw [w_formula]
    simp [path,unitVector]
  have hz : z (path R t) = -(↑(R*Real.cos t) : ℂ) := by
    rw [z_formula]
    simp [path,unitVector]
  have hi : Complex.I^18 = -1 := by
    rw [show (18 : ℕ) = 2*9 by decide,pow_mul,Complex.I_sq]
    norm_num
  have hw' : w (path R t)^18 = -(↑((R*Real.sin t)^18) : ℂ) := by
    rw [hw,mul_pow,hi,neg_one_mul,Complex.ofReal_pow]
  unfold A poly
  rw [pow_succ (w (path R t)) 18,hw',hw,hz]
  simp only [L,V,add_apply,ContinuousLinearMap.smulRight_apply,
    Complex.imCLM_apply,Complex.reCLM_apply,one_mul,Complex.mul_re,Complex.mul_im,
    Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,velocity]
  module

theorem meridian_integral :
    (∫ t in (0:ℝ)..2*Real.pi, Real.sin t ^ 18) = 2*Real.pi*(12155/65536) := by
  have h (a b : ℝ) : IntervalIntegrable (fun t => Real.sin t ^ 18) volume a b :=
    (Real.continuous_sin.pow 18).intervalIntegrable _ _
  have he := intervalIntegral.integral_comp_add_right
    (fun t => Real.sin t ^ 18) (a := 0) (b := Real.pi) Real.pi
  simp only [zero_add,Real.sin_add_pi,Even.neg_pow (by decide : Even 18)] at he
  have hh : (∫ t in (0:ℝ)..Real.pi, Real.sin t ^ 18) = Real.pi*(12155/65536) := by
    rw [show (18 : ℕ) = 2*9 by decide,integral_sin_pow_even]
    norm_num [Finset.prod_range_succ]
  rw [two_mul,← intervalIntegral.integral_add_adjacent_intervals (h 0 Real.pi) (h _ _),← he,hh]
  ring

def amplitude (freq R : ℝ) :=
  ((83+39*R^2)*10 + 4*R^2*freq^2)/(1+R^2)^12

theorem shell_gap {freq : ℝ} (hf : freq ≠ 0) (R : ℝ) :
    linear (wave freq) (Real.log (1+R^2)) (R^2) -
    linear (wave freq) (Real.log (1+R^2)+Real.pi/freq) (R^2) = 2*amplitude freq R := by
  have hs := wave_smooth freq
  have h₀ := hs.differentiable (by simp)
  have h₁ : Differentiable ℝ (H (wave freq)) :=
    (h₀.const_mul 10).add ((contDiff_infty_iff_deriv.mp hs).2.differentiable (by simp))
  have hd (t : ℝ) : deriv (H (wave freq)) t =
      10*(-Real.sin (freq*t)*freq) - Real.cos (freq*t)*freq*freq := by
    have he := (((hasDerivAt_id' t).const_mul freq).cos.const_mul 10).sub
      (((hasDerivAt_id' t).const_mul freq).sin.mul_const freq)
    rw [funext (wave_H freq)]
    erw [he.deriv]
    simp
  rw [linear_formula h₀ h₁ _ (sq_nonneg _),linear_formula h₀ h₁ _ (sq_nonneg _),
    hd,hd,wave_H,wave_H]
  simp only [phase,sub_self,add_sub_cancel_left,mul_zero,mul_div_cancel₀ _ hf,
    Real.cos_zero,Real.cos_pi,Real.sin_zero,Real.sin_pi,amplitude]
  ring

theorem residual_pair {freq : ℝ} (hf : freq ≠ 0) (p : ℝ → Space → ℝ)
    (hp : ∀ s, ContDiff ℝ 1 (p s)) {R : ℝ} (x : Space) (hx : ‖x‖ = R) :
    let s := Real.log (1+R^2)
    let u := s + Real.pi/freq
    let W := trial (wave freq) A
    SimilarityResidual W p s x - SimilarityResidual W p u x =
      (2*amplitude freq R) • A x + gradientAt (p s - p u) x := by
  intro s u W
  have he (t : ℝ) : SimilarityResidual W p t x =
      linear (wave freq) t (‖x‖^2) • A x +
      radial (wave freq) t (‖x‖^2)^2 • advectionAt A x + gradientAt (p t) x := by
    rw [← actual_residual (wave_smooth freq) explicit_angular]
    have hzero : gradientAt (fun _ : Space => 0) x = 0 := by simp [gradientAt]
    unfold W SimilarityResidual
    dsimp only
    rw [hzero,add_zero]
  have hsub : gradientAt (p s - p u) x = gradientAt (p s) x - gradientAt (p u) x := by
    have hd (t : ℝ) := (hp t).differentiable (by simp) x
    simp only [gradientAt,fderiv_sub (hd s) (hd u),sub_apply,sub_smul,Finset.sum_sub_distrib]
  rw [he,he,hsub,hx]
  unfold u s
  rw [radial_opposite hf,neg_sq,← shell_gap hf,sub_smul]
  abel

theorem loop_bound {q : Space → ℝ} (hq : ContDiff ℝ 1 q)
    {R : ℝ} (hr : 0 < R) (C B : ℝ)
    (h : ∀ t, ‖C • A (path R t) + gradientAt q (path R t)‖ ≤ B) :
    C*R^19*(12155/65536) ≤ B := by
  let g := q ∘ path R
  have hg : ContDiff ℝ 1 g := hq.comp (by unfold path; fun_prop)
  have hd (t : ℝ) : deriv g t = inner ℝ (gradientAt q (path R t)) (velocity R t) := by
    rw [gradient_pair]
    exact (((hq.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t (path_deriv R t)).deriv
  have hper : g (2*Real.pi) = g 0 := by simp [g,path]
  have hder := (hg.continuous_deriv le_rfl).intervalIntegrable (μ := volume) 0 (2*Real.pi)
  have hzero : (∫ t in (0:ℝ)..2*Real.pi, deriv g t) = 0 := by
    rw [intervalIntegral.integral_deriv_eq_sub (fun t _ => hg.differentiable (by simp) t)
      hder,hper,sub_self]
  have hf (t : ℝ) : C*R^20 * (Real.sin t)^18 + deriv g t ≤ B * R := by
    have hv := (real_inner_le_norm (C • A (path R t) + gradientAt q (path R t)) (velocity R t)).trans
      (mul_le_mul_of_nonneg_right (h t) (norm_nonneg _))
    rw [inner_add_left,meridian_mode,real_inner_smul_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,speed_norm hr,← hd] at hv
    rw [show C*R^20 * (Real.sin t)^18 = C*((R*Real.sin t)^18*R^2) by ring]
    exact hv
  have hsin := ((Real.continuous_sin.pow 18).const_mul (C*R^20)).intervalIntegrable
    (μ := volume) 0 (2*Real.pi)
  have hi := intervalIntegral.integral_mono_on (by positivity : (0:ℝ) ≤ 2*Real.pi)
    (hsin.add hder) (intervalIntegrable_const (c := B * R)) (fun t _ => hf t)
  rw [intervalIntegral.integral_add hsin hder,intervalIntegral.integral_const_mul] at hi
  simp only [Pi.pow_apply] at hi
  rw [meridian_integral,hzero,add_zero,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hi
  apply le_of_mul_le_mul_left _ (show 0 < 2*Real.pi*R by positivity)
  linarith only [hi]

def lower (freq R : ℝ) := amplitude freq R * R^19 * (12155/65536)

/-- A uniform bound on both phases must at least reach this threshold.
No radial assumption is made on the pressure or on its time dependence. -/
theorem meridian_floor {freq R B : ℝ} (hf : freq ≠ 0) (hr : 0 < R)
    (W : ℝ → Space → Space)
    (he : ∀ t s, W s =ᶠ[𝓝 (path R t)] trial (wave freq) A s)
    (p : ℝ → Space → ℝ) (hp : ∀ s, ContDiff ℝ 1 (p s))
    (h : ∀ t, let s := Real.log (1+R^2)
              ‖SimilarityResidual W p s (path R t)‖ ≤ B ∧
              ‖SimilarityResidual W p (s+Real.pi/freq) (path R t)‖ ≤ B) :
    lower freq R ≤ B := by
  let s := Real.log (1+R^2)
  let u := s + Real.pi/freq
  have heq (t v : ℝ) :
      SimilarityResidual W p v (path R t) =
      SimilarityResidual (trial (wave freq) A) p v (path R t) := by
    have hv := he t v
    have ht : (fun a => W a (path R t)) = (fun a => trial (wave freq) A a (path R t)) :=
      funext fun a => (he t a).eq_of_nhds
    unfold SimilarityResidual advectionAt sumSecondPartialsAt
    simp only [ht,hv.eq_of_nhds,hv.fderiv_eq,(hv.iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds]
  have hpair (t : ℝ) :
      ‖(2*amplitude freq R) • A (path R t) + gradientAt (p s - p u) (path R t)‖ ≤ B+B := by
    have e := residual_pair hf p hp (path R t) (path_norm hr t)
    change SimilarityResidual _ _ s _ - SimilarityResidual _ _ u _ = _ at e
    rw [← e,← heq t s,← heq t u]
    exact (norm_sub_le _ _).trans (add_le_add (h t).1 (h t).2)
  have hv := loop_bound ((hp s).sub (hp u)) hr _ _ hpair
  unfold lower
  linarith only [hv]

theorem benchmark : (17:ℝ)/5 < lower (2*Real.pi/0.36) (5/2) := by
  have hpi : (31:ℝ)/10 < Real.pi := by linarith [Real.pi_gt_three,Real.pi_gt_d2]
  unfold lower amplitude
  norm_num
  nlinarith [sq_nonneg (Real.pi-31/10)]

end IndependentAudit.Tail.Mode
