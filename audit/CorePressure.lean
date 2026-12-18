import Exterior

/-! Compare the pressure at two opposite phases. The nonlinear transport
then cancels and a tangential gradient must vanish on the entire ball.
The conclusion concerns exact solutions, without any small-defect claim. -/
noncomputable section
open Breakdown Metric Set
open scoped ContDiff Topology
namespace IndependentAudit.Tail.Mode

theorem gradient_pair (p : Space → ℝ) (x y : Space) :
    inner ℝ (gradientAt p x) y = fderiv ℝ p x y := by
  have he := congrArg (fun v => fderiv ℝ p x v)
    ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr y)
  simpa [gradientAt, sum_inner, inner_smul_left, unitVector, EuclideanSpace.inner_single_left,
    map_sum, map_smul, mul_comm] using he

/-- Radial constancy forces the same value as at the origin. -/
theorem radial_constant {p : Space → ℝ} (hp : Differentiable ℝ p)
    (hr : ∀ x : Space, ‖x‖ < 2 → fderiv ℝ p x x = 0)
    (y : Space) (hy : ‖y‖ < 2) : p y = p 0 := by
  let g : ℝ → ℝ := fun t => p (t • y)
  have hc : Continuous g := hp.continuous.comp (continuous_id.smul continuous_const)
  have hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt g 0 t := by
    intro t ht
    have hn : ‖t • y‖ < 2 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2.le) hy
    have he := hr (t • y) hn
    rw [map_smul,smul_eq_mul] at he
    have hz := (mul_eq_zero.mp he).resolve_left ht.1.ne'
    have hl : HasDerivAt (fun s : ℝ => s • y) y t := by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const y
    have hh := (hp (t • y)).hasFDerivAt.comp_hasDerivAt t hl
    rw [hz] at hh
    exact hh
  obtain ⟨_,_,he⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) zero_lt_one hc.continuousOn hd
  simpa [g,sub_eq_zero] using he.symm

theorem tangential_gradient_zero {p : Space → ℝ} (hp : Differentiable ℝ p)
    (hr : ∀ x : Space, ‖x‖ < 2 → inner ℝ (gradientAt p x) x = 0)
    {y : Space} (hy : ‖y‖ < 2) : gradientAt p y = 0 := by
  simp only [gradient_pair] at hr
  have h : p =ᶠ[𝓝 y] fun _ => p 0 := by
    filter_upwards [isOpen_lt continuous_norm (continuous_const (y := (2:ℝ))) |>.mem_nhds hy]
      with x hx
    exact radial_constant hp hr x hx
  simp [gradientAt,h.fderiv_eq]

theorem radial_opposite {freq : ℝ} (hfreq : freq ≠ 0) (s r : ℝ) :
    radial (wave freq) (s+Real.pi/freq) r = -radial (wave freq) s r := by
  have he : freq*(s+Real.pi/freq-Real.log (1+r)) = freq*(s-Real.log (1+r))+Real.pi := by
    field_simp
    ring
  unfold radial wave phase
  rw [he,Real.cos_add_pi,neg_div]

/-- The linear part at unit radius at the two phases has a strictly positive gap. -/
theorem phase_gap {freq : ℝ} (hfreq : freq ≠ 0) :
    linear (wave freq) (Real.log 2) 1 - linear (wave freq) (Real.log 2+Real.pi/freq) 1 =
      (305+freq^2)/512 := by
  have hf := wave_smooth freq
  have h₀ := hf.differentiable (by simp)
  have h₁ : Differentiable ℝ (H (wave freq)) :=
    (h₀.const_mul 10).add ((contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp))
  have hd (t : ℝ) : deriv (H (wave freq)) t =
      10*(-Real.sin (freq*t)*freq) - Real.cos (freq*t)*freq*freq := by
    have he := (((hasDerivAt_id' t).const_mul freq).cos.const_mul 10).sub
      (((hasDerivAt_id' t).const_mul freq).sin.mul_const freq)
    rw [funext (wave_H freq)]
    erw [he.deriv]
    simp
  have he : phase (Real.log 2+Real.pi/freq) 1 = Real.pi/freq := by
    unfold phase
    norm_num
  rw [linear_formula h₀ h₁ _ zero_le_one,linear_formula h₀ h₁ _ zero_le_one,
    he,hd,hd,wave_H,wave_H,mul_div_cancel₀ _ hfreq]
  norm_num [phase]
  ring

/-- Any velocity agreeing with the trial throughout the ball has the
same local residual there, regardless of changes outside the ball. -/
theorem ball_local {W U : ℝ → Space → Space} (p : ℝ → Space → ℝ)
    (he : ∀ s x, ‖x‖ < 2 → W s x = U s x) (s : ℝ) (x : Space) (hx : ‖x‖ < 2) :
    SimilarityResidual W p s x = SimilarityResidual U p s x := by
  have hs : W s =ᶠ[𝓝 x] U s := by
    filter_upwards [isOpen_lt continuous_norm (continuous_const (y := (2:ℝ))) |>.mem_nhds hx]
      with y hy
    exact he s y hy
  have ht : (fun t => W t x) = (fun t => U t x) := funext fun t => he t x hx
  unfold SimilarityResidual advectionAt sumSecondPartialsAt
  simp only [ht,hs.eq_of_nhds,hs.fderiv_eq,(hs.iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds]

theorem pressure_identity {freq : ℝ} {p : ℝ → Space → ℝ}
    {s : ℝ} {x : Space} (h : SimilarityResidual (trial (wave freq) A) p s x = 0) :
    gradientAt (p s) x = -(linear (wave freq) s (‖x‖^2) • A x +
      radial (wave freq) s (‖x‖^2)^2 • advectionAt A x) := by
  rw [← actual_residual (wave_smooth freq) explicit_angular]
  have hzero : gradientAt (fun _ : Space => 0) x = 0 := by simp [gradientAt]
  unfold SimilarityResidual at *
  dsimp only
  rw [hzero,add_zero]
  exact eq_neg_of_add_eq_zero_right h

theorem pressure_gap {freq : ℝ} (hf : freq ≠ 0) {p : ℝ → Space → ℝ}
    (hp : ∀ s, Differentiable ℝ (p s)) (s : ℝ) (x : Space)
    (h : SimilarityResidual (trial (wave freq) A) p s x = 0)
    (h' : SimilarityResidual (trial (wave freq) A) p (s+Real.pi/freq) x = 0) :
    gradientAt (p (s+Real.pi/freq) - p s) x =
      (linear (wave freq) s (‖x‖^2) - linear (wave freq) (s+Real.pi/freq) (‖x‖^2)) • A x := by
  have hsub : gradientAt (p (s+Real.pi/freq) - p s) x =
      gradientAt (p (s+Real.pi/freq)) x - gradientAt (p s) x := by
    simp only [gradientAt,fderiv_sub (hp _ x) (hp _ x), sub_apply,
      sub_smul,Finset.sum_sub_distrib]
  rw [hsub,pressure_identity h,pressure_identity h',radial_opposite hf,neg_sq,sub_smul]
  abel

/-- Altering the field outside radius two and choosing a new pressure
cannot turn this untouched central trial into an exact solution. -/
theorem no_exact_core {freq : ℝ} (hf : freq ≠ 0) (W : ℝ → Space → Space)
    (he : ∀ s x, ‖x‖ < 2 → W s x = trial (wave freq) A s x)
    (p : ℝ → Space → ℝ) (hp : ∀ s, Differentiable ℝ (p s)) :
    ¬ (∀ s x, ‖x‖ < 2 → SimilarityResidual W p s x = 0) := by
  intro h
  have hres (s : ℝ) (x : Space) (hx : ‖x‖ < 2) :
      SimilarityResidual (trial (wave freq) A) p s x = 0 :=
    (ball_local p he s x hx).symm.trans (h s x hx)
  let s := Real.log 2
  let q := p (s+Real.pi/freq) - p s
  have hq : Differentiable ℝ q := (hp _).sub (hp _)
  have hg (x : Space) (hx : ‖x‖ < 2) := pressure_gap hf hp s x
    (hres s x hx) (hres (s+Real.pi/freq) x hx)
  have ht (x : Space) (hx : ‖x‖ < 2) : inner ℝ (gradientAt q x) x = 0 := by
    unfold q
    rw [hg x hx,real_inner_comm,inner_smul_right,tangent,mul_zero]
  have hu : ‖unitVector 1‖ = 1 := by simp [unitVector]
  have hy : ‖unitVector 1‖ < 2 := by rw [hu]; norm_num
  have hz := (hg _ hy).symm.trans (tangential_gradient_zero hq ht hy)
  unfold s at hz
  rw [hu,one_pow,phase_gap hf] at hz
  have hv := congrArg (fun y : Space => y 2) hz
  norm_num [nontrivial] at hv
  nlinarith [sq_nonneg freq]

end IndependentAudit.Tail.Mode

namespace IndependentAudit
#print axioms Tail.Mode.gradient_pair
#print axioms Tail.Mode.radial_constant
#print axioms Tail.Mode.tangential_gradient_zero
#print axioms Tail.Mode.radial_opposite
#print axioms Tail.Mode.phase_gap
#print axioms Tail.Mode.ball_local
#print axioms Tail.Mode.pressure_identity
#print axioms Tail.Mode.pressure_gap
#print axioms Tail.Mode.no_exact_core
end IndependentAudit
