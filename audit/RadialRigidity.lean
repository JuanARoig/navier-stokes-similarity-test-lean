import RadialPlane

/-! A local obstruction for *all* scalar radial envelopes of our degree-19
angular polynomial, independent of time frequency or decay. -/
noncomputable section
open Breakdown Set
open scoped ContDiff Topology
namespace IndependentAudit.Tail.Mode

variable {F : ℝ → ℝ → ℝ} {I : Set ℝ} {W : ℝ → Space → Space}
    {p : ℝ → Space → ℝ}

theorem shell_local (ho : IsOpen I)
    (he : ∀ t y, ‖y‖^2 ∈ I → W t y = envelope F t y)
    (p : ℝ → Space → ℝ) (t : ℝ) (x : Space) (hx : ‖x‖^2 ∈ I) :
    SimilarityResidual W p t x = SimilarityResidual (envelope F) p t x := by
  have hv : W t =ᶠ[𝓝 x] envelope F t := by
    filter_upwards [(ho.preimage (continuous_norm.pow 2)).mem_nhds hx] with y hy
    exact he t y hy
  have ht : (fun s => W s x) = (fun s => envelope F s x) := funext fun s => he s x hx
  unfold SimilarityResidual advectionAt sumSecondPartialsAt
  simp only [ht,hv.eq_of_nhds,hv.fderiv_eq,(hv.iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds]

theorem gradient_value (q : Space → ℝ) (x : Space) (i : Fin 3) :
    gradientAt q x i = fderiv ℝ q x (unitVector i) := by
  simpa [unitVector,EuclideanSpace.inner_single_right] using gradient_pair q x (unitVector i)

theorem required_pressure (hf : RegularEnvelope F) (t a b : ℝ)
    (hm : SimilarityResidual (envelope F) p t (merPoint a b) = 0) :
    fderiv ℝ (p t) (merPoint a b) (unitVector 0) = -18*b^2*a^35*F t (a^2+b^2)^2 ∧
    fderiv ℝ (p t) (merPoint a b) (unitVector 2) = 19*b*a^36*F t (a^2+b^2)^2 := by
  rw [envelope_residual hf,merPoint_rad] at hm
  have hx := congrArg (fun x : Space => x 0) hm
  have hz := congrArg (fun x : Space => x 2) hm
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,PiLp.zero_apply,gradient_value,
    (axis_components a b).1,(axis_components a b).2,(axis_advection a b).1,(axis_advection a b).2,
    mul_zero,zero_add] at hx hz
  constructor
  · linarith only [hx]
  · linarith only [hz]

theorem pressure_line {q : Space → ℝ} (hq : ContDiff ℝ 2 q) {γ : ℝ → Space}
    {v : Space} {r : ℝ} (hγ : HasDerivAt γ v r) (u : Space) :
    deriv (fun t => fderiv ℝ q (γ t) u) r = fderiv ℝ (fderiv ℝ q) (γ r) v u := by
  have hd : DifferentiableAt ℝ (fderiv ℝ q) (γ r) :=
    (hq.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) _
  have h := (hd.hasFDerivAt.comp_hasDerivAt r hγ).clm_apply (hasDerivAt_const r u)
  rw [map_zero,add_zero] at h
  exact h.deriv

theorem pressure_mixed {q : Space → ℝ} (hq : ContDiff ℝ 2 q) (a b : ℝ) :
    deriv (fun z => fderiv ℝ q (merPoint a z) (unitVector 0)) b =
    deriv (fun x => fderiv ℝ q (merPoint x b) (unitVector 2)) a := by
  rw [pressure_line hq (merPoint_Z a b),pressure_line hq (merPoint_X a b)]
  exact hq.contDiffAt.isSymmSndFDerivAt (by simp) _ _

theorem pressure_compatibility {q : Space → ℝ} {G : ℝ → ℝ}
    (hq : ContDiff ℝ 2 q) (ho : IsOpen I) (a b : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hi : a^2+b^2 ∈ I)
    (hg : DifferentiableAt ℝ G (a^2+b^2))
    (h : ∀ x z : ℝ, x^2+z^2 ∈ I →
      fderiv ℝ q (merPoint x z) (unitVector 0) = -18*z^2*x^35*G (x^2+z^2) ∧
      fderiv ℝ q (merPoint x z) (unitVector 2) = 19*z*x^36*G (x^2+z^2)) :
    720*G (a^2+b^2) + (36*b^2+38*a^2)*deriv G (a^2+b^2) = 0 := by
  have hz := ((hasDerivAt_id' b).pow 2).const_add (a^2)
  have hx := ((hasDerivAt_id' a).pow 2).add_const (b^2)
  have ez : (fun z => fderiv ℝ q (merPoint a z) (unitVector 0)) =ᶠ[𝓝 b]
      fun z => -18*z^2*a^35*G (a^2+z^2) := by
    filter_upwards [hz.continuousAt (ho.mem_nhds hi)] with z hmem
    exact (h a z hmem).1
  have ex : (fun x => fderiv ℝ q (merPoint x b) (unitVector 2)) =ᶠ[𝓝 a]
      fun x => 19*b*x^36*G (x^2+b^2) := by
    filter_upwards [hx.continuousAt (ho.mem_nhds hi)] with x hmem
    exact (h x b hmem).2
  have dz := ((((hasDerivAt_id' b).pow 2).const_mul (-18)).mul_const (a^35)).mul
    (hg.hasDerivAt.comp b hz)
  have dx := (((hasDerivAt_id' a).pow 36).const_mul (19*b)).mul (hg.hasDerivAt.comp a hx)
  have he := pressure_mixed hq a b
  rw [ez.deriv_eq,ex.deriv_eq] at he
  erw [dz.deriv,dx.deriv] at he
  norm_num [Function.comp_apply] at he
  apply (mul_eq_zero.mp (show b*a^35 * (720*G (a^2+b^2) +
    (36*b^2+38*a^2)*deriv G (a^2+b^2)) = 0 from ?_)).resolve_left (by positivity)
  linear_combination -he

/-- Comparing the same radius at two inclinations forces the scalar to
vanish, independently of its time law. Only the equation at time t is needed. -/
theorem radial_rigidity (hf : RegularEnvelope F) (ho : IsOpen I)
    (he : ∀ s y, ‖y‖^2 ∈ I → W s y = envelope F s y)
    (t : ℝ) (hp : ContDiff ℝ 2 (p t))
    (hm : ∀ x, ‖x‖^2 ∈ I → SimilarityResidual W p t x = 0)
    {r : ℝ} (hi : r ∈ I) (hr : 0 < r) : F t r = 0 := by
  let G := fun u => F t u ^ 2
  have hg : DifferentiableAt ℝ G r := ((hf.spatial t r hr.le).differentiableAt (by simp)).pow 2
  have h (x z : ℝ) (hx : x^2+z^2 ∈ I) :
      fderiv ℝ (p t) (merPoint x z) (unitVector 0) = -18*z^2*x^35*G (x^2+z^2) ∧
      fderiv ℝ (p t) (merPoint x z) (unitVector 2) = 19*z*x^36*G (x^2+z^2) := by
    have hmem : ‖merPoint x z‖^2 ∈ I := by rw [merPoint_rad]; exact hx
    exact required_pressure hf t x z ((shell_local ho he p t _ hmem).symm.trans (hm _ hmem))
  let a := Real.sqrt (r/5)
  have ha : 0 < a := by unfold a; positivity
  have hsq : a^2 = r/5 := Real.sq_sqrt (by positivity)
  have hu : a^2+(2*a)^2 = r := by linarith
  have hv : (2*a)^2+a^2 = r := by linarith
  have hu' := pressure_compatibility hp ho a (2*a) ha.ne' (by positivity)
    (by rw [hu]; exact hi) (by rw [hu]; exact hg) h
  have hv' := pressure_compatibility hp ho (2*a) a (by positivity) ha.ne'
    (by rw [hv]; exact hi) (by rw [hv]; exact hg) h
  rw [hu] at hu'
  rw [hv] at hv'
  have hz : G r = 0 := by linarith only [hu',hv']
  exact sq_eq_zero_iff.mp hz

/-- Inside any union of open spherical shells, an exact solution of this
radial form is identically zero. No condition is imposed outside the shells. -/
theorem radial_solution_zero (hf : RegularEnvelope F) (ho : IsOpen I)
    (he : ∀ s y, ‖y‖^2 ∈ I → W s y = envelope F s y)
    (p : ℝ → Space → ℝ) (hp : ∀ t, ContDiff ℝ 2 (p t))
    (hm : ∀ t x, ‖x‖^2 ∈ I → SimilarityResidual W p t x = 0)
    (t : ℝ) (x : Space) (hi : ‖x‖^2 ∈ I) : W t x = 0 := by
  rw [he t x hi]
  by_cases hx : x = 0
  · simp [hx,envelope,field,A,poly]
  have hv := radial_rigidity hf ho he t (hp t) (hm t) hi (by positivity)
  simp [envelope,field,hv]

end IndependentAudit.Tail.Mode

namespace IndependentAudit
#print axioms Tail.Mode.shell_local
#print axioms Tail.Mode.gradient_value
#print axioms Tail.Mode.required_pressure
#print axioms Tail.Mode.pressure_line
#print axioms Tail.Mode.pressure_mixed
#print axioms Tail.Mode.pressure_compatibility
#print axioms Tail.Mode.radial_rigidity
#print axioms Tail.Mode.radial_solution_zero
end IndependentAudit
