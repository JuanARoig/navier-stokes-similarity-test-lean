import RadialRigidity
import Patch

/-! A time-independent background of arbitrary shape cannot complete a
nonzero, sign-reversing degree-19 envelope. This argument uses the Cartesian
similarity residual and permits arbitrary time-dependent pressure. -/
noncomputable section
open Breakdown Set IndependentAudit.Plane
open scoped ContDiff Topology
namespace IndependentAudit.Tail.Mode

variable {F : ℝ → ℝ → ℝ} {V : Space → Space} {p : ℝ → Space → ℝ}
  {I : Set ℝ} {H : ℝ}

def withSteady (F : ℝ → ℝ → ℝ) (V : Space → Space) (s : ℝ) := envelope F s + V

def steadyPart (V : Space → Space) (x : Space) :=
  (1/2 : ℝ) • V x + (1/2 : ℝ) • fderiv ℝ V x x -
    sumSecondPartialsAt V x + advectionAt V x

def crossPart (U V : Space → Space) (x : Space) :=
  fderiv ℝ U x (V x) + fderiv ℝ V x (U x)

theorem steady_decomposition (hf : RegularEnvelope F) (hv : Smooth V)
    (p : ℝ → Space → ℝ) (s : ℝ) (x : Space) :
    SimilarityResidual (withSteady F V) p s x =
      SimilarityResidual (envelope F) p s x + steadyPart V x + crossPart (envelope F s) V x := by
  have hu := envelope_smooth hf s
  have ht : deriv (fun t => withSteady F V t x) s =
      deriv (fun t => envelope F t x) s := by
    exact deriv_add_const (V x)
  unfold SimilarityResidual
  rw [ht]
  unfold withSteady steadyPart crossPart advectionAt
  rw [lap_sum hu hv, fderiv_add (hu.differentiable (by simp) x) (hv.differentiable (by simp) x)]
  simp only [Pi.add_apply,smul_add,map_add,add_apply]
  abel

/-- No symmetry or divergence condition on the background. -/
theorem steady_pair (hf : RegularEnvelope F) (hv : Smooth V)
    (flip : ∀ s r, F (s+H) r = -F s r)
    (p : ℝ → Space → ℝ) (s : ℝ) (x : Space) :
    SimilarityResidual (withSteady F V) p s x +
      SimilarityResidual (withSteady F V) p (s+H) x =
    SimilarityResidual (envelope F) p s x + SimilarityResidual (envelope F) p (s+H) x +
      (steadyPart V x+steadyPart V x) := by
  have hu : envelope F (s+H) = -envelope F s := by
    funext y
    simp [envelope,Tail.field,flip]
  have hc : crossPart (envelope F (s+H)) V x = -crossPart (envelope F s) V x := by
    rw [hu]
    simp [crossPart,fderiv_neg,add_comm]
  rw [steady_decomposition hf hv,steady_decomposition hf hv p (s+H),hc]
  abel

def pairedP (p : ℝ → Space → ℝ) (H s : ℝ) := p s+p (s+H)

theorem steady_meridian (hf : RegularEnvelope F) (hv : Smooth V)
    (flip : ∀ s r, F (s+H) r = -F s r) (hp : ∀ s, ContDiff ℝ 2 (p s))
    (s a b : ℝ)
    (hm : ∀ t, SimilarityResidual (withSteady F V) p t (merPoint a b) = 0) :
    fderiv ℝ (pairedP p H s) (merPoint a b) (unitVector 0) =
      -36*b^2*a^35*(F s (a^2+b^2))^2 - 2*steadyPart V (merPoint a b) 0 ∧
    fderiv ℝ (pairedP p H s) (merPoint a b) (unitVector 2) =
      38*b*a^36*(F s (a^2+b^2))^2 - 2*steadyPart V (merPoint a b) 2 := by
  have he := steady_pair hf hv flip p s (merPoint a b)
  rw [hm,hm,envelope_residual hf,envelope_residual hf,merPoint_rad,flip,neg_sq] at he
  have hx := congrArg (fun x : Space => x 0) he
  have hz := congrArg (fun x : Space => x 2) he
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,PiLp.zero_apply,gradient_value,
    (axis_components a b).1,(axis_components a b).2,(axis_advection a b).1,(axis_advection a b).2,
    mul_zero,zero_add] at hx hz
  unfold pairedP
  rw [fderiv_add ((hp s).differentiable (by norm_num) _)
    ((hp (s+H)).differentiable (by norm_num) _)]
  simp only [add_apply]
  constructor
  · linarith only [hx]
  · linarith only [hz]

/-- Compare the paired equations at any two times. The stationary part
drops out. Mixed partial symmetry at two inclinations on the same sphere
then forces their squared amplitudes to agree. -/
theorem steady_square (hf : RegularEnvelope F) (hv : Smooth V)
    (flip : ∀ s r, F (s+H) r = -F s r) (hp : ∀ s, ContDiff ℝ 2 (p s))
    (ho : IsOpen I) (hm : ∀ s x, ‖x‖^2 ∈ I → SimilarityResidual (withSteady F V) p s x = 0)
    {r : ℝ} (hr : 0 < r) (hi : r ∈ I) (s t : ℝ) : F s r ^ 2 = F t r ^ 2 := by
  let G := fun u => 2*((F s u)^2-(F t u)^2)
  let q := pairedP p H s - pairedP p H t
  have hc (z : ℝ) : ContDiff ℝ 2 (pairedP p H z) := (hp z).add (hp (z+H))
  have hq : ContDiff ℝ 2 q := (hc s).sub (hc t)
  have hg : DifferentiableAt ℝ G r := by
    exact ((((hf.spatial s r hr.le).differentiableAt (by simp)).pow 2).sub
      (((hf.spatial t r hr.le).differentiableAt (by simp)).pow 2)).const_mul 2
  have h (x z : ℝ) (hx : x^2+z^2 ∈ I) :
      fderiv ℝ q (merPoint x z) (unitVector 0) = -18*z^2*x^35*G (x^2+z^2) ∧
      fderiv ℝ q (merPoint x z) (unitVector 2) = 19*z*x^36*G (x^2+z^2) := by
    have ht := fun u => steady_meridian hf hv flip hp u x z
      (fun w => hm w _ (by rw [merPoint_rad]; exact hx))
    unfold q G
    rw [fderiv_sub ((hc s).differentiable (by norm_num) _) ((hc t).differentiable (by norm_num) _)]
    simp only [sub_apply,(ht s).1,(ht t).1,(ht s).2,(ht t).2]
    constructor <;> ring
  let a := Real.sqrt (r/5)
  have ha : 0 < a := by unfold a; positivity
  have hsq : a^2 = r/5 := Real.sq_sqrt (by positivity)
  have hu : a^2+(2*a)^2 = r := by linarith
  have hw : (2*a)^2+a^2 = r := by linarith
  have h₁ := pressure_compatibility hq ho a (2*a) ha.ne' (by positivity)
    (by rw [hu]; exact hi) (by rw [hu]; exact hg) h
  have h₂ := pressure_compatibility hq ho (2*a) a (by positivity) ha.ne'
    (by rw [hw]; exact hi) (by rw [hw]; exact hg) h
  rw [hu] at h₁
  rw [hw] at h₂
  have hz : G r = 0 := by linarith only [h₁,h₂]
  unfold G at hz
  linarith only [hz]

/-- Rigidity on an open interval of squared radii for the uncorrected
similarity equation, even with arbitrary stationary transport. -/
theorem steady_rigidity (hf : RegularEnvelope F) (hv : Smooth V)
    (flip : ∀ s r, F (s+H) r = -F s r) (hp : ∀ s, ContDiff ℝ 2 (p s))
    (ho : IsOpen I) (hm : ∀ s x, ‖x‖^2 ∈ I → SimilarityResidual (withSteady F V) p s x = 0)
    {r : ℝ} (hr : 0 < r) (hi : r ∈ I) (s : ℝ) : F s r = 0 := by
  have hc : Continuous (fun t => F t r) :=
    continuous_iff_continuousAt.mpr fun t => (hf.temporal t r hr.le).continuousAt
  have hz : (0:ℝ) ∈ uIcc (F s r) (F (s+H) r) := by
    rw [flip,mem_uIcc]
    rcases le_total (F s r) 0 with h|h
    · exact Or.inl ⟨h,neg_nonneg.mpr h⟩
    · exact Or.inr ⟨neg_nonpos.mpr h,h⟩
  obtain ⟨t,_,ht⟩ := intermediate_value_uIcc (f := fun z => F z r) (a := s) (b := s+H) hc.continuousOn hz
  have he := steady_square hf hv flip hp ho hm hr hi s t
  change F t r = 0 at ht
  rw [ht] at he
  exact sq_eq_zero_iff.mp (he.trans (by norm_num))

theorem withSteady_div (hf : RegularEnvelope F) (hv : Smooth V)
    (hd : ∀ x, divergenceAt V x = 0) (s : ℝ) (x : Space) :
    divergenceAt (withSteady F V s) x = 0 := by
  have h : divergenceAt (withSteady F V s) x =
      divergenceAt (envelope F s) x + divergenceAt V x := by
    unfold divergenceAt withSteady
    rw [fderiv_add ((envelope_smooth hf s).differentiable (by simp) x)
      (hv.differentiable (by simp) x)]
    simp only [add_apply,PiLp.add_apply,Finset.sum_add_distrib]
  rw [h,envelope_div hf,hd,add_zero]

theorem steady_nonzero_error (hf : RegularEnvelope F) (hv : Smooth V)
    (flip : ∀ s r, F (s+H) r = -F s r) (hp : ∀ s, ContDiff ℝ 2 (p s))
    (ho : IsOpen I) {r s : ℝ} (hr : 0 < r) (hi : r ∈ I) (hn : F s r ≠ 0) :
    ∃ t x, ‖x‖^2 ∈ I ∧ SimilarityResidual (withSteady F V) p t x ≠ 0 := by
  by_contra! hm
  exact hn (steady_rigidity hf hv flip hp ho hm hr hi s)

/-- The form of the velocity need only hold on the shell. There is no
assumption on the flow in the core or in the far field. -/
theorem steady_shell_exclusion (hf : RegularEnvelope F) (hv : Smooth V)
    (flip : ∀ s r, F (s+H) r = -F s r) (hp : ∀ s, ContDiff ℝ 2 (p s))
    (ho : IsOpen I) {r s : ℝ} (hr : 0 < r) (hi : r ∈ I) (hn : F s r ≠ 0)
    {W : ℝ → Space → Space} (he : ∀ t x, ‖x‖^2 ∈ I → W t x = withSteady F V t x) :
    ∃ t x, ‖x‖^2 ∈ I ∧ SimilarityResidual W p t x ≠ 0 := by
  obtain ⟨t,x,hx,hg⟩ := steady_nonzero_error hf hv flip hp ho hr hi hn
  refine ⟨t,x,hx,?_⟩
  have hi' : W t =ᶠ[𝓝 x] withSteady F V t := by
    filter_upwards [(ho.preimage (continuous_norm.pow 2)).mem_nhds hx] with y hy
    exact he t y hy
  have ht : (fun u => W u x) = (fun u => withSteady F V u x) := funext fun u => he u x hx
  unfold SimilarityResidual advectionAt sumSecondPartialsAt at hg ⊢
  simp only [ht,hi'.eq_of_nhds,hi'.fderiv_eq,(hi'.iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds]
  exact hg

end IndependentAudit.Tail.Mode

namespace IndependentAudit
#print axioms Tail.Mode.steady_decomposition
#print axioms Tail.Mode.steady_pair
#print axioms Tail.Mode.steady_meridian
#print axioms Tail.Mode.steady_square
#print axioms Tail.Mode.steady_rigidity
#print axioms Tail.Mode.withSteady_div
#print axioms Tail.Mode.steady_nonzero_error
#print axioms Tail.Mode.steady_shell_exclusion
end IndependentAudit
