import CorePressure

/-! Reduction on the x₁,z plane for an arbitrary scalar envelope.
Neither periodicity nor a prescribed time dependence is required. -/
noncomputable section
open Breakdown IndependentAudit.Plane
open scoped ContDiff Topology
namespace IndependentAudit.Tail.Mode

def merPoint (a b : ℝ) : Space := a • unitVector 0 + b • unitVector 2

theorem merPoint_X (a b : ℝ) :
    HasDerivAt (fun u => merPoint u b) (unitVector 0) a := by
  have h := ((hasDerivAt_id' a).smul_const (unitVector 0)).add_const (b • unitVector 2)
  rw [one_smul] at h
  exact h

theorem merPoint_Z (a b : ℝ) :
    HasDerivAt (merPoint a) (unitVector 2) b := by
  have h := ((hasDerivAt_id' b).smul_const (unitVector 2)).const_add (a • unitVector 0)
  rw [one_smul] at h
  exact h

theorem merPoint_rad (a b : ℝ) : ‖merPoint a b‖^2 = a^2 + b^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [merPoint,unitVector,Fin.sum_univ_three]

theorem merPoint_w (a b : ℝ) : w (merPoint a b) = ↑a := by simp [w_formula,merPoint,unitVector]
theorem merPoint_z (a b : ℝ) : z (merPoint a b) = ↑b := by simp [z_formula,merPoint,unitVector]

theorem axis_value (a b : ℝ) :
    A (merPoint a b) = (b*a^18) • unitVector 1 := by
  unfold A poly
  rw [merPoint_w,merPoint_z,one_mul,one_mul,← Complex.ofReal_pow,← Complex.ofReal_pow,
    ← Complex.ofReal_mul]
  simp only [L,V,add_apply,ContinuousLinearMap.smulRight_apply,Complex.imCLM_apply,
    Complex.reCLM_apply,Complex.ofReal_re,Complex.ofReal_im,zero_smul,zero_add,add_zero]

theorem axis_components (a b : ℝ) :
    (A (merPoint a b)) 0 = 0 ∧ (A (merPoint a b)) 2 = 0 := by
  simp [axis_value,unitVector]

theorem axis_advection (a b : ℝ) :
    advectionAt A (merPoint a b) 0 = 18*b^2*a^35 ∧
    advectionAt A (merPoint a b) 2 = -19*b*a^36 := by
  let y := merPoint a b
  have hw : w (A y) = Complex.I * ↑(b*a^18) := by
    rw [w_formula]
    simp [y,axis_value,unitVector]
  have hz : z (A y) = 0 := by
    rw [z_formula,(axis_components a b).2]
    simp
  change dir (A y) (poly 18 19 1 1) y 0 = _ ∧ dir (A y) (poly 18 19 1 1) y 2 = _
  rw [poly_dir,hz,hw,merPoint_w,merPoint_z]
  rw [(components _ _).1,(components _ _).2.2]
  norm_num only [Nat.reduceSub,one_mul,mul_zero,zero_mul,zero_add,Complex.mul_im,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    Complex.re_ofNat,Complex.im_ofNat,Complex.natCast_re,Complex.natCast_im,← Complex.ofReal_pow]
  constructor <;> ring

def envelope (F : ℝ → ℝ → ℝ) (s : ℝ) := field (F s) A

/-- Smoothness at nonnegative squared radii suffices. -/
structure RegularEnvelope (F : ℝ → ℝ → ℝ) : Prop where
  spatial : ∀ s r, 0 ≤ r → ContDiffAt ℝ ∞ (F s) r
  temporal : ∀ s r, 0 ≤ r → DifferentiableAt ℝ (fun t => F t r) s

def scalarOp (F : ℝ → ℝ → ℝ) (s r : ℝ) :=
  deriv (fun t => F t r) s + 10*F s r + r*deriv (F s) r -
    (4*r*deriv (deriv (F s)) r + 82*deriv (F s) r)

variable {F : ℝ → ℝ → ℝ}

theorem envelope_smooth (h : RegularEnvelope F) (s : ℝ) :
    Smooth (envelope F s) := by
  have hd : ContDiff ℝ ∞ (fun x : Space => F s (‖x‖^2)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    have hn : ContDiffAt ℝ ∞ (fun y : Space => ‖y‖^2) x := (contDiff_norm_sq ℝ).contDiffAt
    exact (h.spatial s _ (sq_nonneg ‖x‖)).comp x hn
  exact hd.smul explicit_angular.smooth

theorem envelope_div (h : RegularEnvelope F) (s : ℝ) (x : Space) :
    divergenceAt (envelope F s) x = 0 :=
  field_solenoidal explicit_angular.smooth
    (fun r hr => (h.spatial s r hr).differentiableAt (by simp)) x (tangent x) (solenoidal x)

theorem envelope_residual (h : RegularEnvelope F) (s : ℝ) (x : Space) (p : ℝ → Space → ℝ) :
    SimilarityResidual (envelope F) p s x =
      scalarOp F s (‖x‖^2) • A x + F s (‖x‖^2)^2 • advectionAt A x + gradientAt (p s) x := by
  have h₁ (r : ℝ) (hr : 0 ≤ r) := (h.spatial s r hr).differentiableAt (by simp)
  have h₂ (r : ℝ) (hr : 0 ≤ r) : DifferentiableAt ℝ (deriv (F s)) r :=
    ((h.spatial s r hr).derivWithin (m := ∞) (by simp)).differentiableAt (by simp)
  have hd := field_dir explicit_angular.smooth h₁ x x
  rw [homogeneous,real_inner_self_eq_norm_sq] at hd
  have hl := field_laplacian explicit_angular.smooth h₁ h₂ (envelope_smooth h s)
    x (homogeneous x) (harmonic x)
  have ht := field_transport explicit_angular.smooth h₁ x (tangent x)
  have ht' : deriv (fun t => envelope F t x) s =
      deriv (fun t => F t (‖x‖^2)) s • A x :=
    ((h.temporal s _ (sq_nonneg _)).hasDerivAt.smul_const (A x)).deriv
  unfold SimilarityResidual
  rw [ht']
  unfold envelope
  unfold dir at hd
  rw [hd,hl,ht]
  unfold field scalarOp
  module

end IndependentAudit.Tail.Mode

namespace IndependentAudit
#print axioms Tail.Mode.merPoint_X
#print axioms Tail.Mode.merPoint_Z
#print axioms Tail.Mode.merPoint_rad
#print axioms Tail.Mode.merPoint_w
#print axioms Tail.Mode.merPoint_z
#print axioms Tail.Mode.axis_value
#print axioms Tail.Mode.axis_components
#print axioms Tail.Mode.axis_advection
#print axioms Tail.Mode.envelope_smooth
#print axioms Tail.Mode.envelope_div
#print axioms Tail.Mode.envelope_residual
end IndependentAudit
