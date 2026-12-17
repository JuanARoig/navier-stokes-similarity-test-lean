import SimilarityObstruction.JointPerturb
import SimilarityObstruction.Patch

/-! Exact first variation and quadratic remainder for joint velocity
and pressure updates. Use the same operator as the exterior problem. -/
noncomputable section
open Breakdown IndependentAudit.Plane
open scoped ContDiff
namespace IndependentAudit.Tail.Mode

def updateLinear (W V : ℝ → Space → Space) (q : ℝ → Space → ℝ) (s : ℝ) (x : Space) :=
  deriv (fun t => V t x) s + (1/2 : ℝ) • V s x +
    (1/2 : ℝ) • fderiv ℝ (V s) x x - sumSecondPartialsAt (V s) x +
    fderiv ℝ (W s) x (V s x) + fderiv ℝ (V s) x (W s x) + gradientAt (q s) x

theorem joint_time_diff {W : ℝ → Space → Space} (h : Joint W) (s : ℝ) (x : Space) :
    DifferentiableAt ℝ (fun t => W t x) s :=
  (h.comp (show ContDiff ℝ ∞ (fun t : ℝ => (t,x)) by fun_prop)).differentiable (by simp) s

theorem update_exact {W V : ℝ → Space → Space} {p q : ℝ → Space → ℝ}
    (hw : Joint W) (hv : Joint V) (hp : Joint p) (hq : Joint q) (s : ℝ) (x : Space) :
    SimilarityResidual (W+V) (p+q) s x =
      SimilarityResidual W p s x + updateLinear W V q s x + advectionAt (V s) x := by
  have h₁ := joint_slice hw s
  have h₂ := joint_slice hv s
  have ht : deriv (fun t => (W+V) t x) s =
      deriv (fun t => W t x) s + deriv (fun t => V t x) s :=
    deriv_add (joint_time_diff hw s x) (joint_time_diff hv s x)
  rw [pressure_affine _ hp hq]
  unfold SimilarityResidual updateLinear advectionAt
  rw [ht,Pi.add_apply,lap_sum h₁ h₂,
    fderiv_add (h₁.differentiable (by simp) x) (h₂.differentiable (by simp) x)]
  simp only [Pi.add_apply,map_add,smul_add,add_apply]
  abel

theorem update_remainder {W V : ℝ → Space → Space} {p q : ℝ → Space → ℝ}
    (hw : Joint W) (hv : Joint V) (hp : Joint p) (hq : Joint q) (s : ℝ) (x : Space) :
    ‖SimilarityResidual (W+V) (p+q) s x -
      (SimilarityResidual W p s x + updateLinear W V q s x)‖ ≤
    ‖fderiv ℝ (V s) x‖*‖V s x‖ := by
  rw [update_exact hw hv hp hq,add_sub_cancel_left]
  exact (fderiv ℝ (V s) x).le_opNorm (V s x)

/-- Product radius in scaled coordinates. The last term accounts for
rounding the center, even when the input radii are themselves integral. -/
theorem scaled_product_error {x y m n a b S p r : ℝ}
    (hx : |x-m| ≤ a) (hy : |y-n| ≤ b) (hS : 0 < S)
    (hround : |m*n-S*p|+|m| * b+(|n|+b)*a ≤ S*r) :
    |x*y/S-p| ≤ r := by
  have h₁ : |y| ≤ |n|+b := by
    calc
      |y| = |n+(y-n)| := by rw [add_sub_cancel]
      _ ≤ |n|+|y-n| := abs_add_le _ _
      _ ≤ _ := by gcongr
  rw [div_sub' hS.ne',abs_div,abs_of_pos hS,div_le_iff₀ hS,mul_comm r]
  rw [show x*y-S*p = m*n-S*p + m*(y-n) + y*(x-m) by ring]
  refine (abs_add_le _ _).trans (le_trans (add_le_add (abs_add_le _ _) le_rfl) ?_)
  rw [abs_mul,abs_mul]
  exact le_trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hy (abs_nonneg _)))
    (mul_le_mul h₁ hx (abs_nonneg _) ((abs_nonneg _).trans h₁))) hround

end IndependentAudit.Tail.Mode
