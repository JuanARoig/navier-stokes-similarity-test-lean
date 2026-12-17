import SimilarityObstruction.Interior

/-! Eliminate pressure in a prescribed gradient space. The ambient norm
may be the weighted norm of a grid or a continuous L² norm. -/
noncomputable section
open Breakdown IndependentAudit.Plane
open scoped ContDiff InnerProductSpace
namespace IndependentAudit.Tail.Mode

theorem pressure_affine (W : ℝ → Space → Space) {p q : ℝ → Space → ℝ}
    (hp : Joint p) (hq : Joint q) (s : ℝ) (x : Space) :
    SimilarityResidual W (p+q) s x = SimilarityResidual W p s x + gradientAt (q s) x := by
  have hd : gradientAt ((p+q) s) x = gradientAt (p s) x + gradientAt (q s) x := by
    unfold gradientAt
    rw [Pi.add_apply,fderiv_add ((joint_slice hp s).differentiable (by simp) x)
      ((joint_slice hq s).differentiable (by simp) x)]
    simp [add_smul,Finset.sum_add_distrib]
  unfold SimilarityResidual
  rw [hd,← add_assoc]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : Submodule ℝ E) [G.HasOrthogonalProjection]

def reduced (r : E) := r - G.starProjection r

theorem pressure_split (r : E) {g : E} (hg : g ∈ G) :
    ‖r+g‖^2 = ‖reduced G r‖^2 + ‖G.starProjection r + g‖^2 := by
  have h := G.starProjection_inner_eq_zero r (G.starProjection r+g)
    (G.add_mem (G.starProjection_apply_mem r) hg)
  have hs := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h
  unfold reduced
  rw [show r-G.starProjection r+(G.starProjection r+g) = r+g by abel] at hs
  simpa only [pow_two] using hs

theorem pressure_optimum (r : E) :
    -G.starProjection r ∈ G ∧ ‖r+(-G.starProjection r)‖^2 = ‖reduced G r‖^2 ∧
    ∀ g ∈ G, ‖reduced G r‖^2 ≤ ‖r+g‖^2 := by
  refine ⟨G.neg_mem (G.starProjection_apply_mem r),by rw [← sub_eq_add_neg]; rfl,?_⟩
  intro g hg
  rw [pressure_split G r hg]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem reduced_invariant (r : E) {g : E} (hg : g ∈ G) :
    reduced G (r+g) = reduced G r := by
  have he : G.starProjection g = g := by
    exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hg (fun _ _ => by simp)
  unfold reduced
  rw [map_add,he]
  abel

/-- Global optimum of the linearized joint problem once the velocity
direction minimizes the pressure-eliminated cost. -/
theorem joint_least_squares {V : Type} (f : V → E) (v : V)
    (hv : ∀ w, ‖reduced G (f v)‖^2 ≤ ‖reduced G (f w)‖^2) :
    ∀ w, ∀ g ∈ G, ‖f v - G.starProjection (f v)‖^2 ≤ ‖f w+g‖^2 :=
  fun w g hg => (hv w).trans ((pressure_optimum G (f w)).2.2 g hg)

omit [G.HasOrthogonalProjection] in
theorem projected_floor {z : E} (hz : ∀ g ∈ G, inner ℝ z g = 0)
    (r : E) {g : E} (hg : g ∈ G) :
    |inner ℝ z r| ≤ ‖z‖ * ‖r+g‖ := by
  have h := abs_real_inner_le_norm z (r+g)
  rwa [inner_add_right,hz g hg,add_zero] at h

/-- Test the actual quadratic remainder after a proposed first-order step. -/
theorem pressure_descent (r j b : E)
    (h : ‖reduced G (r+j)‖ + ‖b‖ < ‖reduced G r‖) :
    ‖reduced G (r+j+b)‖ < ‖reduced G r‖ := by
  have hk : ‖reduced G b‖ ≤ ‖b‖ := by
    have he := pressure_split G b (G.zero_mem)
    rw [add_zero,add_zero] at he
    nlinarith [sq_nonneg ‖G.starProjection b‖,norm_nonneg b,norm_nonneg (reduced G b)]
  have he : reduced G (r+j+b) = reduced G (r+j)+reduced G b := by
    unfold reduced
    rw [map_add]
    abel
  rw [he]
  exact lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add le_rfl hk)) h

end IndependentAudit.Tail.Mode
