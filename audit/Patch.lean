import Plane
import Breakdown.Torus.Cutoff

/-! Interpolate on a disk with a smooth compactly supported field. Use
the verified homotopy correction, since plain multiplication by a bump
need not preserve divergence. No residual estimate on the annulus follows. -/

noncomputable section
open scoped ContDiff
open Breakdown Breakdown.Periodic Filter Metric
namespace IndependentAudit.Plane

def residual (u : Space → Space) (p : Space → ℝ) (x : Space) :=
  SimilarityResidual (fun _ => u) (fun _ => p) 0 x

variable {u v : Space → Space} {p q χ : Space → ℝ} {x : Space}

theorem local_residual (hu : u =ᶠ[nhds x] v) (hp : p =ᶠ[nhds x] q) :
    residual u p x = residual v q x := by
  unfold residual SimilarityResidual advectionAt sumSecondPartialsAt gradientAt
  dsimp only
  simp only [deriv_const, hu.eq_of_nhds, hu.fderiv_eq, hp.fderiv_eq,
    (hu.iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds]

theorem residual_zero (x : Space) :
    residual (fun _ => 0) (fun _ => 0) x = 0 := by
  simp [residual, SimilarityResidual, advectionAt, sumSecondPartialsAt, gradientAt]

theorem cut_local (u : Space → Space) (p : Space → ℝ) {c : ℝ}
    (h : χ =ᶠ[nhds x] fun _ => c) :
    (cutoffField χ 0 u =ᶠ[nhds x] fun y => c • u y) ∧
    ((fun y => χ y * p y) =ᶠ[nhds x] fun y => c * p y) := by
  constructor
  · filter_upwards [h, h.fderiv (𝕜 := ℝ)] with y hy hd
    change χ y = c at hy
    have he : gradientAt χ y = 0 := by simp [gradientAt, hd]
    rw [cutoffField, hy, he]
    simp [cross]
  · filter_upwards [h] with y hy
    rw [hy]

/-- Plain cutoff error in divergence before the homotopy correction. -/
theorem divergence_product (hu : Smooth u) (hχ : Smooth χ) (x : Space) :
    divergenceAt (fun y => χ y • u y) x =
      χ x * divergenceAt u x +
        ∑ i : Fin 3, fderiv ℝ χ x (unitVector i) * u x i := by
  unfold divergenceAt
  rw [fderiv_fun_smul (hχ.differentiable (by simp) x) (hu.differentiable (by simp) x)]
  simp [Finset.mul_sum, Finset.sum_add_distrib]

/-- Only the disk in the inner ball is required to solve the momentum
equation. There is no equation asserted on the rest of the inner ball. -/
theorem compact_trace (z r : ℝ) (hr : 0 < r) (hu : Smooth u) :
    ∃ (v : Space → Space) (q : Space → ℝ), Smooth v ∧ Smooth q ∧
      HasCompactSupport v ∧ HasCompactSupport q ∧
      (∀ y, divergenceAt v y = 0) ∧
      (∀ y ∈ ball (0 : Space) r, y 2 = z → v y = u y ∧ q y = 0 ∧ residual v q y = 0) ∧
      (∀ y ∉ closedBall (0 : Space) (2*r), v y = 0 ∧ q y = 0 ∧ residual v q y = 0) := by
  obtain ⟨w,p,hw,hp,hd,ht⟩ := trace_extension z hu
  let χ : ContDiffBump (0 : Space) := ⟨r,2*r,hr,by linarith⟩
  have hc : Smooth (χ : Space → ℝ) := χ.contDiff
  obtain ⟨hv,hdiv⟩ := cutoffDivergenceFree homotopyCurl χ 0 w hc hw hd
  let v := cutoffField χ 0 w
  let q := fun y => χ y * p y
  have outside (y : Space) (hy : y ∉ closedBall (0 : Space) (2*r)) :
      v y = 0 ∧ q y = 0 ∧ residual v q y = 0 := by
    have hz : (χ : Space → ℝ) =ᶠ[nhds y] fun _ => 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with a ha
      exact χ.zero_of_le_dist (le_of_not_ge (fun h => ha (mem_closedBall.mpr h)))
    obtain ⟨h₁,h₂⟩ := cut_local w p hz
    have h₃ : v =ᶠ[nhds y] fun _ => 0 := by simpa [v] using h₁
    have h₄ : q =ᶠ[nhds y] fun _ => 0 := by simpa [q] using h₂
    exact ⟨h₃.eq_of_nhds,h₄.eq_of_nhds,(local_residual h₃ h₄).trans (residual_zero y)⟩
  have hK := isCompact_closedBall (0 : Space) (2*r)
  refine ⟨v,q,hv,hc.mul hp,HasCompactSupport.intro hK (fun y hy => (outside y hy).1),
    HasCompactSupport.intro hK (fun y hy => (outside y hy).2.1),hdiv,?_,outside⟩
  intro y hy he
  have ho : (χ : Space → ℝ) =ᶠ[nhds y] fun _ => 1 := by
    filter_upwards [isOpen_ball.mem_nhds hy] with a ha
    exact χ.one_of_mem_closedBall (ball_subset_closedBall ha)
  obtain ⟨h₁,h₂⟩ := cut_local w p ho
  have h₃ : v =ᶠ[nhds y] w := by simpa [v] using h₁
  have h₄ : q =ᶠ[nhds y] p := by simpa [q] using h₂
  obtain ⟨hw',hp',heq⟩ := ht y he
  exact ⟨h₃.eq_of_nhds.trans hw', h₄.eq_of_nhds.trans hp',
    (local_residual h₃ h₄).trans (heq 0)⟩

theorem dir_sum (hu : Smooth u) (hv : Smooth v) (a : Space) :
    dir a (u + v) = dir a u + dir a v := by
  funext y
  exact DFunLike.congr_fun
    (fderiv_add (hu.differentiable (by simp) y) (hv.differentiable (by simp) y)) a

theorem lap_sum (hu : Smooth u) (hv : Smooth v) (x : Space) :
    sumSecondPartialsAt (u + v) x = sumSecondPartialsAt u x + sumSecondPartialsAt v x := by
  have hs : Smooth (u + v) := hu.add hv
  unfold sumSecondPartialsAt
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [second_dir hs,second_dir hu,second_dir hv,dir_sum hu hv,
    dir_sum (dir_smooth _ hu) (dir_smooth _ hv)]
  rfl

theorem grad_sum (hp : Smooth p) (hq : Smooth q) (x : Space) :
    gradientAt (p + q) x = gradientAt p x + gradientAt q x := by
  unfold gradientAt
  rw [fderiv_add (hp.differentiable (by simp) x) (hq.differentiable (by simp) x)]
  simp [add_smul, Finset.sum_add_distrib]

/-- The two extra interaction terms when adding a stationary correction. -/
theorem residual_sum (hu : Smooth u) (hv : Smooth v) (hp : Smooth p) (hq : Smooth q)
    (x : Space) :
    residual (u + v) (p + q) x =
      residual u p x + residual v q x + dir (u x) v x + dir (v x) u x := by
  unfold residual SimilarityResidual advectionAt dir
  dsimp only
  rw [lap_sum hu hv,grad_sum hp hq,
      fderiv_add (hu.differentiable (by simp) x) (hv.differentiable (by simp) x)]
  simp only [deriv_const, Pi.add_apply, add_apply, map_add, smul_add]
  abel

theorem residual_estimate (hu : Smooth u) (hv : Smooth v) (hp : Smooth p) (hq : Smooth q)
    (x : Space) :
    ‖residual (u + v) (p + q) x‖ ≤ ‖residual u p x‖ + ‖residual v q x‖ +
      ‖fderiv ℝ v x‖ * ‖u x‖ + ‖fderiv ℝ u x‖ * ‖v x‖ := by
  rw [residual_sum hu hv hp hq]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) ((fderiv ℝ v x).le_opNorm (u x))))
    ((fderiv ℝ u x).le_opNorm (v x)))

end IndependentAudit.Plane

namespace IndependentAudit
#print axioms Plane.local_residual
#print axioms Plane.residual_zero
#print axioms Plane.cut_local
#print axioms Plane.divergence_product
#print axioms Plane.compact_trace
#print axioms Plane.dir_sum
#print axioms Plane.lap_sum
#print axioms Plane.grad_sum
#print axioms Plane.residual_sum
#print axioms Plane.residual_estimate
end IndependentAudit
