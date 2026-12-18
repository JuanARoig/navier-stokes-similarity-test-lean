import Plane
import Tail

/-! Cartesian reduction for a tangential, divergence-free homogeneous
harmonic. No candidate or global certificate is assumed. -/
noncomputable section
open scoped ContDiff
open Breakdown IndependentAudit.Plane
namespace IndependentAudit.Tail

def field (F : ℝ → ℝ) (A : Space → Space) (x : Space) := F (‖x‖^2) • A x

variable {A : Space → Space} {F : ℝ → ℝ}

theorem field_dir (hA : Smooth A) (hF : ∀ r ≥ 0, DifferentiableAt ℝ F r) (x v : Space) :
    dir v (field F A) x =
      F (‖x‖^2) • dir v A x + (2*deriv F (‖x‖^2)*inner ℝ x v) • A x := by
  have h := (hF _ (sq_nonneg ‖x‖)).hasDerivAt.comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have ha := (hA.differentiable (by simp) x).hasFDerivAt
  have he := DFunLike.congr_fun (h.smul ha).fderiv v
  apply he.trans
  unfold dir
  simp [two_smul]
  module

theorem axis_dir (hA : Smooth A) (hF : ∀ r ≥ 0, DifferentiableAt ℝ F r) (i : Fin 3) :
    dir (unitVector i) (field F A) = fun x =>
      F (‖x‖^2) • dir (unitVector i) A x + (2*deriv F (‖x‖^2)*x i) • A x := by
  funext x
  rw [field_dir hA hF]
  simp [unitVector,EuclideanSpace.inner_single_right]

theorem field_solenoidal (hA : Smooth A) (hF : ∀ r ≥ 0, DifferentiableAt ℝ F r)
    (x : Space) (ht : inner ℝ x (A x) = 0) (hd : divergenceAt A x = 0) :
    divergenceAt (field F A) x = 0 := by
  change ∑ i : Fin 3, dir (unitVector i) (field F A) x i = 0
  simp only [axis_dir hA hF]
  have hp : ∑ i, x i * A x i = 0 := by
    simpa [PiLp.inner_apply,Real.inner_apply,mul_comm] using ht
  unfold divergenceAt at hd
  simp only [Fin.sum_univ_three] at hd hp ⊢
  simp [dir]
  linear_combination F (‖x‖^2) * hd + (2 * deriv F (‖x‖^2)) * hp

theorem field_transport (hA : Smooth A) (hF : ∀ r ≥ 0, DifferentiableAt ℝ F r)
    (x : Space) (ht : inner ℝ x (A x) = 0) :
    advectionAt (field F A) x = (F (‖x‖^2))^2 • advectionAt A x := by
  change dir (field F A x) (field F A) x = _
  rw [field_dir hA hF]
  simp [field, real_inner_smul_right, ht, dir, advectionAt, smul_smul, pow_two]

theorem axis_second (hA : Smooth A) (hF : ∀ r ≥ 0, DifferentiableAt ℝ F r)
    (hF' : ∀ r ≥ 0, DifferentiableAt ℝ (deriv F) r) (i : Fin 3) (x : Space) :
    dir (unitVector i) (dir (unitVector i) (field F A)) x =
    F (‖x‖^2) • dir (unitVector i) (dir (unitVector i) A) x +
    (4*deriv F (‖x‖^2)*x i) • dir (unitVector i) A x +
    (4*deriv (deriv F) (‖x‖^2)*(x i)^2 + 2*deriv F (‖x‖^2)) • A x := by
  rw [axis_dir hA hF]
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hv := (hF _ (sq_nonneg ‖x‖)).hasDerivAt.comp_hasFDerivAt x h
  have hd := (hF' _ (sq_nonneg ‖x‖)).hasDerivAt.comp_hasFDerivAt x h
  have hc := (EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).hasFDerivAt (x := x)
  have hp := ((hd.const_mul 2).mul hc).smul (hA.differentiable (by simp) x).hasFDerivAt
  have he := (hv.smul ((dir_smooth (unitVector i) hA).differentiable (by simp) x).hasFDerivAt).add hp
  apply (DFunLike.congr_fun he.fderiv (unitVector i)).trans
  simp [two_smul, unitVector, EuclideanSpace.inner_single_right, dir]
  module

theorem field_laplacian (hA : Smooth A) (hF : ∀ r ≥ 0, DifferentiableAt ℝ F r)
    (hF' : ∀ r ≥ 0, DifferentiableAt ℝ (deriv F) r) (hs : Smooth (field F A))
    (x : Space) (he : dir x A x = (19 : ℝ) • A x) (hh : sumSecondPartialsAt A x = 0) :
    sumSecondPartialsAt (field F A) x =
      (4*‖x‖^2*deriv (deriv F) (‖x‖^2) + 82*deriv F (‖x‖^2)) • A x := by
  have hexp : ∑ i, x i • dir (unitVector i) A x = (19 : ℝ) • A x := by
    rw [← he]
    unfold dir
    have h := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x
    have hv := congrArg (fun v => fderiv ℝ A x v) h
    simpa [unitVector, map_sum, map_smul] using hv
  have eq : sumSecondPartialsAt (field F A) x =
      F (‖x‖^2) • sumSecondPartialsAt A x +
      (4*deriv F (‖x‖^2)) • (∑ i, x i • dir (unitVector i) A x) +
      (4*deriv (deriv F) (‖x‖^2)*‖x‖^2 + 6*deriv F (‖x‖^2)) • A x := by
    unfold sumSecondPartialsAt
    simp only [second_dir hs, second_dir hA, axis_second hA hF hF', EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three]
    module
  rw [eq,hexp,hh]
  module

variable {f : ℝ → ℝ}

theorem radial_smooth_at (hf : ContDiff ℝ ∞ f) (s r : ℝ) (hr : 0 ≤ r) :
    ContDiffAt ℝ ∞ (radial f s) r := by
  unfold radial phase
  fun_prop (disch := positivity)

theorem radial_diff (hf : ContDiff ℝ ∞ f) (s r : ℝ) (hr : 0 ≤ r) :
    DifferentiableAt ℝ (radial f s) r :=
  (radial_smooth_at hf s r hr).differentiableAt (by simp)

theorem radial_diff_second (hf : ContDiff ℝ ∞ f) (s r : ℝ) (hr : 0 ≤ r) :
    DifferentiableAt ℝ (deriv (radial f s)) r :=
  ((radial_smooth_at hf s r hr).derivWithin (m := ∞) (by simp)).differentiableAt (by simp)

def trial (f : ℝ → ℝ) (A : Space → Space) (s : ℝ) := field (radial f s) A

theorem trial_smooth (hf : ContDiff ℝ ∞ f) (hA : Smooth A) (s : ℝ) :
    Smooth (trial f A s) := by
  have hd : ContDiff ℝ ∞ (fun x : Space => radial f s (‖x‖^2)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    have hn : ContDiffAt ℝ ∞ (fun y : Space => ‖y‖^2) x := (contDiff_norm_sq ℝ).contDiffAt
    exact (radial_smooth_at hf s _ (sq_nonneg ‖x‖)).comp x hn
  exact hd.smul hA

theorem trial_time (hf : ContDiff ℝ ∞ f) (s : ℝ) (x : Space) :
    deriv (fun t => trial f A t x) s =
      deriv (fun t => radial f t (‖x‖^2)) s • A x := by
  have h : DifferentiableAt ℝ (fun t => radial f t (‖x‖^2)) s := by
    unfold radial phase
    have hd := hf.differentiable (by simp)
    fun_prop
  exact (h.hasDerivAt.smul_const (A x)).deriv

/-- These conditions describe a tangent, solenoidal degree-19 harmonic.
Only the local identities are used. -/
structure Angular (A : Space → Space) : Prop where
  smooth : Smooth A
  tangent : ∀ x, inner ℝ x (A x) = 0
  solenoidal : ∀ x, divergenceAt A x = 0
  euler : ∀ x, dir x A x = (19 : ℝ) • A x
  harmonic : ∀ x, sumSecondPartialsAt A x = 0

theorem trial_div (hf : ContDiff ℝ ∞ f) (ha : Angular A) (s : ℝ) (x : Space) :
    divergenceAt (trial f A s) x = 0 :=
  field_solenoidal ha.smooth (radial_diff hf s) x (ha.tangent x) (ha.solenoidal x)

theorem actual_residual (hf : ContDiff ℝ ∞ f) (ha : Angular A) (s : ℝ) (x : Space) :
    SimilarityResidual (trial f A) (fun _ _ => 0) s x =
      linear f s (‖x‖^2) • A x + radial f s (‖x‖^2)^2 • advectionAt A x := by
  have hd : fderiv ℝ (trial f A s) x x = _ := field_dir ha.smooth (radial_diff hf s) x x
  rw [ha.euler, real_inner_self_eq_norm_sq] at hd
  have hl := field_laplacian ha.smooth (radial_diff hf s) (radial_diff_second hf s)
    (trial_smooth hf ha.smooth s) x (ha.euler x) (ha.harmonic x)
  have ht := field_transport ha.smooth (radial_diff hf s) x (ha.tangent x)
  have hz : gradientAt (fun _ : Space => 0) x = 0 := by simp [gradientAt]
  unfold SimilarityResidual
  rw [trial_time hf,hd]
  unfold trial
  dsimp only
  rw [hl,ht,hz]
  unfold field linear
  module

theorem transport_bound {B K : ℝ} (hk : 0 ≤ K) (hb : ∀ t, |f t| ≤ B)
    (s : ℝ) (x : Space) (hx : 0 < ‖x‖)
    (hg : ‖advectionAt A x‖ ≤ K*‖x‖^37) :
    ‖radial f s (‖x‖^2)^2 • advectionAt A x‖ ≤ B^2*K/‖x‖^3 := by
  have he : (f (phase s (‖x‖^2)))^2 ≤ B^2 := by
    simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) (hb (phase s (‖x‖^2))) 2)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  unfold radial
  rw [div_pow]
  apply le_trans (mul_le_mul (div_le_div_of_nonneg_right he (by positivity)) hg
    (norm_nonneg _) (by positivity))
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  rw [show B^2*(K*‖x‖^37)*‖x‖^3 = (B^2*K)*(‖x‖^2)^20 by ring,
      show ((1+‖x‖^2)^10)^2 = (1+‖x‖^2)^20 by ring]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sq_nonneg ‖x‖) (by linarith) 20) (by positivity)

/-- Pointwise uncorrected, pressure-free residual, including advection.
The estimates on the angular factor are explicit assumptions. -/
theorem actual_bound (hf : ContDiff ℝ ∞ f) (ha : Angular A)
    {B K M N : ℝ} (hk : 0 ≤ K) (hb : ∀ t, |f t| ≤ B)
    (hM : ∀ t, |H f t| ≤ M) (hN : ∀ t, |deriv (H f) t| ≤ N)
    (s : ℝ) (x : Space) (hx : 0 < ‖x‖)
    (hg : ‖A x‖ ≤ ‖x‖^19) (hd : ‖advectionAt A x‖ ≤ K*‖x‖^37) :
    ‖SimilarityResidual (trial f A) (fun _ _ => 0) s x‖ ≤
      (83*M+4*N+B^2*K)/‖x‖^3 := by
  have h₀ := hf.differentiable (by simp)
  have h₁ : Differentiable ℝ (H f) :=
    (h₀.const_mul 10).add ((contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp))
  rw [actual_residual hf ha,add_div (83*M+4*N)]
  apply le_trans (norm_add_le _ _)
  refine add_le_add ?_ (transport_bound hk hb s x hx hd)
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact (mul_le_mul_of_nonneg_right hg (abs_nonneg _)).trans (far_linear h₀ h₁ hM hN s hx)

end IndependentAudit.Tail

namespace IndependentAudit
#print axioms Tail.field_dir
#print axioms Tail.axis_dir
#print axioms Tail.field_solenoidal
#print axioms Tail.field_transport
#print axioms Tail.axis_second
#print axioms Tail.field_laplacian
#print axioms Tail.radial_smooth_at
#print axioms Tail.radial_diff
#print axioms Tail.radial_diff_second
#print axioms Tail.trial_smooth
#print axioms Tail.trial_time
#print axioms Tail.trial_div
#print axioms Tail.actual_residual
#print axioms Tail.transport_bound
#print axioms Tail.actual_bound
end IndependentAudit
