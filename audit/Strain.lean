import CurlJoin

/-! A nontrivial axisymmetric core with exact pressure. It is used on a ball. -/
noncomputable section
open Breakdown Breakdown.Periodic IndependentAudit.Plane
open scoped ContDiff Topology
namespace IndependentAudit.Tail.Mode

def strain (b : ℝ) (x : Space) := triple (b*x 0) (b*x 1) (-2*b*x 2)
def strainP (b : ℝ) (x : Space) :=
  (-(b+b^2)/2)*((x 0)^2+(x 1)^2) + (b-2*b^2)*(x 2)^2
def stream (b : ℝ) (x : Space) :=
  (b*x 1*x 2) • unitVector 0 - (b*x 0*x 2) • unitVector 1

theorem strain_regular (b : ℝ) : Smooth (strain b) ∧ Smooth (strainP b) ∧ Smooth (stream b) := by
  unfold strain triple strainP stream Smooth
  refine ⟨?_,?_,?_⟩ <;> fun_prop

theorem stream_curl (b : ℝ) : curlAt (stream b) = strain b := by
  funext x
  have d (i : Fin 3) := (EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).hasFDerivAt (x := x)
  have h := ((((d 1).const_mul b).mul (d 2)).smul_const (unitVector 0)).sub
    ((((d 0).const_mul b).mul (d 2)).smul_const (unitVector 1))
  rw [curl_triple]
  unfold partialAt stream strain
  erw [h.fderiv]
  simp [unitVector]
  congr 1
  ring

theorem strain_deriv (b : ℝ) (x v : Space) :
    fderiv ℝ (strain b) x v = strain b v := by
  have d (i : Fin 3) := (EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).hasFDerivAt (x := x)
  have h := ((((d 0).const_mul b).smul_const (unitVector 0)).add
    (((d 1).const_mul b).smul_const (unitVector 1))).add
      (((d 2).const_mul (-2*b)).smul_const (unitVector 2))
  exact DFunLike.congr_fun h.fderiv v

theorem strain_lap (b : ℝ) (x : Space) : sumSecondPartialsAt (strain b) x = 0 := by
  unfold sumSecondPartialsAt
  apply Finset.sum_eq_zero
  intro i _
  rw [second_dir (strain_regular b).1]
  have h : dir (unitVector i) (strain b) = fun _ => strain b (unitVector i) :=
    funext fun y => strain_deriv b y _
  simp [h,show dir (unitVector i) (fun _ => strain b (unitVector i)) x = 0 by simp [dir]]

theorem strain_solves (b s : ℝ) (x : Space) :
    divergenceAt (strain b) x = 0 ∧
    SimilarityResidual (fun _ => strain b) (fun _ => strainP b) s x = 0 := by
  have d (i : Fin 3) := (EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).hasFDerivAt (x := x)
  have h := ((((d 0).pow 2).add ((d 1).pow 2)).const_mul (-(b+b^2)/2)).add
    (((d 2).pow 2).const_mul (b-2*b^2))
  constructor
  · rw [← stream_curl]
    exact curl_div (strain_regular b).2.2 x
  unfold SimilarityResidual advectionAt gradientAt
  simp only [deriv_const,strain_lap,strain_deriv,Fin.sum_univ_three]
  unfold strainP
  erw [h.fderiv]
  ext i
  fin_cases i <;> simp [strain,triple,unitVector] <;> ring

end IndependentAudit.Tail.Mode

namespace IndependentAudit
#print axioms Tail.Mode.strain_regular
#print axioms Tail.Mode.stream_curl
#print axioms Tail.Mode.strain_deriv
#print axioms Tail.Mode.strain_lap
#print axioms Tail.Mode.strain_solves
end IndependentAudit
