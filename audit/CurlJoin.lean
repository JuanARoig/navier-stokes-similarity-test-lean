import Plane
import Breakdown.Torus.StatementsCutoff

/-! Regularize a vector potential before differentiating. Work in Cartesian
coordinates and use the pinned definitions of curl, divergence and momentum. -/
noncomputable section
open Breakdown Breakdown.Periodic IndependentAudit.Plane
open scoped ContDiff Topology
namespace IndependentAudit.Tail.Mode

def triple (a b c : ℝ) : Space := a • unitVector 0 + b • unitVector 1 + c • unitVector 2

theorem triple_val (a b c : ℝ) :
    triple a b c 0 = a ∧ triple a b c 1 = b ∧ triple a b c 2 = c := by
  simp [triple,unitVector]

theorem curl_triple (v : Space → Space) (x : Space) :
    curlAt v x = triple (partialAt v 1 2 x - partialAt v 2 1 x)
      (partialAt v 2 0 x - partialAt v 0 2 x) (partialAt v 0 1 x - partialAt v 1 0 x) := by
  ext i
  fin_cases i <;> simp [triple,unitVector,curlAt]

abbrev Joint {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → Space → E) := ContDiff ℝ ∞ (Function.uncurry f)

theorem joint_slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Space → E} (h : Joint f) (s : ℝ) : Smooth (f s) :=
  h.comp (show ContDiff ℝ ∞ (fun x : Space => (s,x)) by fun_prop)

theorem joint_curl {f : ℝ → Space → Space} (h : Joint f) :
    Joint (fun s => curlAt (f s)) := by
  have hi (i j : Fin 3) : ContDiff ℝ ∞ (fun q : ℝ × Space => partialAt (f q.1) i j q.2) := by
    have he : (fun q : ℝ × Space => partialAt (f q.1) i j q.2) =
        fun q => (fderiv ℝ (Function.uncurry f) q (0,unitVector i)) j := by
      funext q
      have hd := (h.differentiable (by simp) q).hasFDerivAt
      have hm := (hasFDerivAt_const (F := ℝ) q.1 q.2 (𝕜 := ℝ)).prodMk (hasFDerivAt_id q.2)
      have hc := hd.comp q.2 hm
      unfold partialAt
      erw [hc.fderiv]
      rfl
    rw [he]
    exact (EuclideanSpace.proj (𝕜 := ℝ) j : Space →L[ℝ] ℝ).contDiff.comp
      ((h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
  change ContDiff ℝ ∞ (fun q : ℝ × Space => curlAt (f q.1) q.2)
  simp only [curl_triple,triple]
  exact ((((hi 1 2).sub (hi 2 1)).smul contDiff_const).add
    (((hi 2 0).sub (hi 0 2)).smul contDiff_const)).add
      (((hi 0 1).sub (hi 1 0)).smul contDiff_const)

theorem curl_div {v : Space → Space} (hv : Smooth v) (x : Space) :
    divergenceAt (curlAt v) x = 0 := by
  let D := fderiv ℝ (fderiv ℝ v) x
  have hp (i j : Fin 3) :
      HasFDerivAt (partialAt v i j)
        ((EuclideanSpace.proj (𝕜 := ℝ) j : Space →L[ℝ] ℝ).comp
          (D.flip (unitVector i))) x := by
    have hd := ((hv.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
    have a := hd.clm_apply (hasFDerivAt_const (unitVector i) x)
    have b := (EuclideanSpace.proj (𝕜 := ℝ) j : Space →L[ℝ] ℝ).hasFDerivAt.comp x a
    simpa [partialAt,Function.comp_def,D] using! b
  have hc := ((((hp 1 2).sub (hp 2 1)).smul_const (unitVector 0)).add
    (((hp 2 0).sub (hp 0 2)).smul_const (unitVector 1))).add
      (((hp 0 1).sub (hp 1 0)).smul_const (unitVector 2))
  have hs : IsSymmSndFDerivAt ℝ v x :=
    hv.contDiffAt.isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  have hd (i j : Fin 3) : D (unitVector i) (unitVector j) = D (unitVector j) (unitVector i) :=
    hs _ _
  rw [show curlAt v = _ from funext (curl_triple v)]
  unfold divergenceAt triple
  erw [hc.fderiv]
  simp [Fin.sum_univ_three,unitVector] at hd ⊢
  rw [hd 0 1,hd 0 2,hd 1 2]
  ring

end IndependentAudit.Tail.Mode

namespace IndependentAudit
#print axioms Tail.Mode.triple_val
#print axioms Tail.Mode.curl_triple
#print axioms Tail.Mode.joint_slice
#print axioms Tail.Mode.joint_curl
#print axioms Tail.Mode.curl_div
end IndependentAudit
