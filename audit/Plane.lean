import Breakdown.Defs

/-!
# Exact interpolation of a horizontal trace

The proof uses the authors' Cartesian divergence and similarity residual.
All identities asserted only on a plane remain distinct from the global
profile equation. No decay, nontriviality or error estimate is inferred.
-/

noncomputable section
open scoped ContDiff
open Breakdown
namespace IndependentAudit.Plane

abbrev Smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Space → E) :=
  ContDiff ℝ ∞ f

def dir (v : Space) (f : Space → Space) (x : Space) := fderiv ℝ f x v
def height (z : ℝ) (x : Space) := x 2 - z

def extend (z : ℝ) (f g : Space → Space) (x : Space) :=
  f x + height z x • g x

theorem height_deriv (z : ℝ) (x : Space) :
    HasFDerivAt (height z) (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.sub_const z

theorem height_smooth (z : ℝ) : Smooth (height z) :=
  (EuclideanSpace.proj (𝕜 := ℝ) 2 : Space →L[ℝ] ℝ).contDiff.sub contDiff_const

variable {f g : Space → Space} {x : Space} {z : ℝ}

theorem extend_smooth (z : ℝ) (hf : Smooth f) (hg : Smooth g) :
    Smooth (extend z f g) := hf.add ((height_smooth z).smul hg)

theorem dir_smooth (v : Space) (hf : Smooth f) : Smooth (dir v f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem dir_extend (z : ℝ) (hf : Smooth f) (hg : Smooth g) (v : Space) :
    dir v (extend z f g) = fun y => extend z (dir v f) (dir v g) y + v 2 • g y := by
  funext y
  have h := ((hf.differentiable (by simp) y).hasFDerivAt.add
    ((height_deriv z y).smul (hg.differentiable (by simp) y).hasFDerivAt)).fderiv
  change _ = (dir v f y + height z y • dir v g y) + v 2 • g y
  rw [add_assoc]
  exact DFunLike.congr_fun h v

theorem dir_at (hf : Smooth f) (hg : Smooth g) (hx : x 2 = z) (v : Space) :
    dir v (extend z f g) x = dir v f x + v 2 • g x := by
  rw [dir_extend z hf hg]
  simp [extend, height, hx]

theorem second_dir (hf : Smooth f) (v x : Space) :
    iteratedFDeriv ℝ 2 f x ![v,v] = dir v (dir v f) x := by
  rw [iteratedFDeriv_two_apply]
  have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  change fderiv ℝ (fderiv ℝ f) x v v = fderiv ℝ (fun y => fderiv ℝ f y v) x v
  rw [fderiv_clm_apply hd (differentiableAt_const v)]
  simp

theorem second_at (hf : Smooth f) (hg : Smooth g) (hx : x 2 = z) (v : Space) :
    dir v (dir v (extend z f g)) x =
      dir v (dir v f) x + v 2 • dir v g x + v 2 • dir v g x := by
  rw [dir_extend z hf hg]
  have hf' := dir_smooth v hf
  have hg' := dir_smooth v hg
  have h := (((extend_smooth z hf' hg').differentiable (by simp) x).hasFDerivAt.add
    ((hg.differentiable (by simp) x).hasFDerivAt.const_smul (v 2))).fderiv
  rw [← dir_at hf' hg' hx]
  exact DFunLike.congr_fun h v

theorem lap_at (hf : Smooth f) (hg : Smooth g) (hx : x 2 = z) :
    sumSecondPartialsAt (extend z f g) x =
      sumSecondPartialsAt f x + dir (unitVector 2) g x + dir (unitVector 2) g x := by
  unfold sumSecondPartialsAt
  simp only [second_dir (extend_smooth z hf hg), second_at hf hg hx, second_dir hf,
    Fin.sum_univ_three]
  simp [unitVector, EuclideanSpace.single, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, add_assoc]

theorem div_extend (z : ℝ) (hf : Smooth f) (hg : Smooth g) (x : Space) :
    divergenceAt (extend z f g) x =
      divergenceAt f x + height z x * divergenceAt g x + g x 2 := by
  unfold divergenceAt
  change ∑ i : Fin 3, dir (unitVector i) (extend z f g) x i = _
  simp only [dir_extend z hf hg]
  simp only [Fin.sum_univ_three, extend, dir]
  simp [unitVector, EuclideanSpace.single, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  ring

abbrev e := unitVector 2

@[simp]
theorem e_last : e 2 = 1 := by simp [e, unitVector, EuclideanSpace.single]

def project (z : ℝ) (y : Space) := y - height z y • e
def flat (z : ℝ) (f : Space → Space) := f ∘ project z
def normal (p : Space → ℝ) (y : Space) := p y • e

theorem proj_smooth (z : ℝ) : Smooth (project z) :=
  contDiff_id.sub ((height_smooth z).smul contDiff_const)

theorem flat_smooth (z : ℝ) (hf : Smooth f) : Smooth (flat z f) := hf.comp (proj_smooth z)

theorem normal_smooth {p : Space → ℝ} (hp : Smooth p) : Smooth (normal p) :=
  hp.smul contDiff_const

theorem proj_at (hx : x 2 = z) : project z x = x := by
  simp [project, height, hx]

theorem proj_last (z : ℝ) (x : Space) : project z x 2 = z := by
  simp [project, height]

theorem dir_flat (z : ℝ) (hf : Smooth f) (v x : Space) :
    dir v (flat z f) x = dir (v - v 2 • e) f (project z x) := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) x).sub ((height_deriv z x).smul_const e)
  exact DFunLike.congr_fun (((hf.differentiable (by simp) (project z x)).hasFDerivAt.comp
    x h).fderiv) v

theorem dir_vertical (z : ℝ) (hf : Smooth f) (x : Space) :
    dir e (flat z f) x = 0 := by
  rw [dir_flat z hf]
  simp [dir]

theorem div_project (z : ℝ) (hf : Smooth f) (x : Space) :
    divergenceAt (flat z f) (project z x) = divergenceAt (flat z f) x := by
  unfold divergenceAt
  apply Finset.sum_congr rfl
  intro i _
  change dir (unitVector i) (flat z f) (project z x) i =
    dir (unitVector i) (flat z f) x i
  rw [dir_flat z hf, dir_flat z hf, proj_at (proj_last z x)]

theorem div_normal (z : ℝ) {p : Space → ℝ} (hp : Smooth p) (x : Space) :
    divergenceAt (flat z (normal p)) x = 0 := by
  have h (v : Space) : dir v (normal p) (project z x) =
      (fderiv ℝ p (project z x) v) • e :=
    DFunLike.congr_fun (((hp.differentiable (by simp) (project z x)).hasFDerivAt.smul_const e).fderiv) v
  change ∑ i : Fin 3, dir (unitVector i) (flat z (normal p)) x i = 0
  rw [Fin.sum_univ_three, dir_vertical z (normal_smooth hp), dir_flat z (normal_smooth hp),
    dir_flat z (normal_smooth hp), h, h]
  simp [e, unitVector, EuclideanSpace.single, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide]

theorem div_smooth (hf : Smooth f) : Smooth (divergenceAt f) := by
  have h (i : Fin 3) : Smooth (fun y => dir (unitVector i) f y i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (dir_smooth _ hf)
  unfold divergenceAt
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

theorem lap_smooth (hf : Smooth f) : Smooth (sumSecondPartialsAt f) := by
  have h (i : Fin 3) := dir_smooth (unitVector i) (dir_smooth (unitVector i) hf)
  unfold sumSecondPartialsAt
  simp only [Fin.sum_univ_three, second_dir hf]
  exact ((h 0).add (h 1)).add (h 2)

theorem pressure_at {p : Space → ℝ} (hp : Smooth p) (hx : x 2 = z) :
    gradientAt (fun y => height z y * p y) x = p x • e := by
  have h := ((height_deriv z x).mul (hp.differentiable (by simp) x).hasFDerivAt).fderiv
  unfold gradientAt
  erw [h]
  simp [e, unitVector, height, hx, EuclideanSpace.single]


def correction (z d : ℝ) (f : Space → Space) :=
  flat z (normal (fun y => -divergenceAt (flat z f) y / d))

theorem scalar_smooth (z d : ℝ) (hf : Smooth f) :
    Smooth (fun y => -divergenceAt (flat z f) y / d) :=
  (div_smooth (flat_smooth z hf)).neg.div_const d

theorem corr_smooth (z d : ℝ) (hf : Smooth f) :
    Smooth (correction z d f) :=
  flat_smooth _ (normal_smooth (scalar_smooth _ _ hf))

theorem corr_last (z d : ℝ) (hf : Smooth f) (x : Space) :
    correction z d f x 2 = -divergenceAt (flat z f) x / d := by
  change ((-divergenceAt (flat z f) (project z x) / d) • e) 2 = _
  rw [div_project z hf]
  simp

theorem corr_div (z d : ℝ) (hf : Smooth f) (x : Space) :
    divergenceAt (correction z d f) x = 0 :=
  div_normal _ (scalar_smooth _ _ hf) _

def field (z : ℝ) (f h : Space → Space) :=
  extend z (flat z f) (extend z (correction z 1 f)
    (extend z (flat z h) (correction z 3 h)))

theorem field_smooth (z : ℝ) (hf : Smooth f) (hg : Smooth g) :
    Smooth (field z f g) :=
  extend_smooth _ (flat_smooth _ hf) (extend_smooth _ (corr_smooth _ _ hf)
    (extend_smooth _ (flat_smooth _ hg) (corr_smooth _ _ hg)))

theorem field_div (z : ℝ) (hf : Smooth f) (hg : Smooth g)
    (ht : ∀ y, g y 2 = 0) (x : Space) :
    divergenceAt (field z f g) x = 0 := by
  have hs := extend_smooth z (flat_smooth z hg) (corr_smooth z 3 hg)
  have hv : flat z g x 2 = 0 := ht (project z x)
  unfold field
  rw [div_extend z (flat_smooth z hf) (extend_smooth _ (corr_smooth z 1 hf) hs),
    div_extend z (corr_smooth z 1 hf) hs,
    div_extend z (flat_smooth z hg) (corr_smooth z 3 hg),
    corr_div z 1 hf, corr_div z 3 hg]
  simp [extend, hv, corr_last z 1 hf, corr_last z 3 hg]
  ring

def base (z : ℝ) (f : Space → Space) :=
  extend z (flat z f) (correction z 1 f)

theorem base_smooth (z : ℝ) (hf : Smooth f) : Smooth (base z f) :=
  extend_smooth _ (flat_smooth _ hf) (corr_smooth _ _ hf)

theorem field_lap (hf : Smooth f) (hg : Smooth g) (hx : x 2 = z) :
    sumSecondPartialsAt (field z f g) x = sumSecondPartialsAt (base z f) x + g x + g x := by
  have hs := extend_smooth z (flat_smooth z hg) (corr_smooth z 3 hg)
  unfold field base
  rw [lap_at (flat_smooth z hf) (extend_smooth _ (corr_smooth z 1 hf) hs) hx,
      lap_at (flat_smooth z hf) (corr_smooth z 1 hf) hx,
      dir_at (corr_smooth z 1 hf) hs hx]
  change _ + (dir e _ _ + e 2 • _) + (dir e _ _ + e 2 • _) = _
  rw [e_last]
  simp [extend, height, hx, flat, proj_at hx]
  abel

theorem field_dir (hf : Smooth f) (hg : Smooth g) (hx : x 2 = z) (v : Space) :
    dir v (field z f g) x = dir v (base z f) x := by
  have hs := extend_smooth z (flat_smooth z hg) (corr_smooth z 3 hg)
  unfold field base
  rw [dir_at (flat_smooth z hf) (extend_smooth _ (corr_smooth z 1 hf) hs) hx,
    dir_at (flat_smooth z hf) (corr_smooth z 1 hf) hx]
  simp [extend, height, hx]

def force (u : Space → Space) (y : Space) :=
  (1 / 2 : ℝ) • u y + (1 / 2 : ℝ) • dir y u y -
    sumSecondPartialsAt u y + dir (u y) u y

theorem force_smooth (hf : Smooth f) : Smooth (force f) := by
  have hd := hf.fderiv_right (m := ∞) (by simp)
  exact ((((contDiff_const (c := (1 / 2 : ℝ))).smul hf).add ((contDiff_const (c := (1 / 2 : ℝ))).smul (hd.clm_apply contDiff_id))).sub
    (lap_smooth hf)).add (hd.clm_apply hf)

def tangent (b : Space → Space) (y : Space) :=
  (1 / 2 : ℝ) • (b y - b y 2 • e)

theorem tangent_smooth (hf : Smooth f) : Smooth (tangent f) :=
  (contDiff_const (c := (1 / 2 : ℝ))).smul (hf.sub (normal_smooth
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp hf)))

theorem tangent_last (f : Space → Space) (y : Space) : tangent f y 2 = 0 := by
  simp [tangent]

theorem trace_value (f g : Space → Space) (hx : x 2 = z) :
    field z f g x = f x ∧ base z f x = f x := by
  simp [field, base, extend, height, hx, flat, proj_at hx]

theorem residual_at (hf : Smooth f) (hg : Smooth g) (hx : x 2 = z)
    {p : Space → ℝ} (hp : Smooth p) (s : ℝ) :
    SimilarityResidual (fun _ => field z f g) (fun _ y => height z y * p y) s x =
      force (base z f) x - g x - g x + p x • e := by
  have hv := (trace_value f g hx).1.trans (trace_value f g hx).2.symm
  unfold SimilarityResidual advectionAt
  dsimp only
  rw [deriv_const, zero_add, hv, field_lap hf hg hx, pressure_at hp hx]
  have he (v : Space) : fderiv ℝ (field z f g) x v = fderiv ℝ (base z f) x v :=
    field_dir hf hg hx v
  rw [he, he]
  unfold force dir
  abel

/-- Every smooth field prescribed on one horizontal section admits a smooth
solenoidal extension with the exact stationary similarity equation on the
section. The construction can grow cubically with height. In particular,
it provides neither a decaying solution nor a bound on the full defect. -/
theorem trace_extension (z : ℝ) (hf : Smooth f) :
    ∃ (u : Space → Space) (p : Space → ℝ), Smooth u ∧ Smooth p ∧
      (∀ y, divergenceAt u y = 0) ∧
      ∀ y, y 2 = z → u y = f y ∧ p y = 0 ∧
        ∀ s : ℝ, SimilarityResidual (fun _ => u) (fun _ => p) s y = 0 := by
  let b := force (base z f)
  have hb : Smooth b := force_smooth (base_smooth z hf)
  have hg := tangent_smooth hb
  let p := fun y => -(b y 2)
  have hp : Smooth p :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp hb).neg
  refine ⟨field z f (tangent b), fun y => height z y * p y, field_smooth z hf hg,
    (height_smooth z).mul hp, field_div z hf hg (tangent_last b), ?_⟩
  intro y hy
  refine ⟨(trace_value _ _ hy).1, by simp [height, hy], ?_⟩
  intro s
  rw [residual_at hf hg hy hp]
  change b y - tangent b y - tangent b y + p y • e = 0
  unfold tangent p
  module

end IndependentAudit.Plane

namespace IndependentAudit
#print axioms Plane.height_deriv
#print axioms Plane.height_smooth
#print axioms Plane.extend_smooth
#print axioms Plane.dir_smooth
#print axioms Plane.dir_extend
#print axioms Plane.dir_at
#print axioms Plane.second_dir
#print axioms Plane.second_at
#print axioms Plane.lap_at
#print axioms Plane.div_extend
#print axioms Plane.e_last
#print axioms Plane.proj_smooth
#print axioms Plane.flat_smooth
#print axioms Plane.normal_smooth
#print axioms Plane.proj_at
#print axioms Plane.proj_last
#print axioms Plane.dir_flat
#print axioms Plane.dir_vertical
#print axioms Plane.div_project
#print axioms Plane.div_normal
#print axioms Plane.div_smooth
#print axioms Plane.lap_smooth
#print axioms Plane.pressure_at
#print axioms Plane.scalar_smooth
#print axioms Plane.corr_smooth
#print axioms Plane.corr_last
#print axioms Plane.corr_div
#print axioms Plane.field_smooth
#print axioms Plane.field_div
#print axioms Plane.base_smooth
#print axioms Plane.field_lap
#print axioms Plane.field_dir
#print axioms Plane.force_smooth
#print axioms Plane.tangent_smooth
#print axioms Plane.tangent_last
#print axioms Plane.trace_value
#print axioms Plane.residual_at
#print axioms Plane.trace_extension
end IndependentAudit
