import Interior
import Angular

/-! Cartesian exterior potentials for finite harmonic expansions.
The primary toroidal identity is proved by differentiation away from zero. -/
noncomputable section
open Breakdown Breakdown.Periodic IndependentAudit.Plane
open scoped ContDiff Topology
namespace IndependentAudit.Tail.Mode

def radialStream (H : ℝ → ℝ) (x : Space) :=
  (H (‖x‖^2) * (-(w x ^ 19).re / 19)) • x

theorem stream_derivative {H : ℝ → ℝ} {x : Space} (h : DifferentiableAt ℝ H (‖x‖^2))
    (i : Fin 3) : fderiv ℝ (radialStream H) x (unitVector i) =
      (H (‖x‖^2) * (-(w x ^ 19).re / 19)) • unitVector i +
      ((2*deriv H (‖x‖^2)*x i)* (-(w x ^ 19).re / 19) +
         H (‖x‖^2)*(-(w x^18*w (unitVector i)).re)) • x := by
  have hd := h.hasDerivAt.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hp := Complex.reCLM.hasFDerivAt.comp x ((w.hasFDerivAt (x := x)).pow 19)
  have hs := (hd.mul (hp.neg.mul_const (19:ℝ)⁻¹)).smul (hasFDerivAt_id x)
  simp only [div_eq_mul_inv]
  apply (DFunLike.congr_fun hs.fderiv (unitVector i)).trans
  norm_num [unitVector,EuclideanSpace.inner_single_right,two_smul,Complex.mul_re]
  module

theorem primary_curl {H : ℝ → ℝ} {x : Space} (h : DifferentiableAt ℝ H (‖x‖^2)) :
    curlAt (radialStream H) x = H (‖x‖^2) • A x := by
  have h₀ : w (unitVector 0) = 1 := by simp [unitVector,w]
  have h₁ : w (unitVector 1) = Complex.I := by simp [unitVector,w]
  have h₂ : w (unitVector 2) = 0 := by simp [unitVector,w]
  have hr : (w x).re = x 0 := by simp [w]
  have hi : (w x).im = x 1 := by simp [w]
  have hz : z x = ↑(x 2) := by simp [z]
  rw [curl_triple]
  simp only [partialAt,stream_derivative h,h₀,h₁,h₂,A,poly,L,V,hz]
  have h19 : w x ^ 19 = w x ^ 18 * w x := pow_succ _ _
  ext i
  fin_cases i <;> simp [triple,h19,Complex.mul_re,Complex.mul_im,hr,hi,unitVector] <;> ring

def rayTerm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (shape : Space → E) (n : ℕ) (freq c d : ℝ) (s : ℝ) (x : Space) :=
  let t := freq*(s-Real.log (‖x‖^2))
  ((c*Real.cos t+d*Real.sin t)/‖x‖^n) • shape (‖x‖⁻¹ • x)

theorem ray_regular {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℝ}
    (ha : 0 < a) {shape : Space → E} (h : Smooth shape) (n : ℕ) (freq c d : ℝ) :
    OuterRegular a (rayTerm shape n freq c d) := by
  intro q hq
  have hx : q.2 ≠ 0 := by
    intro he
    simp [he] at hq
    exact (not_le_of_gt ha) hq
  have ht : 0 < ‖q.2‖ := norm_pos_iff.mpr hx
  have hs : ContDiffAt ℝ ∞ (fun p : ℝ × Space => p.2) q := contDiff_snd.contDiffAt
  have hn : ContDiffAt ℝ ∞ (fun p : ℝ × Space => ‖p.2‖) q := hs.norm ℝ hx
  unfold Function.uncurry rayTerm
  dsimp only
  unfold Smooth at h
  fun_prop (disch := first | positivity | assumption)

structure RayData (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  shape : Space → E
  regular : Smooth shape
  falloff : ℕ
  freq : ℝ
  cosine : ℝ
  sine : ℝ

def raySum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (D : Fin n → RayData E) (s : ℝ) (x : Space) :=
  ∑ i, rayTerm (D i).shape (D i).falloff (D i).freq (D i).cosine (D i).sine s x

theorem raySum_regular {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {a : ℝ} (ha : 0 < a) (D : Fin n → RayData E) : OuterRegular a (raySum D) := by
  intro q hq
  exact ContDiffAt.sum (s := Finset.univ) (fun i _ => ray_regular ha (D i).regular (D i).falloff
    (D i).freq (D i).cosine (D i).sine q hq)

theorem finite_join {a b : ℝ} (ha : 0 < a) (hab : a < b) (d : ℝ) {n m : ℕ}
    (D : Fin n → RayData Space) (P : Fin m → RayData ℝ) :
    Joint (joined a b d (raySum D)) ∧ Joint (joinedP a b d (raySum P)) ∧
    ∀ s x, divergenceAt (joined a b d (raySum D) s) x = 0 :=
  join_regular hab d (raySum_regular ha D) (raySum_regular ha P)

end IndependentAudit.Tail.Mode

namespace IndependentAudit
#print axioms Tail.Mode.stream_derivative
#print axioms Tail.Mode.primary_curl
#print axioms Tail.Mode.ray_regular
#print axioms Tail.Mode.raySum_regular
#print axioms Tail.Mode.finite_join
end IndependentAudit
