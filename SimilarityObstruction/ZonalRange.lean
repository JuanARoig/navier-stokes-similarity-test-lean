import SimilarityObstruction.PolarPair

/-!
# Range of two latitude couplings on an annulus

For the degree 6 and 10 poloidal radial amplitudes v,w, the angular integral
against the degree 19 toroidal field has the form A (f + r f') + T f, up to
the normalization and 1/r. This file works with the latitude kernels and
the solenoidal tangent law. It does not claim realization of a full PDE
solution or a smooth extension through the endpoints.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace IndependentAudit.Tail.Mode

def zonalRadial (v w : ℝ) := (-6103/35260)*v + (-29835/580027)*w

/-- The second row contains the tangent coefficients divided by L(L+1). -/
def zonalPrimitive (v w : ℝ) := (323/3526)*v + (17442/580027)*w

def zonalTangent (v w : ℝ → ℝ) (r : ℝ) :=
  zonalPrimitive (2*v r + r*deriv v r) (2*w r + r*deriv w r)

theorem zonal_projection (v w : ℝ → ℝ) (r f df : ℝ) :
    (∫ x in (-1:ℝ)..1, polarKernel zonal6 zonal6' zonal6''
      (v r*(f+r*df)) (((2*v r+r*deriv v r)/42)*f) x) +
    (∫ x in (-1:ℝ)..1, polarKernel zonal10 zonal10' zonal10''
      (w r*(f+r*df)) (((2*w r+r*deriv w r)/110)*f) x) =
    (zonalRadial (v r) (w r)*(f+r*df) + zonalTangent v w r*f)*polarNorm := by
  rw [cross_zonal6,cross_zonal10]
  unfold zonalRadial zonalTangent zonalPrimitive
  ring

def recoverSix (a b : ℝ) :=
  ((17442/580027)*a + (29835/580027)*b)/(-2520369/5112938005)

def recoverTen (a b : ℝ) :=
  ((-323/3526)*a - (6103/35260)*b)/(-2520369/5112938005)

theorem zonal_inverse (a b : ℝ) :
    zonalRadial (recoverSix a b) (recoverTen a b) = a ∧
    zonalPrimitive (recoverSix a b) (recoverTen a b) = b := by
  unfold zonalRadial zonalPrimitive recoverSix recoverTen
  constructor <;> ring

theorem zonal_flux {v w : ℝ → ℝ} {r : ℝ} (hv : DifferentiableAt ℝ v r)
    (hw : DifferentiableAt ℝ w r) :
    HasDerivAt (fun s => s^2*zonalPrimitive (v s) (w s)) (r*zonalTangent v w r) r := by
  convert! ((hasDerivAt_id' r).pow 2).mul
    ((hv.hasDerivAt.const_mul (323/3526)).add (hw.hasDerivAt.const_mul (17442/580027))) using 1
  simp only [Pi.pow_apply,Pi.add_apply,zonalPrimitive,zonalTangent]
  ring

/-- Radial values are zero at both endpoints. Derivatives here are ordinary
derivatives, including at the endpoints. No condition on the exterior. -/
def ZonalRealizes (L R : ℝ) (A T v w : ℝ → ℝ) : Prop :=
  v L = 0 ∧ w L = 0 ∧ v R = 0 ∧ w R = 0 ∧ ∀ r ∈ Icc L R,
    DifferentiableAt ℝ v r ∧ DifferentiableAt ℝ w r ∧
    zonalRadial (v r) (w r) = A r ∧ zonalTangent v w r = T r

/-- For prescribed continuous tangent coefficient and differentiable radial
coefficient vanishing at the endpoints, there is just one moment constraint. -/
theorem zonal_range {L R : ℝ} (hL : 0 < L) (hR : L ≤ R)
    {A T : ℝ → ℝ} (hA : Differentiable ℝ A) (hT : Continuous T)
    (ha : A L = 0) (hb : A R = 0) :
    (∃ v w, ZonalRealizes L R A T v w) ↔ (∫ r in L..R, r*T r) = 0 := by
  have hc : Continuous (fun r => r*T r) := by fun_prop
  constructor
  · rintro ⟨v,w,vl,wl,vr,wr,h⟩
    have hd (r : ℝ) (hr : r ∈ Icc L R) :
        HasDerivAt (fun s => s^2*zonalPrimitive (v s) (w s)) (r*T r) r := by
      obtain ⟨hv,hw,_,ht⟩ := h r hr
      rw [← ht]
      exact zonal_flux hv hw
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr => hd r (by rwa [uIcc_of_le hR] at hr)) (hc.intervalIntegrable L R)]
    simp [vl,wl,vr,wr,zonalPrimitive]
  · intro hz
    let P (r : ℝ) := ∫ s in L..r, s*T s
    let B (r : ℝ) := P r / r^2
    let v (r : ℝ) := recoverSix (A r) (B r)
    let w (r : ℝ) := recoverTen (A r) (B r)
    have hl : B L = 0 := by simp [B,P]
    have hr : B R = 0 := by simp [B,P,hz]
    refine ⟨v,w,?_,?_,?_,?_,?_⟩
    · simp [v,recoverSix,ha,hl]
    · simp [w,recoverTen,ha,hl]
    · simp [v,recoverSix,hb,hr]
    · simp [w,recoverTen,hb,hr]
    intro r h
    have hp : 0 < r := hL.trans_le h.1
    have hn : r ≠ 0 := hp.ne'
    have hP : HasDerivAt P (r*T r) r :=
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable L r)
        hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    have hB : DifferentiableAt ℝ B r :=
      hP.differentiableAt.div (by fun_prop) (pow_ne_zero 2 hn)
    have hv : DifferentiableAt ℝ v r := by unfold v recoverSix; fun_prop
    have hw : DifferentiableAt ℝ w r := by unfold w recoverTen; fun_prop
    refine ⟨hv,hw,(zonal_inverse _ _).1,?_⟩
    have he : P =ᶠ[𝓝 r] (fun s => s^2*zonalPrimitive (v s) (w s)) := by
      filter_upwards [eventually_gt_nhds hp] with s hs
      dsimp only [v,w]
      rw [(zonal_inverse _ _).2]
      exact (mul_div_cancel₀ (P s) (pow_ne_zero 2 hs.ne')).symm
    exact mul_left_cancel₀ hn ((zonal_flux hv hw).unique (hP.congr_of_eventuallyEq he.symm))

end IndependentAudit.Tail.Mode
