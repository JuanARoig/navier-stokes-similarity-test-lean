import SimilarityObstruction.PairCost

/-! A second interaction mechanism. The primary component changes sign
after a rotation by π/19. Orders 0 and 38 are invariant under this shift.
The odd part of advection then changes exactly linearly. -/
noncomputable section
open Breakdown IndependentAudit.Plane
open scoped InnerProductSpace
namespace IndependentAudit.Tail.Mode

/-- In a moving frame the value vector and one column of its derivative
are decomposed into the two signs. The perturbations v and d are even. -/
theorem companion_transfer (a b c g v d : Fin 3 → ℝ) (t : ℝ) :
    ((∑ i, (a i+b i+t*v i)*(c i+g i+t*d i)) -
     (∑ i, (a i-b i+t*v i)*(c i-g i+t*d i)))/2 =
    (∑ i, (a i*g i+b i*c i)) + t*(∑ i, (v i*g i+b i*d i)) := by
  rw [← Finset.sum_sub_distrib,Finset.sum_div,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Use the actual advection operator and any three directions giving
the stated expansion of the velocity. -/
theorem advection_frame (V : Space → Space) (x : Space)
    (e : Space →ₗ[ℝ] ℝ) (b : Fin 3 → Space) (v g : Fin 3 → ℝ)
    (hv : V x = ∑ i, v i • b i)
    (hg : ∀ i, e (fderiv ℝ V x (b i)) = g i) :
    e (advectionAt V x) = ∑ i, v i*g i := by
  unfold advectionAt
  rw [hv]
  simp only [map_sum,map_smul,smul_eq_mul,hg]

theorem companion_square (F H Q t : ℝ) :
    (F+t*H+t^2*Q)^2 =
      F^2+t*(2*F*H)+t^2*(H^2+2*F*Q)+t^3*(2*H*Q)+t^4*Q^2 := by ring

/-- Separate the two signs without dropping the even nonlinear cost.
Here Q is the perturbation's self-advection. -/
theorem companion_split (F G H K Q t : ℝ) :
    ((F+G+t*(H+K)+t^2*Q)^2+(F-G+t*(H-K)+t^2*Q)^2)/2 =
    (F+t*H+t^2*Q)^2+(G+t*K)^2 := by ring

theorem companion_momentum {W V : ℝ → Space → Space} {p q : ℝ → Space → ℝ}
    (hw : Joint W) (hv : Joint V) (hp : Joint p) (hq : Joint q)
    (s : ℝ) (x : Space) (e : Space →ₗ[ℝ] ℝ) :
    let F := e (SimilarityResidual W p s x)
    let H := e (updateLinear W V q s x)
    let Q := e (advectionAt (V s) x)
    (e (SimilarityResidual (W+V) (p+q) s x))^2 =
      F^2+2*F*H+(H^2+2*F*Q)+2*H*Q+Q^2 := by
  dsimp only
  rw [update_exact hw hv hp hq,map_add,map_add]
  ring

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The linearized cost ball is centered at -b in the metric of the
normal equations. The minimum signed transfer is attained opposite k. -/
theorem companion_optimal (b k : E) (hk : k ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    let x := (-(r/‖k‖)) • k - b
    ‖x+b‖ = r ∧ inner ℝ k x = -r*‖k‖-inner ℝ k b ∧
    ∀ y, ‖y+b‖ ≤ r → inner ℝ k x ≤ inner ℝ k y := by
  have hn := norm_pos_iff.mpr hk
  have h : inner ℝ k ((-(r/‖k‖)) • k - b) = -r*‖k‖-inner ℝ k b := by
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
  dsimp only
  refine ⟨?_,h,?_⟩
  · rw [sub_add_cancel,norm_smul,Real.norm_eq_abs,abs_neg,
      abs_of_nonneg (div_nonneg hr hn.le),div_mul_cancel₀ _ hn.ne']
  · intro y hy
    rw [h]
    have he := (abs_le.mp (abs_real_inner_le_norm k (y+b))).1
    rw [inner_add_right] at he
    linarith only [he,mul_le_mul_of_nonneg_left hy hn.le]

/-- At fixed data a single direction with real transfer slope K cannot
achieve the signed target at small amplitude if the slope is small. -/
theorem companion_required_amplitude {b K t : ℝ}
    (hb : -0.000003 ≤ b) (hk : |K| ≤ 0.000002)
    (h : |1+(b+t*K)| < 0.000054) : 499970 < |t| := by
  have hm := mul_le_mul_of_nonneg_left hk (abs_nonneg t)
  rw [← abs_mul] at hm
  linarith only [hb,hm,neg_le_abs (t*K),(abs_lt.mp h).2]

def companionCost (J a c d e t : ℝ) := J+a*t+c*t^2+d*t^3+e*t^4

/-- A bound valid for either sign and every real amplitude. An interval
proof of the coefficient premises would exclude the entire line. -/
theorem companion_floor {J a c d e : ℝ}
    (ha : |a| ≤ 0.03) (hc : 0.02 ≤ c) (hd : |d| ≤ 0.00000004)
    (he : 0.000000000001 ≤ e) (t : ℝ) :
    J-0.012+0.0005*t^2 ≤ companionCost J a c d e t := by
  have h₁ : -0.03*|t| ≤ a*t := by
    have h := mul_le_mul_of_nonneg_right ha (abs_nonneg t)
    rw [← abs_mul] at h
    linarith only [neg_le_abs (a*t),h]
  have h₂ : -0.00000004*|t| ≤ d*t := by
    have h := mul_le_mul_of_nonneg_right hd (abs_nonneg t)
    rw [← abs_mul] at h
    linarith only [neg_le_abs (d*t),h]
  have h₃ : 0.0196 ≤ c+d*t+e*t^2 := by
    have hs := sq_nonneg (0.000001*|t|-0.02)
    rw [sub_sq,mul_pow,sq_abs] at hs
    linarith only [hc,h₂,mul_le_mul_of_nonneg_right he (sq_nonneg t),hs]
  have hs := sq_nonneg (1.25*|t|-1)
  rw [sub_sq,mul_pow,sq_abs] at hs
  unfold companionCost
  linarith only [h₁,hs,sq_nonneg t,mul_le_mul_of_nonneg_right h₃ (sq_nonneg t)]

/-- Sufficient rounded bounds for simultaneous descent in both tests
along the degree 6 and 10 direction on the refined background. -/
theorem companion_half_step {J a c d e b K : ℝ}
    (ha : a ≤ -0.01982) (hc : c ≤ 0.03083) (hd : d ≤ 0.00000003)
    (he : e ≤ 0.000000000002) (hk : K ≤ -0.000001066) :
    companionCost J a c d e (1/2) < J-0.0022 ∧
    b + (1/2)*K ≤ b-0.000000533 := by
  unfold companionCost
  constructor <;> linarith only [ha,hc,hd,he,hk]

end IndependentAudit.Tail.Mode
