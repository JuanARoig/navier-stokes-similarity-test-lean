import SimilarityObstruction.Transfer

/-! Boundary data test for the degree-19 radial equations. The two
components are real and the time rotation is skew. -/
noncomputable section
open Set MeasureTheory
namespace IndependentAudit.Tail.Mode

def adjOp (r z p q : ℝ) := r^2*q+(2*r+r^3/2)*p+(r^2-380)*z

def concomitant (r z p f d : ℝ) := r^2*(p*f-z*d)+r^3/2*z*f

theorem green_deriv {f d z p : ℝ → ℝ} {r l q : ℝ}
    (hf : HasDerivAt f (d r) r) (hd : HasDerivAt d l r)
    (hz : HasDerivAt z (p r) r) (hp : HasDerivAt p q r) :
    HasDerivAt (fun y => concomitant y (z y) (p y) (f y) (d y))
      (z r * radialPart r (f r) (d r) l + f r * adjOp r (z r) (p r) q) r := by
  have h := hasDerivAt_id' r
  have ht := ((h.pow 2).mul ((hp.mul hf).sub (hz.mul hd))).add
    ((((h.pow 3).div_const 2).mul hz).mul hf)
  convert! ht using 1
  simp only [radialPart,adjOp,Pi.pow_apply,Pi.mul_apply,Pi.sub_apply]
  ring

structure DualMode (R k : ℝ) (a b c x y z : ℝ → ℝ) : Prop where
  a_d : ∀ r, HasDerivAt a (b r) r
  a_dd : ∀ r, HasDerivAt b (c r) r
  x_d : ∀ r, HasDerivAt x (y r) r
  x_dd : ∀ r, HasDerivAt y (z r) r
  a_eq : ∀ r ∈ Ioo 0 R, adjOp r (a r) (b r) (c r) = -k*r^2*x r
  x_eq : ∀ r ∈ Ioo 0 R, adjOp r (x r) (y r) (z r) = k*r^2*a r

def boundaryCos (a b x y f d g e : ℝ → ℝ) (r : ℝ) :=
  concomitant r (a r) (b r) (f r) (d r)+concomitant r (x r) (y r) (g r) (e r)
def boundarySin (a b x y f d g e : ℝ → ℝ) (r : ℝ) :=
  concomitant r (x r) (y r) (f r) (d r)-concomitant r (a r) (b r) (g r) (e r)

variable {L R k : ℝ} {f d l g e m u v a b c x y z : ℝ → ℝ}

theorem green_pair (h : ModeBalance R k f d l g e m u v) (q : DualMode R k a b c x y z)
    {r : ℝ} (hr : r ∈ Ioo 0 R) :
    HasDerivAt (boundaryCos a b x y f d g e) (r^2*(a r*u r+x r*v r)) r ∧
    HasDerivAt (boundarySin a b x y f d g e) (r^2*(x r*u r-a r*v r)) r := by
  have h₁ := green_deriv (h.cos_d r) (h.cos_dd r) (q.a_d r) (q.a_dd r)
  have h₂ := green_deriv (h.sin_d r) (h.sin_dd r) (q.x_d r) (q.x_dd r)
  have h₃ := green_deriv (h.cos_d r) (h.cos_dd r) (q.x_d r) (q.x_dd r)
  have h₄ := green_deriv (h.sin_d r) (h.sin_dd r) (q.a_d r) (q.a_dd r)
  constructor
  · convert! h₁.add h₂ using 1
    rw [← h.cos_eq r hr,← h.sin_eq r hr,q.a_eq r hr,q.x_eq r hr]
    ring
  · convert! h₃.sub h₄ using 1
    rw [← h.cos_eq r hr,← h.sin_eq r hr,q.a_eq r hr,q.x_eq r hr]
    ring

theorem green_moments (h : ModeBalance R k f d l g e m u v) (q : DualMode R k a b c x y z)
    (hL : 0 ≤ L) (hR : L ≤ R) (hu : Continuous u) (hv : Continuous v) :
    (∫ r in L..R, r^2*(a r*u r+x r*v r)) =
        boundaryCos a b x y f d g e R - boundaryCos a b x y f d g e L ∧
    (∫ r in L..R, r^2*(x r*u r-a r*v r)) =
        boundarySin a b x y f d g e R - boundarySin a b x y f d g e L := by
  have cf := continuous_iff_continuousAt.mpr fun r => (h.cos_d r).continuousAt
  have cd := continuous_iff_continuousAt.mpr fun r => (h.cos_dd r).continuousAt
  have cg := continuous_iff_continuousAt.mpr fun r => (h.sin_d r).continuousAt
  have ce := continuous_iff_continuousAt.mpr fun r => (h.sin_dd r).continuousAt
  have ca := continuous_iff_continuousAt.mpr fun r => (q.a_d r).continuousAt
  have cb := continuous_iff_continuousAt.mpr fun r => (q.a_dd r).continuousAt
  have cx := continuous_iff_continuousAt.mpr fun r => (q.x_d r).continuousAt
  have cy := continuous_iff_continuousAt.mpr fun r => (q.x_dd r).continuousAt
  have hm (r : ℝ) (hr : r ∈ Ioo L R) := green_pair h q (r := r)
      ⟨lt_of_le_of_lt hL hr.1,hr.2⟩
  constructor
  · apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR
    · unfold boundaryCos concomitant
      fun_prop
    · exact fun r hr => (hm r hr).1
    · apply Continuous.intervalIntegrable
      fun_prop
  · apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR
    · unfold boundarySin concomitant
      fun_prop
    · exact fun r hr => (hm r hr).2
    · apply Continuous.intervalIntegrable
      fun_prop

end IndependentAudit.Tail.Mode
