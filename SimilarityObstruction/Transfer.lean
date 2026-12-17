import SimilarityObstruction.Interior

/-! A lower bound for the two real amplitudes of the degree-19,
first temporal harmonic after projection. E is the residual, N is
advection. The scalar system below is an explicit hypothesis. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff Topology
namespace IndependentAudit.Tail.Mode

def flux (r f d : ℝ) := r^2*f^2/4-r*d*f-f^2/2
def fluxSlope (r f d l : ℝ) := r*f^2/2+(r^2/2-2)*f*d-r*l*f-r*d^2
def radialPart (r f d l : ℝ) := r*(r*f/2+(r^2/2-2)*d-r*l)+380*f

theorem flux_deriv {f d : ℝ → ℝ} {r l : ℝ} (hf : HasDerivAt f (d r) r)
    (hd : HasDerivAt d l r) :
    HasDerivAt (fun y => flux y (f y) (d y)) (fluxSlope r (f r) (d r) l) r := by
  have hid := hasDerivAt_id' r
  have h := (((((hid.pow 2).mul (hf.pow 2)).div_const 4).sub
    ((hid.mul hd).mul hf)).sub ((hf.pow 2).div_const 2))
  convert! h using 1
  simp only [fluxSlope, Pi.pow_apply, Pi.mul_apply]
  ring

/-- The two remainders are nonnegative. Time rotation has opposite signs
in the two components and cancels in the sum. -/
theorem transfer_square (r f d l g e m u v k : ℝ)
    (h : r^2*(u-k*g) = radialPart r f d l)
    (h' : r^2*(v+k*f) = radialPart r g e m) :
    r^4*(u^2+v^2) - 1520*r*(fluxSlope r f d l + fluxSlope r g e m) =
      (r^2*u-760*f)^2+(r^2*v-760*g)^2+1520*r^2*(d^2+e^2) := by
  unfold radialPart at h h'
  unfold fluxSlope
  linear_combination 1520*f*h + 1520*g*h'

theorem transfer_bound {r R : ℝ} (hr : 0 < r) (hle : r ≤ R)
    (f d l g e m u v k : ℝ)
    (h : r^2*(u-k*g) = radialPart r f d l)
    (h' : r^2*(v+k*f) = radialPart r g e m) :
    1520*(fluxSlope r f d l+fluxSlope r g e m) ≤ R*(r^2*(u^2+v^2)) := by
  have hsq := transfer_square r f d l g e m u v k h h'
  have hpos : 0 ≤ r^4*(u^2+v^2) - 1520*r*(fluxSlope r f d l + fluxSlope r g e m) := by
    rw [hsq]
    positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ r^2*(u^2+v^2)))
  apply le_of_mul_le_mul_left _ hr
  linarith only [hpos]

def pairCost (u v : ℝ → ℝ) (r : ℝ) := r^2*((u r)^2+(v r)^2)

structure ModeBalance (R k : ℝ) (f d l g e m u v : ℝ → ℝ) : Prop where
  cos_d : ∀ r, HasDerivAt f (d r) r
  cos_dd : ∀ r, HasDerivAt d (l r) r
  sin_d : ∀ r, HasDerivAt g (e r) r
  sin_dd : ∀ r, HasDerivAt e (m r) r
  cos_cont : Continuous l
  sin_cont : Continuous m
  cos_eq : ∀ r ∈ Ioo 0 R, r^2*(u r-k*g r) = radialPart r (f r) (d r) (l r)
  sin_eq : ∀ r ∈ Ioo 0 R, r^2*(v r+k*f r) = radialPart r (g r) (e r) (m r)

variable {R k : ℝ} {f d l g e m u v : ℝ → ℝ}

theorem interior_transfer (hr : 0 < R) (h : ModeBalance R k f d l g e m u v)
    (hi : IntervalIntegrable (pairCost u v) volume 0 R) :
    1520*(flux R (f R) (d R)+flux R (g R) (e R)) ≤
      R*(∫ r in (0:ℝ)..R, pairCost u v r) := by
  let B := fun r => flux r (f r) (d r)+flux r (g r) (e r)
  let S := fun r => fluxSlope r (f r) (d r) (l r)+fluxSlope r (g r) (e r) (m r)
  have hb (r : ℝ) : HasDerivAt B (S r) r :=
    (flux_deriv (h.cos_d r) (h.cos_dd r)).add (flux_deriv (h.sin_d r) (h.sin_dd r))
  have cf := continuous_iff_continuousAt.mpr fun r => (h.cos_d r).continuousAt
  have cd := continuous_iff_continuousAt.mpr fun r => (h.cos_dd r).continuousAt
  have cg := continuous_iff_continuousAt.mpr fun r => (h.sin_d r).continuousAt
  have ce := continuous_iff_continuousAt.mpr fun r => (h.sin_dd r).continuousAt
  have cl := h.cos_cont
  have cm := h.sin_cont
  have cs : Continuous S := by unfold S fluxSlope; fun_prop
  have hs : IntervalIntegrable S volume 0 R := cs.intervalIntegrable _ _
  have hm := intervalIntegral.integral_mono_on_of_le_Ioo hr.le
    (hs.const_mul 1520) (hi.const_mul R) (fun r hmem =>
      transfer_bound hmem.1 hmem.2.le _ _ _ _ _ _ _ _ _ (h.cos_eq r hmem) (h.sin_eq r hmem))
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hb r) hs] at hm
  have h0 : B 0 ≤ 0 := by
    simp only [B,flux]
    nlinarith [sq_nonneg (f 0),sq_nonneg (g 0)]
  change 1520*B R ≤ _
  linarith only [hm,h0]

theorem cost_split (r a b c d : ℝ) :
    r^2*((a-c)^2+(b-d)^2) ≤
    1001*(r^2*(a^2+b^2)) + (1001/1000)*(r^2*(c^2+d^2)) := by
  linear_combination (1/1000)*sq_nonneg (r*(1000*a+c)) +
    (1/1000)*sq_nonneg (r*(1000*b+d))

/-- E = residual and N = transport, in the projected equation.
The coefficient 1001 gives an inexpensive test when E is small. -/
theorem nonlinear_necessary (hr : 0 < R) (E₁ E₂ N₁ N₂ : ℝ → ℝ)
    (h : ModeBalance R k f d l g e m (E₁-N₁) (E₂-N₂))
    (he : Continuous E₁) (he' : Continuous E₂) (hn : Continuous N₁) (hn' : Continuous N₂) :
    1520*(flux R (f R) (d R)+flux R (g R) (e R)) ≤ R*
      (1001*(∫ r in (0:ℝ)..R, pairCost E₁ E₂ r) +
       1001/1000*(∫ r in (0:ℝ)..R, pairCost N₁ N₂ r)) := by
  have hi (a b : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b) :
      IntervalIntegrable (pairCost a b) volume 0 R := by
    apply Continuous.intervalIntegrable
    unfold pairCost
    fun_prop
  have hd := hi _ _ (he.sub hn) (he'.sub hn')
  have h₁ := (hi _ _ he he').const_mul 1001
  have h₂ := (hi _ _ hn hn').const_mul (1001/1000)
  refine (interior_transfer hr h hd).trans (mul_le_mul_of_nonneg_left ?_ hr.le)
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add h₁ h₂]
  exact intervalIntegral.integral_mono_on hr.le hd (h₁.add h₂) (fun r _ =>
    cost_split r (E₁ r) (E₂ r) (N₁ r) (N₂ r))

end IndependentAudit.Tail.Mode
