import SimilarityObstruction.Adjoint
/-! A two-component boundary lower bound. No assumptions on the size
of the radial derivatives between the two boundaries enter this estimate. -/
noncomputable section
open Set MeasureTheory
namespace IndependentAudit.Tail.Mode

theorem dual_pointwise (r a x u v X Y D : ℝ) :
    2*D*(X*(r^2*(a*u+x*v))+Y*(r^2*(x*u-a*v))) ≤
      D^2*(r^2*(u^2+v^2))+(X^2+Y^2)*(r^2*(a^2+x^2)) := by
  linear_combination sq_nonneg (r*(D*u-X*a-Y*x)) + sq_nonneg (r*(D*v-X*x+Y*a))

variable {L R k : ℝ} {f d l g e m u v a b c x y z : ℝ → ℝ}

theorem dual_integral (hR : L ≤ R) (ha : Continuous a) (hx : Continuous x)
    (hu : Continuous u) (hv : Continuous v) (X Y D : ℝ) :
    2*D*(X*(∫ r in L..R, r^2*(a r*u r+x r*v r))+
           Y*(∫ r in L..R, r^2*(x r*u r-a r*v r))) ≤
      D^2*(∫ r in L..R, pairCost u v r)+(X^2+Y^2)*(∫ r in L..R, pairCost a x r) := by
  have h₁ : IntervalIntegrable (fun r => r^2*(a r*u r+x r*v r)) volume L R :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h₂ : IntervalIntegrable (fun r => r^2*(x r*u r-a r*v r)) volume L R :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h₃ : IntervalIntegrable (pairCost u v) volume L R :=
    Continuous.intervalIntegrable (by unfold pairCost; fun_prop) _ _
  have h₄ : IntervalIntegrable (pairCost a x) volume L R :=
    Continuous.intervalIntegrable (by unfold pairCost; fun_prop) _ _
  have hs := intervalIntegral.integral_mono_on hR
    (((h₁.const_mul X).add (h₂.const_mul Y)).const_mul (2*D))
    ((h₃.const_mul (D^2)).add (h₄.const_mul (X^2+Y^2)))
    (fun r _ => dual_pointwise r (a r) (x r) (u r) (v r) X Y D)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (h₁.const_mul X)
    (h₂.const_mul Y),intervalIntegral.integral_add (h₃.const_mul (D^2))
    (h₄.const_mul (X^2+Y^2))] at hs
  simpa only [intervalIntegral.integral_const_mul] using hs

theorem boundary_lower (h : ModeBalance R k f d l g e m u v) (q : DualMode R k a b c x y z)
    (hL : 0 ≤ L) (hR : L ≤ R) (hu : Continuous u) (hv : Continuous v)
    (hD : 0 < ∫ r in L..R, pairCost a x r) :
    (boundaryCos a b x y f d g e R - boundaryCos a b x y f d g e L)^2 +
    (boundarySin a b x y f d g e R - boundarySin a b x y f d g e L)^2 ≤
    (∫ r in L..R, pairCost a x r)*(∫ r in L..R, pairCost u v r) := by
  let X := boundaryCos a b x y f d g e R - boundaryCos a b x y f d g e L
  let Y := boundarySin a b x y f d g e R - boundarySin a b x y f d g e L
  let D := ∫ r in L..R, pairCost a x r
  have ha := continuous_iff_continuousAt.mpr fun r => (q.a_d r).continuousAt
  have hx := continuous_iff_continuousAt.mpr fun r => (q.x_d r).continuousAt
  have hs := dual_integral hR ha hx hu hv X Y D
  obtain ⟨hc,hsin⟩ := green_moments h q hL hR hu hv
  rw [hc,hsin] at hs
  apply le_of_mul_le_mul_left _ hD
  unfold X Y D at hs
  linarith only [hs]

/-- Outward rounded bounds for the interval test. Only these inequalities
on the boundary values and test norm are assumed. -/
theorem shell_lower_40 (h : ModeBalance 40 k f d l g e m u v)
    (q : DualMode 40 k a b c x y z) (hu : Continuous u) (hv : Continuous v)
    (hD : 0 < ∫ r in (22:ℝ)..40, pairCost a x r)
    (hI : (∫ r in (22:ℝ)..40, pairCost a x r) ≤ 1341354/10^23)
    (hX : boundaryCos a b x y f d g e 40 - boundaryCos a b x y f d g e 22 ≤ -6859991/10^14)
    (hY : 191263/10^14 ≤ boundarySin a b x y f d g e 40 - boundarySin a b x y f d g e 22) :
    351.108 < ∫ r in (22:ℝ)..40, pairCost u v r := by
  have hsq := boundary_lower h q (by norm_num : (0:ℝ) ≤ 22) (by norm_num) hu hv hD
  have hc := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6859991/10^14)
    (neg_le_neg hX |>.trans' (by norm_num)) 2
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 191263/10^14) hY 2
  apply lt_of_mul_lt_mul_left _ hD.le
  linarith only [hc,hs,hsq,hI]

theorem necessary_transfer_40 {E₁ E₂ N₁ N₂ : ℝ → ℝ}
    (he : Continuous E₁) (he' : Continuous E₂) (hn : Continuous N₁) (hn' : Continuous N₂)
    (h : 351.108 < ∫ r in (22:ℝ)..40, pairCost (E₁-N₁) (E₂-N₂) r)
    (hE : (∫ r in (22:ℝ)..40, pairCost E₁ E₂ r) ≤ 0.000001) :
    351.07 < ∫ r in (22:ℝ)..40, pairCost N₁ N₂ r := by
  have hi (p q : ℝ → ℝ) (hp : Continuous p) (hq : Continuous q) :
      IntervalIntegrable (pairCost p q) volume 22 40 :=
    Continuous.intervalIntegrable (by unfold pairCost; fun_prop) _ _
  have ha := (hi _ _ he he').const_mul 18001
  have hb := (hi _ _ hn hn').const_mul (18001/18000)
  have hs := intervalIntegral.integral_mono_on (by norm_num : (22:ℝ) ≤ 40)
    (hi _ _ (he.sub hn) (he'.sub hn')) (ha.add hb) (by
      intro r _
      simp only [pairCost,Pi.sub_apply]
      linear_combination (1/18000)*sq_nonneg (r*(18000*E₁ r+N₁ r)) +
        (1/18000)*sq_nonneg (r*(18000*E₂ r+N₂ r)))
  rw [intervalIntegral.integral_add ha hb,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hs
  linarith only [h,hE,hs]

end IndependentAudit.Tail.Mode
