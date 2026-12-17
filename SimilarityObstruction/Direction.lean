import SimilarityObstruction.AdjointCost

/-! The transport moment must cancel the boundary vector in the right
direction. A large orthogonal component cannot do that. -/
noncomputable section
open MeasureTheory
namespace IndependentAudit.Tail.Mode

variable {L R k : ℝ} {f d l g e m a b c x y z : ℝ → ℝ}

def cosMoment (L R : ℝ) (a x u v : ℝ → ℝ) :=
  ∫ r in L..R, r^2*(a r*u r+x r*v r)
def sinMoment (L R : ℝ) (a x u v : ℝ → ℝ) :=
  ∫ r in L..R, r^2*(x r*u r-a r*v r)

theorem moment_difference {u v p q : ℝ → ℝ} (ha : Continuous a) (hx : Continuous x)
    (hu : Continuous u) (hv : Continuous v) (hp : Continuous p) (hq : Continuous q) :
    cosMoment L R a x (u-p) (v-q) = cosMoment L R a x u v - cosMoment L R a x p q ∧
    sinMoment L R a x (u-p) (v-q) = sinMoment L R a x u v - sinMoment L R a x p q := by
  unfold cosMoment sinMoment
  constructor <;> rw [← intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  all_goals
    apply intervalIntegral.integral_congr
    intro r _
    simp only [Pi.sub_apply]
    ring

theorem moment_estimate {u v : ℝ → ℝ} (hR : L ≤ R) (ha : Continuous a) (hx : Continuous x)
    (hu : Continuous u) (hv : Continuous v) (hd : 0 < ∫ r in L..R, pairCost a x r) :
    cosMoment L R a x u v ^ 2 + sinMoment L R a x u v ^ 2 ≤
      (∫ r in L..R, pairCost a x r)*(∫ r in L..R, pairCost u v r) := by
  have h := dual_integral hR ha hx hu hv (cosMoment L R a x u v)
    (sinMoment L R a x u v) (∫ r in L..R, pairCost a x r)
  apply le_of_mul_le_mul_left _ hd
  unfold cosMoment sinMoment at h ⊢
  linarith only [h]

theorem residual_direction {u v p q : ℝ → ℝ}
    (h : ModeBalance R k f d l g e m (u-p) (v-q)) (s : DualMode R k a b c x y z)
    (hL : 0 ≤ L) (hR : L ≤ R) (hu : Continuous u) (hv : Continuous v)
    (hp : Continuous p) (hq : Continuous q) (hd : 0 < ∫ r in L..R, pairCost a x r) :
    let X := boundaryCos a b x y f d g e R - boundaryCos a b x y f d g e L
    let Y := boundarySin a b x y f d g e R - boundarySin a b x y f d g e L
    (X+cosMoment L R a x p q)^2 + (Y+sinMoment L R a x p q)^2 ≤
      (∫ r in L..R, pairCost a x r)*(∫ r in L..R, pairCost u v r) := by
  have ha := continuous_iff_continuousAt.mpr fun r => (s.a_d r).continuousAt
  have hx := continuous_iff_continuousAt.mpr fun r => (s.x_d r).continuousAt
  obtain ⟨h₁,h₂⟩ := moment_difference (L := L) (R := R) ha hx hu hv hp hq
  obtain ⟨m₁,m₂⟩ := green_moments h s hL hR (hu.sub hp) (hv.sub hq)
  dsimp only
  rw [← h₁.symm.trans m₁,← h₂.symm.trans m₂,sub_add_cancel,sub_add_cancel]
  exact moment_estimate hR ha hx hu hv hd

theorem signed_threshold {X Y P Q D C : ℝ} (hd : 0 < D)
    (hb : 351.108*D ≤ X^2+Y^2)
    (h : (X+P)^2+(Y+Q)^2 ≤ D*C) (hc : C ≤ 0.000001) :
    |1+(X*P+Y*Q)/(X^2+Y^2)| < 0.000054 := by
  have he : 0 < X^2+Y^2 := lt_of_lt_of_le (by positivity) hb
  have hs : (X+P)^2+(Y+Q)^2 < 0.000054^2*(X^2+Y^2) := by
    linarith only [h,mul_le_mul_of_nonneg_left hc hd.le,hb,hd]
  have hmul := mul_lt_mul_of_pos_left hs he
  have hsq : ((X^2+Y^2)+(X*P+Y*Q))^2 < (0.000054*(X^2+Y^2))^2 := by
    linarith only [hmul,sq_nonneg (X*Q-Y*P)]
  rw [← div_self he.ne', ← add_div, abs_div, abs_of_pos he, div_lt_iff₀ he]
  have hpos : 0 < 0.000054*(X^2+Y^2) := by positivity
  exact (sq_lt_sq.mp hsq).trans_eq (abs_of_pos hpos)

end IndependentAudit.Tail.Mode
