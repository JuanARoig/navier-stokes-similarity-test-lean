import SimilarityObstruction.PairMomentum
import SimilarityObstruction.Direction

/-! From the orbit formula to costs on positive quadrature rules.
All estimates on the numerical coefficients are explicit hypotheses. -/
noncomputable section
namespace IndependentAudit.Tail.Mode

def pairObjective (J c d t : ℝ) := J + t^2*c + t^4*d

/-- The index may combine component, longitude in one sector, latitude,
time and radius. All components of the squared residual can be retained. -/
theorem orbit_total {ι : Type} (s : Finset ι) (w F S : ι → ℝ) (H Q : ι → ℂ)
    (y : ι → ℕ → ℝ) {u : ℂ} (hu : u^19 = 1) (hn : u ≠ 1) (t : ℝ)
    (hy : ∀ i ∈ s, ∀ j ∈ Finset.range 19,
      y i j = F i + t*(u^j*H i).re + t^2*(S i+((u^j)^2*Q i).re)) :
    ∑ i ∈ s, w i*((∑ j ∈ Finset.range 19, (y i j)^2)/19) =
      pairObjective (∑ i ∈ s, w i*(F i)^2)
        (∑ i ∈ s, w i*(Complex.normSq (H i)/2+2*F i*S i))
        (∑ i ∈ s, w i*((S i)^2+Complex.normSq (Q i)/2)) t := by
  unfold pairObjective
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have e := orbit_square hu hn (F i) (S i) (H i) (Q i) t
  rw [Finset.sum_congr rfl (fun j hj => congrArg (fun a : ℝ => a^2) (hy i hi j hj)),e]
  ring

theorem orbit_fourth_nonneg {ι : Type} (s : Finset ι) (w S : ι → ℝ) (Q : ι → ℂ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    0 ≤ ∑ i ∈ s, w i*((S i)^2+Complex.normSq (Q i)/2) :=
  Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi)
    (add_nonneg (sq_nonneg _) (div_nonneg (Complex.normSq_nonneg _) (by norm_num)))

theorem pair_no_descent {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (J t : ℝ) :
    J ≤ pairObjective J c d t := by
  unfold pairObjective
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

theorem pair_minimum {d : ℝ} (hd : 0 < d) (J c t : ℝ) :
    pairObjective J c d t = (J-c^2/(4*d)) + d*(t^2+c/(2*d))^2 := by
  unfold pairObjective
  field_simp
  ring

theorem pair_descent_iff {d : ℝ} (hd : 0 < d) (J c : ℝ) :
    (∃ t, pairObjective J c d t < J) ↔ c < 0 := by
  constructor
  · rintro ⟨t,h⟩
    exact lt_of_not_ge fun hn => (not_lt_of_ge (pair_no_descent hn hd.le J t)) h
  · intro hc
    refine ⟨Real.sqrt (-c/(2*d)),?_⟩
    rw [pair_minimum hd,Real.sq_sqrt (div_nonneg (neg_nonneg.mpr hc.le) (by positivity)),neg_div,neg_add_cancel]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero]
    exact sub_lt_self _ (div_pos (sq_pos_of_neg hc) (by positivity))

/-- A signed transfer bound on a normalized trial span can be supplied
by a sum of squares for the difference of its two quadratic forms. -/
theorem pair_efficiency {ι : Type} (s : Finset ι) (r : ι → ℝ)
    {c K η : ℝ} (h : η*c+K = ∑ i ∈ s, (r i)^2) : -K ≤ η*c := by
  have hn := Finset.sum_nonneg (s := s) (fun i _ => sq_nonneg (r i))
  linarith only [h,hn]

theorem pair_budget {c d K η : ℝ} (hd : 0 ≤ d) (hη : 0 ≤ η) (hk : -K ≤ η*c)
    (J t : ℝ) : -(t^2*K) ≤ η*(pairObjective J c d t-J) := by
  unfold pairObjective
  linarith only [mul_le_mul_of_nonneg_left hk (sq_nonneg t),
    mul_nonneg hη (mul_nonneg (show 0 ≤ t^4 by positivity) hd)]

/-- Combine the signed adjoint test with the exact orbit cost.
C is the projected radial integral and J is the full background cost. -/
theorem pair_necessary_cost {X Y P Q D C J c d t η K b : ℝ} (hd : 0 < D)
    (hb : 351.108*D ≤ X^2+Y^2)
    (h : (X+P)^2+(Y+Q)^2 ≤ D*C) (hc : C ≤ 0.000001)
    (hm : (X*P+Y*Q)/(X^2+Y^2) = b+t^2*K)
    (h₄ : 0 ≤ d) (hη : 0 ≤ η) (hk : -K ≤ η*c) :
    1+b-0.000054 < η*(pairObjective J c d t-J) := by
  have ht := (abs_lt.mp (signed_threshold hd hb h hc)).2
  rw [hm] at ht
  linarith only [ht,pair_budget h₄ hη hk J t]

/-- Rounded inputs suffice for the comparison. These are bounds to be
certified separately, including the continuum quadrature error. -/
theorem pair_trial_comparison {J c d b K : ℝ}
    (hJ : J ≤ 231.91086) (hc : c ≤ 1.00001) (hd : d ≤ 0.0000001)
    (hb : b ≤ -0.0000020015) (hk : K ≤ -0.0000062187) :
    pairObjective J c d 0.115 < 231.9241 ∧
    b + (0.115:ℝ)^2*K < -0.0000020837 := by
  unfold pairObjective
  constructor <;> linarith only [hJ,hc,hd,hb,hk]

end IndependentAudit.Tail.Mode
