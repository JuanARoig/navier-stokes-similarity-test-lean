import ProbeCurl
import ProbeDecay

/-! Instantiate both analytic regularity conditions for the actual probe.
The quantitative integral bounds are separate. -/
noncomputable section
open Breakdown Breakdown.Cert Breakdown.AdjointDefect IndependentAudit.Tail.Mode Filter
open scoped ContDiff Topology
namespace IndependentAudit.ProbeField

theorem gradient_period {W : ℝ → Space → Space} (hp : IsTimePeriodic W) :
    IsTimePeriodic (fun s => fderiv ℝ (W s)) := by
  intro s x
  dsimp only
  rw [show W (s+1) = W s from funext (hp s)]

theorem adjoint_regular : ∀ᶠ C : ℝ in atTop, IsAdjointField wave19 C 3 := by
  have hz : vanishes wave19 := by
    intro s x hx
    simp [wave19,amp_zero _ _ (norm_nonneg _) (.inr hx.le)]
  have h2 : IsTimePeriodic (fun s => secondDeriv (wave19 s)) := by
    intro s x
    dsimp only
    rw [show wave19 (s+1) = wave19 s from funext (periodic_wave s)]
  obtain ⟨a,ha⟩ := decay_bound wave_smooth.continuous periodic_wave hz 3
  obtain ⟨b,hb⟩ := decay_bound (time_cont wave_smooth) (time_period periodic_wave) hz.time 3
  obtain ⟨c,hc⟩ := decay_bound (space_smooth wave_smooth).continuous
    (gradient_period periodic_wave) hz.gradient (3+1)
  obtain ⟨d,hd⟩ := decay_bound (space_second wave_smooth) h2 hz.gradient.gradient 3
  filter_upwards [eventually_ge_atTop a,eventually_ge_atTop b,eventually_ge_atTop c,
    eventually_ge_atTop d] with C h1 h2' h3 h4
  have hs (s : ℝ) : ContDiff ℝ 2 (wave19 s) :=
    (wave_smooth.comp (contDiff_const.prodMk contDiff_id)).of_le (by
      have htop (n : ℕ) : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
      exact htop 2)
  refine ⟨by norm_num, wave_smooth.of_le (by simp),periodic_wave,wave_div,
    fun s j => Breakdown.Cert.Internal.SigmaProfileOfHeld.isWeakGradient_column_of_contDiff
      (hs s) j,fun s x => ⟨ha C h1 s x,hb C h2' s x,hc C h3 s x⟩,
    fun s => Eventually.of_forall (hd C h4 s),fun s => ?_⟩
  have hg : ContDiff ℝ 1 (fderiv ℝ (wave19 s)) := (hs s).fderiv_right (by norm_num)
  exact Eventually.of_forall (hg.differentiable one_ne_zero)

theorem potential_regular : ∀ᶠ C : ℝ in atTop, IsCurlPotential wave19 potential C 3 := by
  have hz : vanishes potential := by
    intro s x hx
    simp [potential,radialStream,coefficient,amp_zero _ _ (norm_nonneg _) (.inr hx.le)]
  obtain ⟨a,ha⟩ := decay_bound potential_smooth.continuous potential_period hz 3
  obtain ⟨b,hb⟩ := decay_bound (time_cont potential_smooth) (time_period potential_period) hz.time 3
  obtain ⟨c,hc⟩ := decay_bound (space_smooth potential_smooth).continuous
    (gradient_period potential_period) hz.gradient (3+1)
  filter_upwards [eventually_ge_atTop a,eventually_ge_atTop b,eventually_ge_atTop c]
    with C h1 h2 h3
  refine ⟨by norm_num,potential_smooth.of_le (by simp),potential_period,?_,
    fun s x => ⟨ha C h1 s x,hb C h2 s x,hc C h3 s x⟩⟩
  intro s x
  rw [curl_formula,periodization]

theorem periodic_regular :
    ∃ C : ℝ, IsAdjointField (periodize probe) C 3 ∧
      IsCurlPotential (periodize probe) potential C 3 := by
  rw [periodization]
  exact (adjoint_regular.and potential_regular).exists

end IndependentAudit.ProbeField
namespace IndependentAudit
#print axioms ProbeField.gradient_period
#print axioms ProbeField.adjoint_regular
#print axioms ProbeField.potential_regular
#print axioms ProbeField.periodic_regular
end IndependentAudit
