import ProbeField
import OuterJoin

/-! Solenoidal test and periodic vector potential for the shell measurement. -/
noncomputable section
open Breakdown Breakdown.Cert IndependentAudit.Tail IndependentAudit.Tail.Mode
open scoped ContDiff Topology
namespace IndependentAudit.ProbeField

def coefficient (s ρ : ℝ) := amp s (Real.sqrt ρ)
def potential (s : ℝ) := radialStream (coefficient s)

theorem coeff_diff (s : ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    DifferentiableAt ℝ (coefficient s) ρ := by
  rcases hρ.eq_or_lt with he|hp
  · subst ρ
    apply (differentiableAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(Real.continuous_sqrt.continuousAt (x := 0)).eventually
      (gt_mem_nhds (show Real.sqrt 0 < 22.5 by norm_num))] with p hp
    exact amp_zero _ _ (Real.sqrt_nonneg _) (.inl hp.le)
  · have hd : DifferentiableAt ℝ (fun t : ℝ => (s,Real.sqrt t • unitVector 0)) ρ :=
      (differentiableAt_const _).prodMk (((differentiableAt_id (x := ρ)).sqrt hp.ne').smul_const _)
    have e := (amp_smooth.differentiable (by simp) _).comp ρ hd
    simp [Function.comp_def,norm_smul,unitVector,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)] at e
    exact e

theorem wave_div (s : ℝ) (x : Space) : divergenceAt (wave19 s) x = 0 := by
  have he : wave19 s = field (coefficient s) A := by funext y; simp [wave19,field,coefficient]
  rw [he]
  exact field_solenoidal explicit_angular.smooth (coeff_diff s) x (tangent x) (solenoidal x)

theorem test_field : IsSpaceTimeTestField probe := by
  refine ⟨probe_smooth,probe_support,fun s x => ?_⟩
  have he : probe s = field (fun ρ => cutoff s * coefficient s ρ) A := by
    funext y
    simp [probe,wave19,field,coefficient,smul_smul]
  rw [he]
  exact field_solenoidal explicit_angular.smooth (fun ρ hr => (coeff_diff s ρ hr).const_mul _)
    x (tangent x) (solenoidal x)

theorem curl_formula (s : ℝ) (x : Space) :
    Breakdown.AdjointDefect.curlAt (potential s) x = periodize probe s x := by
  have h := primary_curl (x:=x) (coeff_diff s _ (sq_nonneg ‖x‖))
  rw [curl_triple] at h
  rw [periodization]
  have he : coefficient s (‖x‖^2) = amp s ‖x‖ := by simp [coefficient]
  rw [he] at h
  exact h

theorem potential_smooth : ContDiff ℝ ∞ (fun z : ℝ × Space => potential z.1 z.2) := by
  simp only [potential,radialStream,coefficient,Real.sqrt_sq (norm_nonneg _)]
  have hw : ContDiff ℝ ∞ (fun z : ℝ × Space => w z.2 ^ 19) :=
    (w.contDiff.comp contDiff_snd).pow 19
  exact (amp_smooth.mul ((Complex.reCLM.contDiff.comp hw).neg.div_const _)).smul contDiff_snd

theorem potential_period : IsTimePeriodic potential := by
  intro s x
  simp [potential,radialStream,coefficient,amp_period]

end IndependentAudit.ProbeField
namespace IndependentAudit
#print axioms ProbeField.coeff_diff
#print axioms ProbeField.wave_div
#print axioms ProbeField.test_field
#print axioms ProbeField.curl_formula
#print axioms ProbeField.potential_smooth
#print axioms ProbeField.potential_period
end IndependentAudit
