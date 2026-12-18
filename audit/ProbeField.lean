import Angular
import Breakdown.Cert.TestPairing
import Breakdown.CellReduction.AdjointEntryDefs

/-! The actual compact shell test. Its coefficient uses the squared radius
so that the Cartesian harmonic A is evaluated before any division. -/
noncomputable section
open Breakdown Breakdown.Cert IndependentAudit.Tail IndependentAudit.Tail.Mode
open scoped ContDiff Topology
namespace IndependentAudit.ProbeField

def coordinate (r : ℝ) : ℝ := (22/r-22/1100)/(22/22.5-22/1100)
def envelope (t : ℝ) := 8.8 * Real.sin (Real.pi*t) * expNegInvGlue (t*(1-t)/0.012)
def amp (s r : ℝ) : ℝ :=
  envelope (coordinate r) * Real.cos (2*Real.pi*s - (100*Real.pi/9)*Real.log r) / r^21

def cutoff (s : ℝ) := Real.smoothTransition (s+1) - Real.smoothTransition s
def wave19 (s : ℝ) (x : Space) := amp s ‖x‖ • A x
def probe (s : ℝ) (x : Space) := cutoff s • wave19 s x

theorem amp_zero (s r : ℝ) (hr : 0 ≤ r) (h : r ≤ 22.5 ∨ 1100 ≤ r) :
    amp s r = 0 := by
  have ht : coordinate r ≤ 0 ∨ 1 ≤ coordinate r := by
    unfold coordinate
    rcases hr.eq_or_lt with h0|hp
    · left; rw [← h0]; norm_num
    rcases h with h|h
    · right
      rw [le_div_iff₀ (by norm_num : (0:ℝ)<22/22.5-22/1100)]
      linarith only [div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 22) hp h]
    · left
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h)) (by norm_num)
  have hn : coordinate r*(1-coordinate r)/0.012 ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
    rcases ht with h1|h1 <;> nlinarith
  simp [amp,envelope,expNegInvGlue.zero_of_nonpos hn]

theorem cutoff_zero (s : ℝ) (h : 1 ≤ |s|) : cutoff s = 0 := by
  rcases le_abs.mp h with h|h
  · rw [cutoff,Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le h, sub_self]
  · rw [cutoff,Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]

theorem amp_period (s r : ℝ) : amp (s+1) r = amp s r := by
  unfold amp
  rw [show 2*Real.pi*(s+1)-(100*Real.pi/9)*Real.log r =
    2*Real.pi*s-(100*Real.pi/9)*Real.log r + 2*Real.pi by ring, Real.cos_add_two_pi]

set_option maxHeartbeats 800000 in
theorem amp_smooth : ContDiff ℝ ∞ (fun z : ℝ × Space => amp z.1 ‖z.2‖) := by
  have hen : ContDiff ℝ ∞ envelope := by
    unfold envelope
    exact (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).mul
      (expNegInvGlue.contDiff.comp (by fun_prop))
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases h : z.2 = 0
  · have h0 : ‖z.2‖ < 22.5 := by rw [h,norm_zero]; norm_num
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(continuous_snd.norm.continuousAt (x := z)).eventually (gt_mem_nhds h0)]
      with p hp
    exact amp_zero _ _ (norm_nonneg _) (.inl hp.le)
  · have hr := norm_pos_iff.mpr h
    have hn : ContDiffAt ℝ ∞ (fun p : ℝ × Space => ‖p.2‖) z :=
      contDiff_snd.contDiffAt.norm ℝ h
    have hc : ContDiffAt ℝ ∞ (fun p : ℝ × Space => coordinate ‖p.2‖) z :=
      (((contDiffAt_const (c := (22:ℝ))).div hn hr.ne').sub contDiffAt_const).div_const _
    have he := hen.contDiffAt.comp z hc
    have hc' : ContDiffAt ℝ ∞ (fun p : ℝ × Space =>
        2*Real.pi*p.1 - (100*Real.pi/9)*Real.log ‖p.2‖) z :=
      (contDiffAt_const.mul contDiff_fst.contDiffAt).sub
        (contDiffAt_const.mul (hn.log hr.ne'))
    exact (he.mul hc'.cos).div (hn.pow 21) (pow_ne_zero _ hr.ne')

theorem wave_smooth : ContDiff ℝ ∞ (fun z : ℝ × Space => wave19 z.1 z.2) :=
  amp_smooth.smul (explicit_angular.smooth.comp contDiff_snd)

theorem probe_smooth : ContDiff ℝ ∞ (fun z : ℝ × Space => probe z.1 z.2) := by
  have hc : ContDiff ℝ ∞ cutoff :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
      Real.smoothTransition.contDiff
  exact (hc.comp contDiff_fst).smul wave_smooth

theorem probe_support : HasCompactSupport (fun z : ℝ × Space => probe z.1 z.2) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc (a := (-1:ℝ)) (b := 1)).prod (isCompact_closedBall (0:Space) 1100))
  intro z hz
  change probe z.1 z.2 ≠ 0 at hz
  constructor
  · apply abs_le.mp
    by_contra! hh
    exact hz (by simp [probe,cutoff_zero _ hh.le])
  · rw [Metric.mem_closedBall,dist_zero_right]
    by_contra! hh
    exact hz (by simp [probe,wave19,amp_zero _ _ (norm_nonneg _) (.inr hh.le)])

theorem periodic_wave : IsTimePeriodic wave19 := by
  intro s x
  simp [wave19,amp_period]

theorem periodization : periodize probe = wave19 := by
  funext s x
  obtain ⟨n,hn⟩ := existsUnique_sub_zsmul_mem_Ico zero_lt_one s 0
  have hm : s-(n:ℝ) ∈ Set.Ico (0:ℝ) 1 := by simpa using hn.1
  let t := s-(n:ℝ)
  have aux : periodize probe t x = wave19 t x := by
    unfold periodize
    rw [tsum_eq_sum (s := ({-1,0} : Finset ℤ))]
    · have ht : t ∈ Set.Ico (0:ℝ) 1 := hm
      have hw : wave19 (t-1) x = wave19 t x := by simpa using (periodic_wave (t-1) x).symm
      simp only [Finset.sum_insert (by decide : (-1:ℤ) ∉ ({0} : Finset ℤ)), Finset.sum_singleton,
        Int.cast_neg, Int.cast_one, Int.cast_zero, add_zero, ← sub_eq_add_neg, probe,hw,cutoff,
        sub_add_cancel, Real.smoothTransition.zero_of_nonpos (show t-1 ≤ 0 by linarith [ht.2]),
        Real.smoothTransition.one_of_one_le (show 1 ≤ t+1 by linarith [ht.1])]
      module
    · intro j hj
      have ht : t ∈ Set.Ico (0:ℝ) 1 := hm
      simp at hj
      have h : 1 ≤ |t+(j:ℝ)| := by
        rcases (show j ≤ -2 ∨ 1 ≤ j by omega) with h|h
        · have hj' : (j:ℝ) ≤ -2 := by exact_mod_cast h
          exact le_abs.mpr (.inr (by linarith [ht.2]))
        · have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast h
          exact le_abs.mpr (.inl (by linarith [ht.1]))
      simp [probe,cutoff_zero _ h]
  have hp : Function.Periodic (fun t => periodize probe t x) 1 :=
    fun t => Internal.TestPairing.periodize_periodic t x
  have hw : Function.Periodic (fun t => wave19 t x) 1 := fun t => periodic_wave t x
  simpa [t,sub_eq_add_neg] using
    ((hp.zsmul (-n) s).symm.trans (by simpa [t,sub_eq_add_neg] using aux :
      periodize probe (s+(-n) • (1:ℝ)) x = wave19 (s+(-n) • (1:ℝ)) x)).trans (hw.zsmul (-n) s)

end IndependentAudit.ProbeField
namespace IndependentAudit
#print axioms ProbeField.amp_zero
#print axioms ProbeField.cutoff_zero
#print axioms ProbeField.amp_period
#print axioms ProbeField.amp_smooth
#print axioms ProbeField.wave_smooth
#print axioms ProbeField.probe_smooth
#print axioms ProbeField.probe_support
#print axioms ProbeField.periodic_wave
#print axioms ProbeField.periodization
end IndependentAudit
