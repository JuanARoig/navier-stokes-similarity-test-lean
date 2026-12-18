import MovingProbe

/-! The longitudinal order stays 19. The latitude polynomial spans degrees
19, 21 and 23. Both the logarithmic pitch and the annulus may vary. -/
noncomputable section
open Breakdown Breakdown.Cert IndependentAudit.Tail.Mode IndependentAudit.ProbeField
open scoped ContDiff Topology
namespace IndependentAudit.Moving

structure Shell where
  l : ℝ
  h : ℝ
  pos : 0 < l
  lt : l < h
  cap : h ≤ 1100

def latitude (a b c : ℝ) (x : Space) :=
  (w x ^ 19).re * (a + b*(x 2)^2 + c*(x 2)^4)

theorem angular_smooth (a b c : ℝ) : ContDiff ℝ ∞ (latitude a b c) := by
  exact (Complex.reCLM.contDiff.comp (w.contDiff.pow 19)).mul (by fun_prop)

def waveCoord (d : Shell) (r : ℝ) := (1/r-1/d.h)/(1/d.l-1/d.h)
def windowed (d : Shell) (k τ : ℝ) (Y : Space → ℝ) (s : ℝ) (x : Space) : Space :=
  (envelope (waveCoord d ‖x‖) * Real.cos (2*Real.pi*s - 2*k*Real.log ‖x‖ + τ) *
    Y (‖x‖⁻¹ • x) / ‖x‖^2) • x

theorem off (d : Shell) (k τ : ℝ) (Y : Space → ℝ) (s : ℝ) (x : Space)
    (hh : ‖x‖ ≤ d.l ∨ d.h ≤ ‖x‖) : windowed d k τ Y s x = 0 := by
  by_cases hx : x = 0
  · simp [windowed,hx]
  have h := norm_pos_iff.mpr hx
  have hd := d.pos.trans d.lt
  have hden := sub_pos.mpr (one_div_lt_one_div_of_lt d.pos d.lt)
  have ht : waveCoord d ‖x‖ ≤ 0 ∨ 1 ≤ waveCoord d ‖x‖ := by
    unfold waveCoord
    rcases hh with hh|hh
    · exact .inr ((one_le_div hden).mpr (sub_le_sub (one_div_le_one_div_of_le h hh) le_rfl))
    · exact .inl (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (one_div_le_one_div_of_le hd hh)) hden.le)
  have hn : waveCoord d ‖x‖ * (1-waveCoord d ‖x‖) / 0.012 ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
    rcases ht with hh|hh <;> nlinarith
  simp [windowed,envelope,expNegInvGlue.zero_of_nonpos hn]

theorem shell_smooth (d : Shell) (k τ : ℝ) {Y : Space → ℝ} (hy : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ (fun z : ℝ × Space => windowed d k τ Y z.1 z.2) := by
  have hen : ContDiff ℝ ∞ envelope := by
    unfold envelope
    exact (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).mul
      (expNegInvGlue.contDiff.comp (by fun_prop))
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hx : z.2 = 0
  · have h0 : ‖z.2‖ < d.l := by simpa [hx] using d.pos
    apply (contDiffAt_const (c := (0:Space))).congr_of_eventuallyEq
    filter_upwards [(continuous_snd.norm.continuousAt (x := z)).eventually (gt_mem_nhds h0)]
      with p hp
    exact off d k τ Y _ _ (.inl hp.le)
  have hn : ContDiffAt ℝ ∞ (fun p : ℝ × Space => ‖p.2‖) z :=
    contDiff_snd.contDiffAt.norm ℝ hx
  have hr := (norm_pos_iff.mpr hx).ne'
  have hc : ContDiffAt ℝ ∞ (fun p : ℝ × Space => waveCoord d ‖p.2‖) z :=
    (((contDiffAt_const (c := (1:ℝ))).div hn hr).sub contDiffAt_const).div_const _
  have hphase : ContDiffAt ℝ ∞ (fun p : ℝ × Space =>
      2*Real.pi*p.1 - 2*k*Real.log ‖p.2‖ + τ) z :=
    ((contDiffAt_const.mul contDiff_fst.contDiffAt).sub
      (contDiffAt_const.mul (hn.log hr))).add contDiffAt_const
  have hs := hy.contDiffAt.comp z ((hn.inv hr).smul contDiff_snd.contDiffAt)
  exact ((((hen.contDiffAt.comp z hc).mul hphase.cos).mul hs).div (hn.pow 2)
    (pow_ne_zero _ hr)).smul contDiff_snd.contDiffAt

theorem shell_period (d : Shell) (k τ : ℝ) (Y : Space → ℝ) :
    IsTimePeriodic (windowed d k τ Y) := by
  intro s x
  unfold windowed
  rw [show 2*Real.pi*(s+1)-2*k*Real.log ‖x‖+τ =
      2*Real.pi*s-2*k*Real.log ‖x‖+τ+2*Real.pi by ring, Real.cos_add_two_pi]

def adaptive (d : Shell) (k τ a b c : ℝ) : Packet where
  A := windowed d k τ (latitude a b c)
  regular := shell_smooth d k τ (angular_smooth a b c)
  period := shell_period d k τ _
  support := fun s x hx => off d k τ _ s x (.inr (d.cap.trans hx.le))

theorem phase_lock {P : ℝ} (h : 0 < P) (σ r : ℝ) :
    2*Real.pi*σ - 2*(2*Real.pi/P)*Real.log r =
      (2*Real.pi/P)*(P*σ-2*Real.log r) := by
  field_simp

end IndependentAudit.Moving
namespace IndependentAudit
#print axioms Moving.angular_smooth
#print axioms Moving.off
#print axioms Moving.shell_smooth
#print axioms Moving.shell_period
#print axioms Moving.phase_lock
end IndependentAudit
