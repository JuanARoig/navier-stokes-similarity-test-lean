import SimilarityObstruction.PressureFit

/-! Smooth, periodic corrections to the vector potential and pressure,
supported in an overlap. Their angular shapes and time laws can differ. -/
noncomputable section
open Breakdown Breakdown.Periodic IndependentAudit.Plane Filter
open scoped ContDiff Topology
namespace IndependentAudit.Tail.Mode

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c d : ℝ}

def band (a c d b : ℝ) (S : ℝ → Space → E) (t : ℝ) (x : Space) :=
  (1-ramp d b x) • splice a c (fun _ => 0) S t x

theorem band_smooth (hac : a < c) {S : ℝ → Space → E} (hs : OuterRegular a S) :
    Joint (band a c d b S) := by
  have hw : ContDiff ℝ ∞ (fun q : ℝ × Space => ramp d b q.2) :=
    Real.smoothTransition.contDiff.comp
      ((((contDiff_norm_sq ℝ).comp contDiff_snd).sub contDiff_const).div_const _)
  have h := splice_smooth hac (u := fun _ => 0) contDiff_const hs
  exact (contDiff_const.sub hw).smul h

theorem band_zero (hac : a < c) (hdb : d < b) (S : ℝ → Space → E)
    {x : Space} (hx : ‖x‖^2 ≤ a ∨ b ≤ ‖x‖^2) (t : ℝ) :
    band a c d b S t x = 0 := by
  rcases hx with h|h
  · simp [band,splice_inside hac _ _ h]
  · have he : ramp d b x = 1 := Real.smoothTransition.one_of_one_le
      ((one_le_div (sub_pos.mpr hdb)).mpr (by linarith))
    simp [band,he]

theorem band_periodic {P : ℝ} {S : ℝ → Space → E} (hs : Function.Periodic S P) :
    Function.Periodic (band a c d b S) P := by
  intro s
  funext x
  unfold band splice
  rw [hs]

theorem band_velocity {F : ℝ → Space → Space} (hf : Joint F)
    (hac : a < c) {S : ℝ → Space → Space} (hs : OuterRegular a S) :
    Joint (fun t => curlAt ((F+band a c d b S) t)) ∧
    ∀ s x, divergenceAt (curlAt ((F+band a c d b S) s)) x = 0 := by
  have h : Joint (F+band a c d b S) := hf.add (band_smooth hac hs)
  exact ⟨joint_curl h, fun s => curl_div (joint_slice h s)⟩

theorem band_match (hac : a < c) (hdb : d < b) (F S : ℝ → Space → Space)
    (p q : ℝ → Space → ℝ) {x : Space} (hx : ‖x‖^2 < a ∨ b < ‖x‖^2) (s : ℝ) :
    let U := fun t => curlAt ((F+band a c d b S) t)
    let V := fun t => curlAt (F t)
    U s =ᶠ[𝓝 x] V s ∧
    SimilarityResidual U (p+band a c d b q) s x = SimilarityResidual V p s x := by
  have ht : ∀ᶠ y in 𝓝 x, ‖y‖^2 ≤ a ∨ b ≤ ‖y‖^2 := by
    rcases hx with h|h
    · filter_upwards [(continuous_norm.pow 2).continuousAt.eventually (gt_mem_nhds h)] with y hy
      exact .inl (le_of_lt hy)
    · filter_upwards [(continuous_norm.pow 2).continuousAt.eventually (lt_mem_nhds h)] with y hy
      exact .inr (le_of_lt hy)
  have hu (t : ℝ) : curlAt ((F+band a c d b S) t) =ᶠ[𝓝 x] curlAt (F t) := by
    filter_upwards [eventually_eventually_nhds.mpr ht] with y hy
    apply local_curl_eq
    filter_upwards [hy] with z hz
    simp [band_zero hac hdb S hz]
  refine ⟨hu s,joined_local_momentum (V := fun t => curlAt (F t)) (q := p) hu s ?_⟩
  filter_upwards [ht] with y hy
  simp [band_zero hac hdb q hy]

/-- A radial velocity change comes with a uniquely determined horizontal
gradient coefficient on a positive degree mode. Here D=r d/dr. -/
theorem coupled_tangent (v dv d2v d3v l : ℝ) (hl : 0 < l) :
    let t := (2*v+dv)/l
    let dt := (2*dv+d2v)/l
    let d2t := (2*d2v+d3v)/l
    2*v+dv-l*t = 0 ∧ 2*dv+d2v-l*dt = 0 ∧ 2*d2v+d3v-l*d2t = 0 ∧
      ∀ u, 2*v+dv-l*u = 0 → u = t := by
  dsimp
  refine ⟨?_,?_,?_,?_⟩
  · rw [mul_div_cancel₀ _ hl.ne',sub_self]
  · rw [mul_div_cancel₀ _ hl.ne',sub_self]
  · rw [mul_div_cancel₀ _ hl.ne',sub_self]
  intro u hu
  exact (eq_div_iff hl.ne').mpr (by linarith only [hu])

end IndependentAudit.Tail.Mode
