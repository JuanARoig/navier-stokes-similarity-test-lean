import ProbeRegular

/-! A test can depend on the proposed period, phase and leading angular data.
The analytic obligations hold for every smooth periodic potential supported
inside the probe radius. -/
noncomputable section
open Breakdown Breakdown.Cert Breakdown.AdjointDefect IndependentAudit.Tail.Mode
open IndependentAudit.ProbeField Filter
open scoped ContDiff Topology
namespace IndependentAudit.Moving

structure Packet where
  A : ℝ → Space → Space
  regular : ContDiff ℝ ∞ (fun z : ℝ × Space => A z.1 z.2)
  period : IsTimePeriodic A
  support : vanishes A

def wave (a : Packet) (s : ℝ) := Breakdown.Periodic.curlAt (a.A s)
def lifted (a : Packet) (s : ℝ) (x : Space) := cutoff s • wave a s x

theorem wave_smooth (a : Packet) : ContDiff ℝ ∞ (fun z : ℝ × Space => wave a z.1 z.2) :=
  joint_curl (f := a.A) a.regular

theorem wave_div (a : Packet) (s : ℝ) (x : Space) : divergenceAt (wave a s) x = 0 :=
  curl_div (joint_slice (f := a.A) a.regular s) x

theorem wave_period (a : Packet) : IsTimePeriodic (wave a) := by
  intro s x
  unfold wave
  rw [show a.A (s+1) = a.A s from funext (a.period s)]

theorem wave_zero (a : Packet) : vanishes (wave a) := by
  intro s x hx
  have hg : fderiv ℝ (a.A s) x = 0 := a.support.gradient s x hx
  simp [wave,curl_triple,Breakdown.Periodic.partialAt,hg,triple]

theorem test (a : Packet) : IsSpaceTimeTestField (lifted a) := by
  refine ⟨?_,?_,?_⟩
  · have hc : ContDiff ℝ ∞ cutoff :=
      (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
        Real.smoothTransition.contDiff
    exact (hc.comp contDiff_fst).smul (wave_smooth a)
  · apply HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := (-1:ℝ)) (b := 1)).prod (isCompact_closedBall (0:Space) 1100))
    intro z hz
    change lifted a z.1 z.2 ≠ 0 at hz
    constructor
    · apply abs_le.mp
      by_contra! hh
      exact hz (by simp [lifted,cutoff_zero _ hh.le])
    · rw [Metric.mem_closedBall,dist_zero_right]
      by_contra! hh
      exact hz (by simp [lifted,wave_zero a _ _ hh])
  intro s x
  have hv := ((joint_slice (f := wave a) (wave_smooth a) s).differentiable (by simp) x)
  have hd : fderiv ℝ (lifted a s) x = cutoff s • fderiv ℝ (wave a s) x :=
    (hv.hasFDerivAt.const_smul (cutoff s)).fderiv
  have h := wave_div a s x
  unfold divergenceAt at h ⊢
  simp only [hd,smul_apply,PiLp.smul_apply,smul_eq_mul,← Finset.mul_sum,h,mul_zero]

theorem recover (a : Packet) : periodize (lifted a) = (wave a) := by
  funext s x
  obtain ⟨n,hn⟩ := existsUnique_sub_zsmul_mem_Ico zero_lt_one s 0
  have hm : s-(n:ℝ) ∈ Set.Ico (0:ℝ) 1 := by simpa using hn.1
  let t := s-(n:ℝ)
  have aux : periodize (lifted a) t x = (wave a) t x := by
    unfold periodize
    rw [tsum_eq_sum (s := ({-1,0} : Finset ℤ))]
    · have ht : t ∈ Set.Ico (0:ℝ) 1 := hm
      have hw : (wave a) (t-1) x = (wave a) t x := by simpa using (wave_period a (t-1) x).symm
      simp only [Finset.sum_insert (by decide : (-1:ℤ) ∉ ({0} : Finset ℤ)), Finset.sum_singleton,
        Int.cast_neg, Int.cast_one, Int.cast_zero, add_zero, ← sub_eq_add_neg, lifted,hw,cutoff,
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
      simp [lifted,cutoff_zero _ h]
  have hp : Function.Periodic (fun t => periodize (lifted a) t x) 1 :=
    fun t => Internal.TestPairing.periodize_periodic t x
  have hw : Function.Periodic (fun t => (wave a) t x) 1 := fun t => wave_period a t x
  simpa [t,sub_eq_add_neg] using
    ((hp.zsmul (-n) s).symm.trans (by simpa [t,sub_eq_add_neg] using aux :
      periodize (lifted a) (s+(-n) • (1:ℝ)) x = (wave a) (s+(-n) • (1:ℝ)) x)).trans (hw.zsmul (-n) s)

theorem wave_regular (a : Packet) : ∀ᶠ C : ℝ in atTop, IsAdjointField (wave a) C 3 := by
  have hz := wave_zero a
  have h2 : IsTimePeriodic (fun s => secondDeriv ((wave a) s)) := by
    intro s x
    dsimp only
    rw [show (wave a) (s+1) = (wave a) s from funext ((wave_period a) s)]
  obtain ⟨a₀,ha⟩ := decay_bound (wave_smooth a).continuous (wave_period a) hz 3
  obtain ⟨b,hb⟩ := decay_bound (time_cont (wave_smooth a)) (time_period (wave_period a)) hz.time 3
  obtain ⟨c,hc⟩ := decay_bound (space_smooth (wave_smooth a)).continuous
    (gradient_period (wave_period a)) hz.gradient (3+1)
  obtain ⟨d,hd⟩ := decay_bound (space_second (wave_smooth a)) h2 hz.gradient.gradient 3
  filter_upwards [eventually_ge_atTop a₀,eventually_ge_atTop b,eventually_ge_atTop c,
    eventually_ge_atTop d] with C h1 h2' h3 h4
  have hs (s : ℝ) : ContDiff ℝ 2 ((wave a) s) :=
    ((wave_smooth a).comp (contDiff_const.prodMk contDiff_id)).of_le (by
      have htop (n : ℕ) : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
      exact htop 2)
  refine ⟨by norm_num, (wave_smooth a).of_le (by simp),(wave_period a),(wave_div a),
    fun s j => Breakdown.Cert.Internal.SigmaProfileOfHeld.isWeakGradient_column_of_contDiff
      (hs s) j,fun s x => ⟨ha C h1 s x,hb C h2' s x,hc C h3 s x⟩,
    fun s => Eventually.of_forall (hd C h4 s),fun s => ?_⟩
  have hg : ContDiff ℝ 1 (fderiv ℝ ((wave a) s)) := (hs s).fderiv_right (by norm_num)
  exact Eventually.of_forall (hg.differentiable one_ne_zero)

theorem potential_ok (a : Packet) : ∀ᶠ C : ℝ in atTop, IsCurlPotential (wave a) a.A C 3 := by
  have hz := a.support
  obtain ⟨a₀,ha⟩ := decay_bound a.regular.continuous a.period hz 3
  obtain ⟨b,hb⟩ := decay_bound (time_cont a.regular) (time_period a.period) hz.time 3
  obtain ⟨c,hc⟩ := decay_bound (space_smooth a.regular).continuous
    (gradient_period a.period) hz.gradient (3+1)
  filter_upwards [eventually_ge_atTop a₀,eventually_ge_atTop b,eventually_ge_atTop c]
    with C h1 h2 h3
  refine ⟨by norm_num,a.regular.of_le (by simp),a.period,?_,
    fun s x => ⟨ha C h1 s x,hb C h2 s x,hc C h3 s x⟩⟩
  intro s x
  unfold wave
  rw [curl_triple]
  rfl

theorem regular (a : Packet) :
    ∃ C : ℝ, IsAdjointField (periodize (lifted a)) C 3 ∧
      IsCurlPotential (periodize (lifted a)) a.A C 3 := by
  rw [recover]
  exact ((wave_regular a).and (potential_ok a)).exists

end IndependentAudit.Moving
namespace IndependentAudit
#print axioms Moving.wave_smooth
#print axioms Moving.wave_div
#print axioms Moving.wave_period
#print axioms Moving.wave_zero
#print axioms Moving.test
#print axioms Moving.recover
#print axioms Moving.wave_regular
#print axioms Moving.potential_ok
#print axioms Moving.regular
end IndependentAudit
