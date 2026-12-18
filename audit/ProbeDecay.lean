import Breakdown.CellReduction.AdjointEntryDefs
import Breakdown.Cert.SigmaProfileOfHeld

/-! Uniform polynomial decay of the derivatives of periodic fields with
bounded spatial support. The bounds here are existential. -/
noncomputable section
open Breakdown Breakdown.Cert Breakdown.AdjointDefect Filter
open scoped ContDiff Topology
namespace IndependentAudit.ProbeField

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def vanishes (G : ℝ → Space → E) : Prop := ∀ s x, 1100 < ‖x‖ → G s x = 0

omit [NormedSpace ℝ E] in
theorem decay_bound {G : ℝ → Space → E} (hc : Continuous fun z : ℝ × Space => G z.1 z.2)
    (hp : IsTimePeriodic G) (hz : vanishes G) (a : ℝ) :
    ∃ C : ℝ, ∀ D ≥ C, ∀ s x, ‖G s x‖ ≤ D / (1+‖x‖)^a := by
  have hw : Continuous (fun z : ℝ × Space => ‖G z.1 z.2‖ * (1+‖z.2‖)^a) :=
    hc.norm.mul (((continuous_const (y := (1:ℝ))).add continuous_snd.norm).rpow_const (fun z => .inl (by dsimp; positivity)))
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    (isCompact_closedBall (0:Space) 1100)).exists_bound_of_continuousOn hw.continuousOn
  refine ⟨max C 0, fun D hD s x => ?_⟩
  rw [le_div_iff₀ (by positivity)]
  by_cases hh : 1100 < ‖x‖
  · rw [hz s x hh,norm_zero,zero_mul]
    exact (le_max_right _ _).trans hD
  obtain ⟨n,hn⟩ := existsUnique_sub_zsmul_mem_Ico zero_lt_one s 0
  have hm : s+(-n) • (1:ℝ) ∈ Set.Ico (0:ℝ) 1 := by simpa [sub_eq_add_neg] using hn.1
  have hpx : Function.Periodic (fun t => G t x) 1 := fun t => hp t x
  have hl := hC (s+(-n) • (1:ℝ),x) ⟨⟨hm.1,hm.2.le⟩,by simpa using le_of_not_gt hh⟩
  have he : G (s+(-n) • (1:ℝ)) x = G s x := hpx.zsmul (-n) s
  rw [← he]
  refine (le_abs_self _).trans (?_ : _ ≤ D)
  exact (show _ ≤ C by simpa only [Real.norm_eq_abs] using hl).trans ((le_max_left _ _).trans hD)

namespace vanishes
theorem gradient {G : ℝ → Space → E} (hz : vanishes G) :
    vanishes (fun s => fderiv ℝ (G s)) := by
  intro s x hx
  have he : G s =ᶠ[𝓝 x] (fun _ => (0:E)) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact hz s y hy
  change fderiv ℝ (G s) x = 0
  rw [he.fderiv_eq (𝕜 := ℝ)]
  simp

end vanishes

variable {W : ℝ → Space → Space}

theorem time_cont (h : ContDiff ℝ ∞ (fun z : ℝ × Space => W z.1 z.2)) :
    Continuous (fun z : ℝ × Space => timeDerivative W z.1 z.2) := by
  have ht : ContDiff ℝ 0 (fun z : ℝ × Space => fderiv ℝ (fun s => W s z.2) z.1) :=
    ContDiff.fderiv (f := fun (z : ℝ × Space) (s : ℝ) => W s z.2) (g := fun z => z.1)
      (h.comp (contDiff_snd.prodMk contDiff_fst.snd)) contDiff_fst (by simp)
  exact ht.continuous.clm_apply (continuous_const (y := (1:ℝ)))

theorem time_period (hp : IsTimePeriodic W) : IsTimePeriodic (timeDerivative W) := by
  intro s x
  unfold timeDerivative
  rw [← deriv_comp_add_const]
  simp only [hp _ x]

namespace vanishes
theorem time (hz : vanishes W) : vanishes (timeDerivative W) := by
  intro s x hx
  simp [timeDerivative,fun t => hz t x hx]

end vanishes

theorem space_smooth (h : ContDiff ℝ ∞ (fun z : ℝ × Space => W z.1 z.2)) :
    ContDiff ℝ 2 (fun z : ℝ × Space => fderiv ℝ (W z.1) z.2) :=
  ContDiff.fderiv (f := fun (z : ℝ × Space) (x : Space) => W z.1 x) (g := fun z => z.2)
    (h.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd
    (by
      have htop (n : ℕ) : ((n : WithTop ℕ∞) + 1) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
        exact_mod_cast le_top
      exact htop 2)

theorem space_second (h : ContDiff ℝ ∞ (fun z : ℝ × Space => W z.1 z.2)) :
    Continuous (fun z : ℝ × Space => secondDeriv (W z.1) z.2) := by
  have ht : ContDiff ℝ 0 (fun z : ℝ × Space => fderiv ℝ (fderiv ℝ (W z.1)) z.2) :=
    ContDiff.fderiv (f := fun (z : ℝ × Space) (x : Space) => fderiv ℝ (W z.1) x)
      (g := fun z => z.2) ((space_smooth h).comp (contDiff_fst.fst.prodMk contDiff_snd))
      contDiff_snd (by norm_num)
  exact ht.continuous

end IndependentAudit.ProbeField
namespace IndependentAudit
#print axioms ProbeField.decay_bound
#print axioms ProbeField.vanishes.gradient
#print axioms ProbeField.time_cont
#print axioms ProbeField.time_period
#print axioms ProbeField.vanishes.time
#print axioms ProbeField.space_smooth
#print axioms ProbeField.space_second
end IndependentAudit
