import Strain

/-! Splice through the vector potential. The outer input can be singular at
zero. Smoothness is required only where its coefficient can be nonzero. -/
noncomputable section
open Breakdown Breakdown.Periodic IndependentAudit.Plane Filter
open scoped ContDiff Topology
namespace IndependentAudit.Tail.Mode

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev OuterRegular (a : ℝ) (F : ℝ → Space → E) :=
  ∀ q : ℝ × Space, a ≤ ‖q.2‖^2 → ContDiffAt ℝ ∞ (Function.uncurry F) q

def ramp (a b : ℝ) (x : Space) :=
  Real.smoothTransition ((‖x‖^2-a)/(b-a))

def splice (a b : ℝ) (u : Space → E) (F : ℝ → Space → E) (s : ℝ) (x : Space) :=
  u x + ramp a b x • (F s x - u x)

variable {a b : ℝ} {x : Space}

theorem splice_inside (hab : a < b) (u : Space → E) (F : ℝ → Space → E)
    (hx : ‖x‖^2 ≤ a) (s : ℝ) : splice a b u F s x = u x := by
  have h : ramp a b x = 0 := Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr hab.le))
  simp [splice,h]

theorem splice_outside (hab : a < b) (u : Space → E) (F : ℝ → Space → E)
    (hx : b ≤ ‖x‖^2) (s : ℝ) : splice a b u F s x = F s x := by
  have h : ramp a b x = 1 := Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.mpr hab)).mpr (by linarith))
  simp [splice,h]

theorem splice_smooth (hab : a < b) {u : Space → E} {F : ℝ → Space → E}
    (hu : Smooth u) (hf : OuterRegular a F) : Joint (splice a b u F) := by
  have h : ContDiff ℝ ∞ (fun q : ℝ × Space => u q.2) := hu.comp contDiff_snd
  have hw : ContDiff ℝ ∞ (fun q : ℝ × Space => ramp a b q.2) :=
    Real.smoothTransition.contDiff.comp
      ((((contDiff_norm_sq ℝ).comp contDiff_snd).sub contDiff_const).div_const _)
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases hq : a ≤ ‖q.2‖^2
  · exact h.contDiffAt.add (hw.contDiffAt.smul ((hf q hq).sub h.contDiffAt))
  · have he : Function.uncurry (splice a b u F) =ᶠ[𝓝 q] fun p => u p.2 := by
      filter_upwards [((continuous_snd.norm.pow 2).continuousAt.eventually
        (gt_mem_nhds (lt_of_not_ge hq)) : ∀ᶠ p : ℝ × Space in 𝓝 q, ‖p.2‖^2 < a)] with p hp
      exact splice_inside hab u F hp.le p.1
    exact h.contDiffAt.congr_of_eventuallyEq he

def joined (a b d : ℝ) (F : ℝ → Space → Space) (s : ℝ) :=
  curlAt (splice a b (stream d) F s)
def joinedP (a b d : ℝ) (p : ℝ → Space → ℝ) := splice a b (strainP d) p

theorem join_regular (hab : a < b) (d : ℝ) {F : ℝ → Space → Space} {p : ℝ → Space → ℝ}
    (hf : OuterRegular a F) (hp : OuterRegular a p) :
    Joint (joined a b d F) ∧ Joint (joinedP a b d p) ∧
    ∀ s x, divergenceAt (joined a b d F s) x = 0 := by
  have h := splice_smooth hab (strain_regular d).2.2 hf
  exact ⟨joint_curl h,splice_smooth hab (strain_regular d).2.1 hp,
    fun s => curl_div (joint_slice h s)⟩

theorem local_curl_eq {F G : Space → Space} (h : F =ᶠ[𝓝 x] G) :
    curlAt F x = curlAt G x := by simp [curlAt,partialAt,h.fderiv_eq]

theorem joined_local_momentum {U V : ℝ → Space → Space} {p q : ℝ → Space → ℝ}
    (h : ∀ t, U t =ᶠ[𝓝 x] V t) (s : ℝ) (hp : p s =ᶠ[𝓝 x] q s) :
    SimilarityResidual U p s x = SimilarityResidual V q s x := by
  have ht : (fun t => U t x) = (fun t => V t x) := funext fun t => (h t).eq_of_nhds
  unfold SimilarityResidual advectionAt sumSecondPartialsAt gradientAt
  simp only [ht,(h s).eq_of_nhds,(h s).fderiv_eq,hp.fderiv_eq,
    ((h s).iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds]

theorem exact_interior (hab : a < b) (d : ℝ) (F : ℝ → Space → Space) (p : ℝ → Space → ℝ)
    (hx : ‖x‖^2 < a) (s : ℝ) :
    joined a b d F s =ᶠ[𝓝 x] strain d ∧ joinedP a b d p s =ᶠ[𝓝 x] strainP d ∧
    SimilarityResidual (joined a b d F) (joinedP a b d p) s x = 0 := by
  have hloc : ∀ᶠ y in 𝓝 x, ‖y‖^2 < a :=
    (continuous_norm.pow 2).continuousAt.eventually (gt_mem_nhds hx)
  have h (t : ℝ) : joined a b d F t =ᶠ[𝓝 x] strain d := by
    rw [← stream_curl]
    filter_upwards [eventually_eventually_nhds.mpr hloc] with y hy
    exact local_curl_eq (hy.mono fun _ hz => splice_inside hab _ _ hz.le t)
  have hp : joinedP a b d p s =ᶠ[𝓝 x] strainP d :=
    hloc.mono fun _ hy => splice_inside hab _ _ hy.le s
  exact ⟨h s,hp,(joined_local_momentum (V := fun _ => strain d) (q := fun _ => strainP d)
    h s hp).trans (strain_solves d s x).2⟩

theorem exact_exterior (hab : a < b) (d : ℝ) (F : ℝ → Space → Space) (p : ℝ → Space → ℝ)
    (hx : b < ‖x‖^2) (s : ℝ) :
    joined a b d F s =ᶠ[𝓝 x] curlAt (F s) ∧ joinedP a b d p s =ᶠ[𝓝 x] p s ∧
    SimilarityResidual (joined a b d F) (joinedP a b d p) s x =
      SimilarityResidual (fun t => curlAt (F t)) p s x := by
  have hloc : ∀ᶠ y in 𝓝 x, b < ‖y‖^2 :=
    (continuous_norm.pow 2).continuousAt.eventually (lt_mem_nhds hx)
  have h (t : ℝ) : joined a b d F t =ᶠ[𝓝 x] curlAt (F t) := by
    filter_upwards [eventually_eventually_nhds.mpr hloc] with y hy
    exact local_curl_eq (hy.mono fun _ hz => splice_outside hab _ _ hz.le t)
  have hp : joinedP a b d p s =ᶠ[𝓝 x] p s :=
    hloc.mono fun _ hy => splice_outside hab _ _ hy.le s
  exact ⟨h s,hp,joined_local_momentum (V := fun t => curlAt (F t)) (q := p) h s hp⟩

theorem join_period {P : ℝ} (d : ℝ) {F : ℝ → Space → Space} {p : ℝ → Space → ℝ}
    (hf : Function.Periodic F P) (hp : Function.Periodic p P) :
    Function.Periodic (joined a b d F) P ∧ Function.Periodic (joinedP a b d p) P := by
  constructor
  · intro s
    unfold joined splice
    rw [hf s]
  · intro s
    funext y
    unfold joinedP splice
    rw [hp s]

end IndependentAudit.Tail.Mode

namespace IndependentAudit
#print axioms Tail.Mode.splice_inside
#print axioms Tail.Mode.splice_outside
#print axioms Tail.Mode.splice_smooth
#print axioms Tail.Mode.join_regular
#print axioms Tail.Mode.local_curl_eq
#print axioms Tail.Mode.joined_local_momentum
#print axioms Tail.Mode.exact_interior
#print axioms Tail.Mode.exact_exterior
#print axioms Tail.Mode.join_period
end IndependentAudit
