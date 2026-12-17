import SimilarityObstruction.CorePressure
import Breakdown.Uniqueness.PressureMollifyAux

/-! A compactly supported, solenoidal projection of a pair of opposite
phases. Pressure drops out of the spatial integral by integration by parts. -/
noncomputable section
open Breakdown Metric MeasureTheory
open scoped ContDiff Topology ENNReal
namespace IndependentAudit.Tail.Mode

inductive Zone where
  | core
  | shell

def zoneSet : Zone → Set Space
  | .core => {x | ‖x‖ < 3}
  | .shell => {x | 64 < ‖x‖ ∧ ‖x‖ < 80}

variable (Q : Zone)
theorem zone_open : IsOpen (zoneSet Q) := by
  cases Q
  · exact isOpen_lt continuous_norm continuous_const
  · exact (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)

def offset : Zone → ℝ
  | .core => 0
  | .shell => 5150
def cutoff : (d : Zone) → ContDiffBump (offset d)
  | .core => ⟨5,8,by norm_num,by norm_num⟩
  | .shell => ⟨1000,1050,by norm_num,by norm_num⟩

def alpha (k r : ℝ) := ((83+39*r)*10 + 4*r*k^2)/(1+r)^12
def beta (k r : ℝ) := ((r-83)*k)/(1+r)^12
def signal (k t r : ℝ) :=
  alpha k r * Real.cos (k*phase t r) + beta k r * Real.sin (k*phase t r)
def test (k t : ℝ) := field (fun r => cutoff Q r * signal k t r) A

theorem signal_formula (k t r : ℝ) (hr : 0 ≤ r) :
    linear (wave k) t r = signal k t r := by
  have hs := wave_smooth k
  have h₀ := hs.differentiable (by simp)
  have h₁ : Differentiable ℝ (H (wave k)) :=
    (h₀.const_mul 10).add ((contDiff_infty_iff_deriv.mp hs).2.differentiable (by simp))
  have hd (u : ℝ) : deriv (H (wave k)) u =
      10*(-Real.sin (k*u)*k) - Real.cos (k*u)*k*k := by
    have he := (((hasDerivAt_id' u).const_mul k).cos.const_mul 10).sub
      (((hasDerivAt_id' u).const_mul k).sin.mul_const k)
    rw [funext (wave_H k)]
    erw [he.deriv]
    simp
  rw [linear_formula h₀ h₁ t hr,hd,wave_H]
  unfold signal alpha beta
  ring

theorem signal_shift {k : ℝ} (hk : k ≠ 0) (t r : ℝ) :
    signal k (t+Real.pi/k) r = -signal k t r := by
  have he : k*phase (t+Real.pi/k) r = k*phase t r + Real.pi := by
    unfold phase
    field_simp
    ring
  unfold signal
  rw [he, Real.cos_add_pi,Real.sin_add_pi]
  ring

theorem signal_square {k : ℝ} (hk : k ≠ 0) (t r : ℝ) :
    signal k t r ^ 2 + signal k (t+Real.pi/(2*k)) r ^ 2 =
    alpha k r ^ 2 + beta k r ^ 2 := by
  have he : k*phase (t+Real.pi/(2*k)) r = k*phase t r + Real.pi/2 := by
    unfold phase
    field_simp
    ring
  unfold signal
  rw [he, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  linear_combination (alpha k r^2+beta k r^2) * Real.sin_sq_add_cos_sq (k*phase t r)

theorem test_smooth (k t : ℝ) : ContDiff ℝ ∞ (test Q k t) := by
  have hg : ContDiff ℝ ∞ (fun x : Space => ‖x‖^2) := contDiff_norm_sq ℝ
  have hf : ContDiff ℝ ∞ (fun x : Space => signal k t (‖x‖^2)) := by
    unfold signal alpha beta phase
    fun_prop (disch := intros; positivity)
  exact (((cutoff Q).contDiff.comp hg).mul hf).smul explicit_angular.smooth

theorem test_solenoidal (k t : ℝ) (x : Space) : divergenceAt (test Q k t) x = 0 := by
  refine field_solenoidal explicit_angular.smooth ?_ x (tangent x) (solenoidal x)
  intro r hr
  refine (((cutoff Q).contDiff (n := 1)).differentiable (by simp) _).mul ?_
  unfold signal alpha beta phase
  fun_prop (disch := positivity)

theorem test_zero (k t : ℝ) (x : Space) (h : x ∉ zoneSet Q) : test Q k t x = 0 := by
  have hz : cutoff Q (‖x‖^2) = 0 := by
    apply (cutoff Q).zero_of_le_dist
    rw [Real.dist_eq]
    cases Q
    · change ¬ ‖x‖ < 3 at h
      change 8 ≤ |‖x‖^2 - 0|
      rw [sub_zero,abs_of_nonneg (sq_nonneg _)]
      nlinarith
    · change ¬ (64 < ‖x‖ ∧ ‖x‖ < 80) at h
      change 1050 ≤ |‖x‖^2 - 5150|
      by_cases hx : ‖x‖ ≤ 64
      · exact le_trans (by nlinarith [norm_nonneg x]) (neg_le_abs (‖x‖^2 - 5150))
      · have hy := not_lt.mp (fun h' => h ⟨lt_of_not_ge hx,h'⟩)
        exact le_trans (by nlinarith) (le_abs_self (‖x‖^2 - 5150))
  simp [test,field,hz]

theorem test_outside (k t : ℝ) (x : Space) (h : 80 ≤ ‖x‖) : test Q k t x = 0 := by
  apply test_zero Q
  cases Q
  · exact not_lt.mpr (show 3 ≤ ‖x‖ by linarith)
  · exact fun hx => (not_lt.mpr h) hx.2

theorem test_compact (k t : ℝ) : HasCompactSupport (test Q k t) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:Space) 80)
  intro x hx
  rw [mem_closedBall,dist_zero_right,not_le] at hx
  exact test_outside Q k t x hx.le

theorem test_pressure (k t : ℝ) {p : Space → ℝ} (hp : ContDiff ℝ ∞ p) :
    (∫ x, inner ℝ (gradientAt p x) (test Q k t x)) = 0 := by
  rw [Internal.PressureMollify.integral_inner_gradientAt hp (test_smooth Q k t) (test_compact Q k t)]
  simp [test_solenoidal]

theorem pressure_integrable (k t : ℝ) {p : Space → ℝ} (hp : ContDiff ℝ ∞ p) :
    Integrable (fun x => inner ℝ (gradientAt p x) (test Q k t x)) := by
  have hg : Continuous (gradientAt p) := by
    unfold gradientAt
    exact continuous_finsetSum _ (fun i _ =>
      (Internal.PressureMollify.contDiff_fderiv_apply hp _).continuous.smul continuous_const)
  apply (hg.inner (𝕜 := ℝ) (test_smooth Q k t).continuous).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_closedBall (0:Space) 80)
  intro x hx
  rw [mem_closedBall,dist_zero_right,not_le] at hx
  simp [test_outside Q k t x hx.le]

def agrees (W : ℝ → Space → Space) (k : ℝ) :=
  ∀ s x, x ∈ zoneSet Q → W s x = trial (wave k) A s x

theorem local_momentum {k : ℝ} {W : ℝ → Space → Space} (he : agrees Q W k)
    (p : ℝ → Space → ℝ) (t : ℝ) {x : Space} (hx : x ∈ zoneSet Q) :
    SimilarityResidual W p t x = signal k t (‖x‖^2) • A x +
    radial (wave k) t (‖x‖^2)^2 • advectionAt A x + gradientAt (p t) x := by
  have hv : W t =ᶠ[𝓝 x] trial (wave k) A t := by
    filter_upwards [(zone_open Q).mem_nhds hx]
      with y hy
    exact he t y hy
  have ht : (fun s => W s x) = (fun s => trial (wave k) A s x) :=
    funext fun s => he s x hx
  rw [← signal_formula k t _ (sq_nonneg _),← actual_residual (wave_smooth k) explicit_angular]
  have hzero : gradientAt (fun _ : Space => 0) x = 0 := by simp [gradientAt]
  unfold SimilarityResidual advectionAt sumSecondPartialsAt
  simp only [ht,hv.eq_of_nhds,hv.fderiv_eq,(hv.iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds,
    hzero,add_zero]

def cross (k t : ℝ) (p : ℝ → Space → ℝ) (x : Space) :=
  inner ℝ (gradientAt (p t - p (t+Real.pi/k)) x) (test Q k t x)

theorem pair_test {k : ℝ} (hk : k ≠ 0) {W : ℝ → Space → Space} (he : agrees Q W k)
    (p : ℝ → Space → ℝ) (hp : ∀ t, ContDiff ℝ ∞ (p t)) (t : ℝ) (x : Space) :
    2*‖test Q k t x‖^2 + 2*cross Q k t p x ≤
    ‖SimilarityResidual W p t x‖^2 + ‖SimilarityResidual W p (t+Real.pi/k) x‖^2 := by
  by_cases hx : x ∉ zoneSet Q
  · simp only [cross,test_zero Q k t x hx,inner_zero_right,norm_zero]
    nlinarith [sq_nonneg ‖SimilarityResidual W p t x‖,
      sq_nonneg ‖SimilarityResidual W p (t+Real.pi/k) x‖]
  have hsub : gradientAt (p t - p (t+Real.pi/k)) x =
      gradientAt (p t) x - gradientAt (p (t+Real.pi/k)) x := by
    have hd (u : ℝ) := (hp u).differentiable (by simp) x
    simp only [gradientAt,fderiv_sub (hd _) (hd _),sub_apply,sub_smul,Finset.sum_sub_distrib]
  let v := signal k t (‖x‖^2) • A x
  let X := test Q k t x
  let D := SimilarityResidual W p t x
  let E := SimilarityResidual W p (t+Real.pi/k) x
  have hproj : ‖X‖^2 ≤ inner ℝ v X := by
    have heq : X = cutoff Q (‖x‖^2) • v := by unfold X v test field; rw [mul_smul]
    rw [heq,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inner_smul_right,real_inner_self_eq_norm_sq]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact pow_le_of_le_one (cutoff Q).nonneg (cutoff Q).le_one (by decide)
  have hd : D - E = (2:ℝ) • v + gradientAt (p t - p (t+Real.pi/k)) x := by
    unfold D E v
    rw [local_momentum Q he p t (not_not.mp hx),local_momentum Q he p _ (not_not.mp hx),
      signal_shift hk, radial_opposite hk,neg_sq,neg_smul,hsub,two_smul]
    abel
  have hi := congrArg (fun z => inner ℝ z X) hd
  simp only [inner_sub_left,inner_add_left,real_inner_smul_left] at hi
  have h₁ := sq_nonneg ‖D-X‖
  have h₂ := sq_nonneg ‖E+X‖
  rw [norm_sub_sq_real] at h₁
  rw [norm_add_sq_real] at h₂
  change 2*‖X‖^2 + 2*inner ℝ (gradientAt (p t - p (t+Real.pi/k)) x) X ≤ ‖D‖^2+‖E‖^2
  linarith only [hi,h₁,h₂,hproj]

end IndependentAudit.Tail.Mode
