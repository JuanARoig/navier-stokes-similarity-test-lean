import WeakCorrection
import Bounds

/-! An actuator can cancel a raw defect in a test direction only temporarily.
At the parameter selected by the zero-multiplier theorem, the unforced
perturbation itself must be able to account for the whole tested defect. -/
noncomputable section
open Breakdown Breakdown.Cert
set_option maxHeartbeats 1200000
namespace IndependentAudit.Correction

variable {k : ℕ} {d : ExtendedCertificateData k} {q : Fin k → ℝ}
  {φ : ℝ → Space → Space} {f : HH} {κ : Fin k → ℝ}

def firstVariation (d : ExtendedCertificateData k) (q : Fin k → ℝ) (f : HH) : HH :=
  f + convection d.toCertificateData q (freeInv (d.period q) f)

/-- Bound the adjoint functional relative to the space-time gradient norm.
No estimate of the multipliers or their supports occurs in this definition. -/
def adjointBound (d : ExtendedCertificateData k) (q : Fin k → ℝ)
    (φ : ℝ → Space → Space) (K : ℝ) : Prop :=
  ∀ f : HH, f ∈ invariantHH d.symmetries →
    |inner ℝ (firstVariation d q f) (testInHH φ)| ≤ K * ‖gradCLM (freeInv (d.period q) f)‖

theorem remove_force {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u a b w t y : E} {r : ℝ} (he : u + b + w + y = 0)
    (ha : b = -a) (hd : inner ℝ y t = r + inner ℝ a t) :
    r + inner ℝ u t + inner ℝ w t = 0 := by
  have e := congrArg (fun v : E => inner ℝ v t) he
  simp only [ha, inner_add_left, inner_neg_left, inner_zero_left, hd] at e
  linarith only [e]

theorem root_identity (hd : IsExtendedCertificate d) (hq : q ∈ d.params)
    (hf : d.IsHeldSolution q f κ) (hz : d.multiplier q + κ = 0)
    (ht : IsSpaceTimeTestField φ) :
    raw (d.period q) (d.profile q) φ + inner ℝ (firstVariation d q f) (testInHH φ)
      + inner ℝ (productH (freeInv (d.period q) f) (freeInv (d.period q) f)) (testInHH φ) = 0 := by
  have hκ : κ = -d.multiplier q := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hz)
  have ha : actuatorH d.toCertificateData κ = -actuatorH d.toCertificateData (d.multiplier q) :=
    (congrArg (actuatorH d.toCertificateData) hκ).trans (map_neg _ _)
  exact remove_force (u := firstVariation d q f) hf.equation ha (projection_formula hd hq ht)

theorem grad_scalar {b g E : ℝ} (ha : b^2 + (39/50)*g^2 ≤ E) (hp : 0 ≤ E)
    (he : Real.sqrt E ≤ 0.014964) : g ≤ 0.016944 := by
  nlinarith only [ha,Real.sq_sqrt hp,sq_nonneg b,Real.sqrt_nonneg E,he]

theorem combine_scalar {a b r K : ℝ} (hx : r + a + b = 0)
    (ha : |a| ≤ K * 0.016944) (hb : |b| ≤ 0.000077 * 1) :
    |r| ≤ K * 0.016944 + 0.000077 := by
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith

theorem velocity_limits (hd : IsExtendedCertificate d) (hf : d.IsHeldSolution q f κ)
    (hw : d.weight = 39/50) (hs : d.sizeBound < 0.007482) (hu : d.supBound < 0.016943) :
    ‖gradCLM (freeInv (d.period q) f)‖ ≤ 0.016944 ∧
    ‖productH (freeInv (d.period q) f) (freeInv (d.period q) f)‖ ≤ 0.000077 := by
  let u := freeInv (d.period q) f
  have ha : IsAdmissibleWeight d.weightFn d.weight :=
    ⟨hd.weight_pos, hd.weightFn_measurable, hd.weightFn_lower, d.weightMax, hd.weightFn_upper⟩
  rw [hw] at ha
  have hp : ∀ y, 0 ≤ d.weightFn y := fun y => hd.weight_pos.le.trans (hd.weightFn_lower y)
  have he : Real.sqrt (energyW d.weightFn u) ≤ 0.014964 :=
    (Internal.HeldContracts.sqrt_energyW_le_sizeZ _ u κ).trans
      (hf.size.trans (by linarith only [hs]))
  constructor
  · have hg := Internal.HeldMetric.energyW_ge ha hd.weightFn_upper u
    exact grad_scalar hg (Internal.ExtendedStiffEnclosure.energyW_nonneg_of_weight hp u) he
  · have hfin : supGrad u < ⊤ := lt_of_le_of_lt hf.sup ENNReal.ofReal_lt_top
    have hv : (supGrad u).toReal ≤ 0.016943 := by
      have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hf.sup
      exact hle.trans ((ENNReal.toReal_ofReal hd.supBound_pos.le).le.trans hu.le)
    have hb := (nonlinear _ _ ha u u hfin).2.2
    refine hb.trans ?_
    have hcoef := mul_le_mul factor_bounds.2.le he (Real.sqrt_nonneg _) (by norm_num)
    exact (mul_le_mul hcoef hv ENNReal.toReal_nonneg (by norm_num)).trans (by norm_num)

theorem root_budget (hd : IsExtendedCertificate d) (hq : q ∈ d.params)
    (hf : d.IsHeldSolution q f κ) (hz : d.multiplier q + κ = 0)
    (hw : d.weight = 39/50) (hs : d.sizeBound < 0.007482) (hu : d.supBound < 0.016943)
    (ht : IsSpaceTimeTestField φ) (hn : ‖testInHH φ‖ ≤ 1)
    {K : ℝ} (hk : 0 ≤ K) (had : adjointBound d q φ K) :
    |raw (d.period q) (d.profile q) φ| ≤ K * 0.016944 + 0.000077 := by
  obtain ⟨hg,hb⟩ := velocity_limits hd hf hw hs hu
  have hl := (had f hf.invariant).trans (mul_le_mul_of_nonneg_left hg hk)
  have hp := (abs_real_inner_le_norm (productH (freeInv (d.period q) f)
    (freeInv (d.period q) f)) (testInHH φ)).trans
      (mul_le_mul hb hn (norm_nonneg (testInHH φ)) (by norm_num))
  exact combine_scalar (root_identity hd hq hf hz ht) hl hp

/-- One parameter must pass *every* test at once. -/
theorem some_parameter (hd : IsExtendedCertificate d)
    (hw : d.weight = 39/50) (hs : d.sizeBound < 0.007482) (hu : d.supBound < 0.016943) :
    ∃ q ∈ d.params, ∀ φ, IsSpaceTimeTestField φ → ‖testInHH φ‖ ≤ 1 →
      ∀ K, 0 ≤ K → adjointBound d.withUnitWeight.atProfile q φ K →
      |raw (d.period q) (d.profile q) φ| ≤ K * 0.016944 + 0.000077 := by
  obtain ⟨q,hq,f,κ,hf,hz⟩ := selected hd
  exact ⟨q,hq,fun _ ht hn _ hk had =>
    root_budget (normalized hd).certificate hq hf hz hw hs hu ht hn hk had⟩

end IndependentAudit.Correction
namespace IndependentAudit
#print axioms Correction.remove_force
#print axioms Correction.grad_scalar
#print axioms Correction.combine_scalar
#print axioms Correction.root_identity
#print axioms Correction.velocity_limits
#print axioms Correction.root_budget
#print axioms Correction.some_parameter
end IndependentAudit
