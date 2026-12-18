import CellProbe
import ProbeLimit

/-! An exclusion test for proposed families, including families with arbitrarily
large actuator supports. No numerical parameters are supplied by these proofs. -/
noncomputable section
open Breakdown Breakdown.Cert Breakdown.CertCell Breakdown.CellLayerSystem
open Breakdown.AdjointDefect
namespace IndependentAudit.Correction

/-- The two options use the plain Hardy estimate and the sharper angular one. -/
def transportBound (T : ℝ → Space → Space) (ρ : ℝ) : Prop :=
  RemainderBounded T ρ ∨ AzimuthalBounded T ρ

theorem dual_of_transport {T : ℝ → Space → Space} {ρ : ℝ} (h : transportBound T ρ) :
    0 ≤ ρ ∧ RemainderDualBound T ρ := by
  rcases h with hh|hh
  · exact ⟨hh.1,remainderPlainHolds_proof T ρ hh⟩
  · exact ⟨hh.1,remainderAzimuthalHolds_proof T ρ hh⟩

structure Probe (φ : ℝ → Space → Space) (b : ℝ) : Prop where
  test : IsSpaceTimeTestField φ
  smooth : ∃ C γ β A, IsAdjointField (periodize φ) C γ ∧ IsCurlPotential (periodize φ) A C β
  unit : periodLIntegral (fun s y => ‖periodize φ s y‖^2) ≤ 1
  nonneg : 0 ≤ b
  gradient : periodLIntegral (fun s y => matSq (fderiv ℝ (periodize φ s) y)) ≤ ENNReal.ofReal (b^2)

def viable (P : ℝ) (W : ℝ → Space → Space) : Prop :=
  ∀ φ b, Probe φ b → ∀ ρ, transportBound (adjointTransport P W (periodize φ)) ρ →
    |raw P W φ| ≤ (ρ+b)*0.016944 + 0.000077

theorem viable_point {k : ℕ} {d : ExtendedCertificateData k} (hd : IsExtendedCertificate d)
    (hw : d.weight = 39/50) (hs : d.sizeBound < 0.007482) (hu : d.supBound < 0.016943) :
    ∃ q ∈ d.params, viable (d.period q) (d.profile q) := by
  obtain ⟨q,hq,hq'⟩ := some_parameter hd hw hs hu
  refine ⟨q,hq,fun φ b hp ρ hr => ?_⟩
  obtain ⟨_,_,_,_,hz,ha⟩ := hp.smooth
  obtain ⟨hn,hdual⟩ := dual_of_transport hr
  exact hq' φ hp.test (unit_test hp.test hp.unit) _ (add_nonneg hn hp.nonneg)
    (probe_estimate (normalized hd).certificate hq hp.test hz ha hdual hp.nonneg hp.gradient)

variable {k : ℕ} {C : Type} {nE nM : ℕ} {D : CellLayerData k C nE nM}
    {X : Instance.InstanceData k C nE nM} {R : CellCalculus.CellCalculusEntry D}
    {T : TreeEntry D R} {Y : CellLayerEntries D R T} {N : CoerciveNumbers}
    {B : ReductionEntries k}

theorem viable_cell (h : CellSystemCondition D X R T Y N B) :
    ∃ q ∈ D.cert.params, viable (D.cert.period q) (D.cert.profile q) := by
  obtain ⟨_,hd⟩ := analytic_data h
  have hv := viable_point hd (exact_weight h) (size_limits h).2 (size_limits h).1
  exact hv

/-- Allow different witnesses on each parameter. A single failed member does
not exclude a parameterized family by this theorem. -/
theorem family_exclusion
    (bad : ∀ q ∈ D.cert.params, ∃ φ b ρ, Probe φ b ∧
      transportBound (adjointTransport (D.cert.period q) (D.cert.profile q) (periodize φ)) ρ ∧
      ρ+b ≤ 76 ∧ 1.29 ≤ |raw (D.cert.period q) (D.cert.profile q) φ|) :
    ¬ CellSystemCondition D X R T Y N B := by
  intro h
  obtain ⟨q,hq,hv⟩ := viable_cell h
  obtain ⟨φ,b,ρ,hp,hr,hk,hlo⟩ := bad q hq
  linarith only [hv φ b hp ρ hr,hk,hlo]

theorem angular_ceiling {P : ℝ} {W φ : ℝ → Space → Space} (h : viable P W)
    (hp : Probe φ 1) (hr : AzimuthalBounded (adjointTransport P W (periodize φ)) 2) :
    |raw P W φ| ≤ 0.050909 := by
  have hv := h φ 1 hp 2 (.inr hr)
  norm_num at hv ⊢
  exact hv

theorem force_needed (h : CellSystemCondition D X R T Y N B) {q : Fin k → ℝ}
    (hq : q ∈ D.cert.params) {φ : ℝ → Space → Space} {b : ℝ} (hp : Probe φ b)
    (hlo : 2.24 ≤ |raw (D.cert.period q) (D.cert.profile q) φ|) :
    2.23955108 < |response D.cert q φ| := by
  have hh := cell_response h hq hp.test (unit_test hp.test hp.unit)
  have ht := abs_sub (raw (D.cert.period q) (D.cert.profile q) φ + response D.cert q φ)
    (response D.cert q φ)
  rw [add_sub_cancel_right] at ht
  linarith only [ht,hlo,hh]

end IndependentAudit.Correction
namespace IndependentAudit
#print axioms Correction.dual_of_transport
#print axioms Correction.viable_point
#print axioms Correction.viable_cell
#print axioms Correction.family_exclusion
#print axioms Correction.angular_ceiling
#print axioms Correction.force_needed
end IndependentAudit
