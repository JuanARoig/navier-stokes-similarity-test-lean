import ProbeRegular
import CellTest

/-! Apply the analytic bound to the explicit degree-19 test.
No quadrature results are axiomatized. -/
noncomputable section
open Breakdown Breakdown.Cert Breakdown.CertCell Breakdown.CellLayerSystem
open Breakdown.AdjointDefect IndependentAudit.Correction
namespace IndependentAudit.ProbeField

def normalizedShell : Prop :=
  periodLIntegral (fun s y => ‖wave19 s y‖^2) ≤ 1 ∧
  periodLIntegral (fun s y => matSq (fderiv ℝ (wave19 s) y)) ≤ 1

theorem shell_probe (hn : normalizedShell) : Probe probe 1 := by
  obtain ⟨C,hζ,hA⟩ := periodic_regular
  refine ⟨test_field,⟨C,3,3,potential,hζ,hA⟩,?_,zero_le_one,?_⟩
  · rw [periodization]
    exact hn.1
  · rw [periodization,one_pow,ENNReal.ofReal_one]
    exact hn.2

theorem shell_ceiling {P : ℝ} {W : ℝ → Space → Space} (hv : viable P W)
    (hn : normalizedShell) (hr : RemainderBounded (adjointTransport P W wave19) 75) :
    |raw P W probe| ≤ 1.287821 := by
  have hh := hv probe 1 (shell_probe hn) 75 (.inl (by rw [periodization]; exact hr))
  norm_num at hh ⊢
  exact hh

variable {k : ℕ} {C : Type} {nE nM : ℕ} {D : CellLayerData k C nE nM}
    {X : Instance.InstanceData k C nE nM} {R : CellCalculus.CellCalculusEntry D}
    {T : TreeEntry D R} {Y : CellLayerEntries D R T} {N : CoerciveNumbers}
    {B : ReductionEntries k}

theorem shell_exclusion (hn : normalizedShell)
    (hr : ∀ q ∈ D.cert.params,
      RemainderBounded (adjointTransport (D.cert.period q) (D.cert.profile q) wave19) 75)
    (hl : ∀ q ∈ D.cert.params, 1.29 ≤ |raw (D.cert.period q) (D.cert.profile q) probe|) :
    ¬ CellSystemCondition D X R T Y N B := by
  intro h
  obtain ⟨q,hq,hv⟩ := viable_cell h
  linarith only [shell_ceiling hv hn (hr q hq),hl q hq]

end IndependentAudit.ProbeField
namespace IndependentAudit
#print axioms ProbeField.shell_probe
#print axioms ProbeField.shell_ceiling
#print axioms ProbeField.shell_exclusion
end IndependentAudit
