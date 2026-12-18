import MovingPacket
import ShellTest

/-! Angular mixtures, with tests allowed to move with the candidate.
The certificate implication does not assume that sampled quadrature is exact. -/
noncomputable section
open Breakdown Breakdown.Cert Breakdown.AdjointDefect Breakdown.CertCell
open Breakdown.CellLayerSystem IndependentAudit.Correction
namespace IndependentAudit.Moving

structure Charge (z : Packet) (P : ℝ) (W : ℝ → Space → Space) (b ρ : ℝ) : Prop where
  unit : periodLIntegral (fun s y => ‖wave z s y‖^2) ≤ 1
  nonneg : 0 ≤ b
  gradient : periodLIntegral (fun s y => matSq (fderiv ℝ (wave z s) y)) ≤ ENNReal.ofReal (b^2)
  transport : transportBound (adjointTransport P W (wave z)) ρ

theorem test_limit {z : Packet} {P b ρ : ℝ} {W : ℝ → Space → Space}
    (h : viable P W) (c : Charge z P W b ρ) :
    |raw P W (lifted z)| ≤ (ρ+b)*0.016944 + 0.000077 := by
  obtain ⟨C,hζ,hA⟩ := regular z
  refine h (lifted z) b ⟨test z,⟨C,3,3,z.A,hζ,hA⟩,?_,c.nonneg,?_⟩ ρ ?_
  · rw [recover]
    exact c.unit
  · rw [recover]
    exact c.gradient
  · rw [recover]
    exact c.transport

/-- A quadratic form is stored by its diagonal and three symmetric entries. -/
structure Gram where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ

def score (M : Gram) (x y z : ℝ) : ℝ :=
  M.a*x^2 + M.b*y^2 + M.c*z^2 + 2*M.d*x*y + 2*M.e*x*z + 2*M.f*y*z

def dominates (M : Gram) (L : ℝ) : Prop :=
  L + |M.d| + |M.e| ≤ M.a ∧ L + |M.d| + |M.f| ≤ M.b ∧ L + |M.e| + |M.f| ≤ M.c

theorem cross (d x y : ℝ) : - |d| * (x^2+y^2) ≤ 2*d*x*y := by
  rcases le_total 0 d with h|h
  · rw [abs_of_nonneg h]
    nlinarith only [mul_nonneg h (sq_nonneg (x+y))]
  · rw [abs_of_nonpos h]
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (x-y))]

/-- This bound covers the entire unit sphere, including mixtures that were
never used in the numerical search. The entries must be enclosed first. -/
theorem sphere_floor {x y z L : ℝ} {M : Gram} (unit : x^2+y^2+z^2=1)
    (h : dominates M L) : L ≤ score M x y z := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  unfold score
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg x),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg y),mul_le_mul_of_nonneg_right h₃ (sq_nonneg z),
    cross M.d x y,cross M.e x z,cross M.f y z,congrArg (fun t => L*t) unit]

/-- Allow a one-sided discrepancy between a reduced computation and the
actual weak residual. The probe, model, budget and error can all depend on q. -/
def blocked (P : ℝ) (W : ℝ → Space → Space) : Prop :=
  ∃ (p : Packet) (x y z b ρ L ε : ℝ) (M : Gram),
    Charge p P W b ρ ∧ x^2+y^2+z^2=1 ∧ dominates M L ∧
    score M x y z ≤ raw P W (lifted p) + ε ∧ (ρ+b)*0.016944 + 0.000077 + ε < L

theorem cannot_select {P : ℝ} {W : ℝ → Space → Space} (h : blocked P W) : ¬viable P W := by
  obtain ⟨p,x,y,z,b,ρ,L,ε,M,c,hu,hd,he,hs⟩ := h
  intro hv
  linarith only [he,hs,sphere_floor hu hd,(le_abs_self _).trans (test_limit hv c)]

variable {k : ℕ} {C : Type} {nE nM : ℕ} {D : CellLayerData k C nE nM}
    {X : Instance.InstanceData k C nE nM} {R : CellCalculus.CellCalculusEntry D}
    {T : TreeEntry D R} {Y : CellLayerEntries D R T} {N : CoerciveNumbers}
    {B : ReductionEntries k}

theorem joint_exclusion
    (h : ∀ q ∈ D.cert.params, blocked (D.cert.period q) (D.cert.profile q)) :
    ¬ CellSystemCondition D X R T Y N B := by
  intro hc
  obtain ⟨q,hq,hv⟩ := viable_cell hc
  exact cannot_select (h q hq) hv

theorem robust_floor {P x y z b ρ : ℝ} {p : Packet} {M : Gram} {W : ℝ → Space → Space}
    (hc : Charge p P W b ρ) (hu : x^2+y^2+z^2=1) (hd : dominates M 0.5)
    (he : score M x y z ≤ raw P W (lifted p) + 0.05) (ht : ρ+b ≤ 25) :
    ¬ viable P W := by
  exact cannot_select ⟨p,x,y,z,b,ρ,0.5,0.05,M,hc,hu,hd,he,by linarith only [ht]⟩

end IndependentAudit.Moving
namespace IndependentAudit
#print axioms Moving.test_limit
#print axioms Moving.cross
#print axioms Moving.sphere_floor
#print axioms Moving.cannot_select
#print axioms Moving.joint_exclusion
#print axioms Moving.robust_floor
end IndependentAudit
