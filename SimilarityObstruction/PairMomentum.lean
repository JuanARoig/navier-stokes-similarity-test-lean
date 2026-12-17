import SimilarityObstruction.PairOrbit
import SimilarityObstruction.MomentumUpdate

/-! An exact reduction for the Cartesian momentum operator at samples
in a rotating frame. The character of each input is a hypothesis. -/
noncomputable section
open Breakdown IndependentAudit.Plane
namespace IndependentAudit.Tail.Mode

def invariantTerm (v g : Fin 3 → ℂ) : ℝ :=
  ∑ i, (star (v i)*g i).re/2

def doubleTerm (v g : Fin 3 → ℂ) : ℂ :=
  ∑ i, v i*g i/2

theorem advection_sectors {w : ℂ} (hw : Complex.normSq w = 1) (t : ℝ)
    (V : Space → Space) (x : Space) (e : Space →ₗ[ℝ] ℝ) (b : Fin 3 → Space)
    (v g : Fin 3 → ℂ)
    (hv : V x = ∑ i, (t*(w*v i).re) • b i)
    (hg : ∀ i, e (fderiv ℝ V x (b i)) = t*(w*g i).re) :
    e (advectionAt V x) = t^2*(invariantTerm v g+(w^2*doubleTerm v g).re) := by
  unfold advectionAt invariantTerm doubleTerm
  rw [hv]
  simp only [map_sum,map_smul,smul_eq_mul,hg,Finset.mul_sum,Complex.re_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [show t*(w*v i).re*(t*(w*g i).re) = t^2*((w*v i).re*(w*g i).re) by ring,
    rotated_product hw]

/-- Each component of the true residual on one orbit, with velocity and
pressure perturbations already scaled by t. No assumption on their size. -/
theorem orbit_momentum {W V : ℝ → Space → Space} {p q : ℝ → Space → ℝ}
    (hw : Joint W) (hv : Joint V) (hp : Joint p) (hq : Joint q)
    {u : ℂ} (hu : u^19 = 1) (hn : u ≠ 1)
    (s t F : ℝ) (J : ℂ) (v g : Fin 3 → ℂ) (x : ℕ → Space)
    (e : ℕ → Space →ₗ[ℝ] ℝ) (b : ℕ → Fin 3 → Space)
    (h₀ : ∀ j ∈ Finset.range 19, e j (SimilarityResidual W p s (x j)) = F)
    (h₁ : ∀ j ∈ Finset.range 19, e j (updateLinear W V q s (x j)) = t*(u^j*J).re)
    (h₂ : ∀ j ∈ Finset.range 19, V s (x j) = ∑ i, (t*(u^j*v i).re) • b j i)
    (h₃ : ∀ j ∈ Finset.range 19, ∀ i,
      e j (fderiv ℝ (V s) (x j) (b j i)) = t*(u^j*g i).re) :
    (∑ j ∈ Finset.range 19, (e j (SimilarityResidual (W+V) (p+q) s (x j)))^2)/19 =
      F^2+t^2*(Complex.normSq J/2+2*F*invariantTerm v g)+
      t^4*((invariantTerm v g)^2+Complex.normSq (doubleTerm v g)/2) := by
  rw [← orbit_square hu hn]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [update_exact hw hv hp hq,map_add,map_add,h₀ j hj,h₁ j hj,
    advection_sectors (rotation_norm hu j) t (V s) (x j) (e j) (b j) v g (h₂ j hj) (h₃ j hj)]

/-- The transfer measured by an invariant linear test is quadratic.
In particular the harmonic at twice the character does not enter it. -/
theorem invariant_transport {u : ℂ} (hu : u^19 = 1) (hn : u ≠ 1)
    (t F : ℝ) (J : ℂ) (v g : Fin 3 → ℂ) :
    (∑ j ∈ Finset.range 19,
      (F+t*(u^j*J).re+t^2*(invariantTerm v g+((u^j)^2*doubleTerm v g).re)))/19 =
      F+t^2*invariantTerm v g := by
  have h₁ : ∑ j ∈ Finset.range 19, u^j = 0 := by
    simpa using rotation_moments hu hn 1 le_rfl (by decide)
  have h₂ := rotation_moments hu hn 2 (by decide) (by decide)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Complex.re_sum,
    ← Finset.sum_mul,h₁,h₂]
  simp
  ring

end IndependentAudit.Tail.Mode
