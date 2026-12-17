import Mathlib

/-! Cyclic frequency selection for the degree-19 trial.
A complex coefficient can only contribute to a rotational average
if the phase factors cancel. The same test applies to the time circle. -/
noncomputable section
open scoped BigOperators
namespace IndependentAudit.Tail.Mode

/-- Orthogonality of the 19 samples when two columns transform by
different characters of the cyclic rotation. -/
theorem rotation_cancel {u v : ℂ} (hu : u^19 = 1) (hv : v^19 = 1)
    (hd : u ≠ v) (c : ℂ) :
    ∑ j ∈ Finset.range 19, (u/v)^j*c = 0 := by
  have hn : v ≠ 0 := by
    intro h
    simp [h] at hv
  have h : u/v ≠ 1 := fun he => hd ((div_eq_one_iff_eq hn).mp he)
  rw [← Finset.sum_mul,geom_sum_eq h,div_pow,hu,hv]
  simp

theorem product_selection {u v w : ℂ} (hu : u^19 = 1) (hv : v^19 = 1)
    (hw : w^19 = 1) (hm : u*v ≠ w) (c : ℂ) :
    ∑ j ∈ Finset.range 19, (u*v/w)^j*c = 0 :=
  rotation_cancel (by rw [mul_pow,hu,hv,one_mul]) hw hm c

/-- The target (19,1) in the two Fourier indices requires the signed
frequency differences to equal 19 and 1 for a conjugated interaction. -/
theorem pair_phase (m n p q : ℤ) (φ t : ℝ) :
    Complex.exp (Complex.I*((m:ℂ)*φ+(n:ℂ)*t)) *
      Complex.exp (-Complex.I*((p:ℂ)*φ+(q:ℂ)*t)) *
      Complex.exp (-Complex.I*(19*φ+(t:ℂ))) =
    Complex.exp (Complex.I*((((m-p-19:ℤ):ℂ))*φ+(((n-q-1:ℤ):ℂ))*t)) := by
  rw [← Complex.exp_add,← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem residue_separation {m : ℤ} (h : m % 19 ≠ 0) :
    m % 19 ≠ (-m) % 19 ∧ m % 19 ≠ (2*m) % 19 ∧
    m % 19 ≠ (-2*m) % 19 ∧ (2*m) % 19 ≠ 0 ∧ (2*m) % 19 ≠ (-2*m) % 19 := by
  omega

/-- Sector moments of a real field represented by a complex column.
Averaging the unsquared product gives the invariant part. -/
theorem pair_sector_split (u v : ℂ) :
    u.re*v.re = (star u*v).re/2 + (u*v).re/2 := by
  simp [Complex.mul_re]
  ring

theorem real_part_square (z : ℂ) :
    z.re^2 = Complex.normSq z/2 + (z*z).re/2 := by
  rw [Complex.normSq_apply,Complex.mul_re]
  ring

/-- Even powers only, for a baseline F, a first variation J and two
pieces of the homogeneous quadratic response (invariant S and double H). -/
theorem sector_energy (F S : ℝ) (J H : ℂ) (t : ℝ) (w : ℕ → ℂ)
    (hw : ∀ j ∈ Finset.range 19, Complex.normSq (w j) = 1)
    (h₁ : ∑ j ∈ Finset.range 19, w j = 0)
    (h₂ : ∑ j ∈ Finset.range 19, (w j)^2 = 0)
    (h₃ : ∑ j ∈ Finset.range 19, (w j)^3 = 0)
    (h₄ : ∑ j ∈ Finset.range 19, (w j)^4 = 0) :
    (∑ j ∈ Finset.range 19,
      (F + t*(w j*J).re + t^2*(S+((w j)^2*H).re))^2)/19 =
      F^2+t^2*(Complex.normSq J/2+2*F*S)+t^4*(S^2+Complex.normSq H/2) := by
  let A := F+t^2*S
  let B : ℂ := (2*A*t:ℝ)*J+(t^3:ℝ)*(star J*H)
  let C : ℂ := (2*A*t^2:ℝ)*H+(t^2/2:ℝ)*(J*J)
  let D : ℂ := (t^3:ℝ)*(J*H)
  let E : ℂ := (t^4/2:ℝ)*(H*H)
  let K := A^2+t^2*Complex.normSq J/2+t^4*Complex.normSq H/2
  have point (j : ℕ) (hj : j ∈ Finset.range 19) :
      (F + t*(w j*J).re + t^2*(S+((w j)^2*H).re))^2 =
      K + (w j*B).re + ((w j)^2*C).re + ((w j)^3*D).re + ((w j)^4*E).re := by
    have h := hw j hj
    rw [Complex.normSq_apply] at h
    unfold K B C D E A
    simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.normSq_apply,Complex.star_def,
      Complex.conj_re,Complex.conj_im,show (w j)^4 = ((w j)^2)*((w j)^2) by ring,
      show (w j)^3 = ((w j)^2)*w j by ring,pow_two]
    linear_combination (t^2*(J.re^2+J.im^2)/2 +
      t^3*((w j).re*(J.re*H.re+J.im*H.im)-(w j).im*(J.re*H.im-J.im*H.re))+
      t^4*(H.re^2+H.im^2)/2*((w j).re^2+(w j).im^2+1))*h
  rw [Finset.sum_congr rfl point]
  simp only [Finset.sum_add_distrib,← Complex.re_sum,← Finset.sum_mul,h₁,h₂,h₃,h₄]
  simp [K,A]
  ring

end IndependentAudit.Tail.Mode
