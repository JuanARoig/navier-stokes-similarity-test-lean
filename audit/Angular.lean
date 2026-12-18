import TailField

/-! A real, nonzero tangential solid vector harmonic of order 19.
For w = x + i y it is (z Im(w^18), z Re(w^18), -Im(w^19)).
The Cartesian formulas avoid division at the axis. -/
noncomputable section
open Breakdown IndependentAudit.Plane
open scoped ContDiff
namespace IndependentAudit.Tail.Mode

def w : Space →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj 0) +
  Complex.I • (Complex.ofRealCLM.comp (EuclideanSpace.proj 1))

def z : Space →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj 2)

def L : ℂ →L[ℝ] Space :=
  Complex.imCLM.smulRight (unitVector 0) + Complex.reCLM.smulRight (unitVector 1)
def V : ℂ →L[ℝ] Space := Complex.imCLM.smulRight (-unitVector 2)

def poly (n m : ℕ) (a b : ℂ) (x : Space) :=
  L (a * z x * w x ^ n) + V (b * w x ^ m)

def A := poly 18 19 1 1

theorem smooth_poly (n m : ℕ) (a b : ℂ) : Smooth (poly n m a b) := by
  unfold Smooth poly
  fun_prop

theorem poly_dir (n m : ℕ) (a b : ℂ) (x v : Space) :
    dir v (poly n m a b) x =
    L (a*z v*w x^n + a*z x*n*w x^(n-1)*w v) +
    V (b*m*w x^(m-1)*w v) := by
  have hw := w.hasFDerivAt (x := x)
  have hz := z.hasFDerivAt (x := x)
  have hu := L.hasFDerivAt.comp x ((hz.const_mul a).mul (hw.pow n))
  have ht := V.hasFDerivAt.comp x ((hw.pow m).const_mul b)
  apply (DFunLike.congr_fun (hu.add ht).fderiv v).trans
  simp [nsmul_eq_mul]
  rw [← map_add L,← map_add L]
  congr 2 <;> ring

theorem planar_dir (n m : ℕ) (a b : ℂ) (v : Space) (hv : z v = 0) :
    dir v (poly n m a b) = poly (n-1) (m-1) (a*n*w v) (b*m*w v) := by
  funext x
  rw [poly_dir,hv]
  unfold poly
  congr 2 <;> ring

theorem vertical_dir (n m : ℕ) (a b : ℂ) (x : Space) :
    dir (unitVector 2) (dir (unitVector 2) (poly n m a b)) x = 0 := by
  have h : w (unitVector 2) = 0 := by
    simp [w, unitVector, show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 2 by decide]
  have h₁ : dir (unitVector 2) (poly n m a b) =
      fun y => L (a*z (unitVector 2)*w y^n) := by
    funext y
    rw [poly_dir,h]
    simp
  rw [h₁]
  have hd := L.hasFDerivAt.comp x (((w.hasFDerivAt (x := x)).pow n).const_mul (a*z (unitVector 2)))
  apply (DFunLike.congr_fun hd.fderiv (unitVector 2)).trans
  simp [h]

theorem harmonic (x : Space) : sumSecondPartialsAt A x = 0 := by
  have h₀ : z (unitVector 0) = 0 := by simp [z,unitVector, show (2:Fin 3) ≠ 0 by decide]
  have h₁ : z (unitVector 1) = 0 := by simp [z,unitVector, show (2:Fin 3) ≠ 1 by decide]
  have hw : w (unitVector 0) = 1 := by simp [w,unitVector, show (1:Fin 3) ≠ 0 by decide]
  have hi : w (unitVector 1) = Complex.I := by simp [w,unitVector, show (0:Fin 3) ≠ 1 by decide]
  unfold sumSecondPartialsAt A
  simp only [Fin.sum_univ_three, second_dir (smooth_poly _ _ _ _), vertical_dir,
    planar_dir _ _ _ _ _ h₀, planar_dir _ _ _ _ _ h₁, hw, hi]
  have he (a : ℂ) : a*Complex.I*Complex.I = -a := by rw [mul_assoc, Complex.I_mul_I]; ring
  have hc (a b : ℂ) : a*Complex.I*b*Complex.I = -(a*b) := by
    rw [← he (a*b)]
    ring
  simp [hc, poly]
  abel

theorem components (p q : ℂ) :
    (L p + V q) 0 = p.im ∧ (L p + V q) 1 = p.re ∧ (L p + V q) 2 = -q.im := by
  simp [L,V,unitVector]

theorem w_formula (x : Space) : w x = x 0 + Complex.I * x 1 := rfl
theorem z_formula (x : Space) : z x = x 2 := rfl

theorem tangent (x : Space) : inner ℝ x (A x) = 0 := by
  have h : A x = L (z x*w x^18) + V (w x^18*w x) := by
    simp [A,poly,pow_succ (w x) 18]
  rw [h]
  have hc := components (z x*w x^18) (w x^18*w x)
  simp only [PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_three,hc.1,hc.2.1,hc.2.2]
  have hr : (w x).re = x 0 := by simp [w_formula]
  have hi : (w x).im = x 1 := by simp [w_formula]
  simp [z_formula,Complex.mul_im,Complex.mul_re,hr,hi]
  ring

theorem homogeneous (x : Space) : dir x A x = (19 : ℝ) • A x := by
  unfold A
  rw [poly_dir]
  unfold poly
  rw [smul_add,← map_smul,← map_smul]
  simp only [Complex.real_smul]
  push_cast
  congr 2 <;> ring

theorem solenoidal (x : Space) : divergenceAt A x = 0 := by
  have hw : w (unitVector 0) = 1 := by simp [w,unitVector, show (1:Fin 3) ≠ 0 by decide]
  have hi : w (unitVector 1) = Complex.I := by simp [w,unitVector, show (0:Fin 3) ≠ 1 by decide]
  have hz : w (unitVector 2) = 0 := by
    simp [w,unitVector,show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 2 by decide]
  have h₀ : z (unitVector 0) = 0 := by simp [z,unitVector, show (2:Fin 3) ≠ 0 by decide]
  have h₁ : z (unitVector 1) = 0 := by simp [z,unitVector, show (2:Fin 3) ≠ 1 by decide]
  change ∑ i : Fin 3, dir (unitVector i) (poly 18 19 1 1) x i = 0
  simp only [Fin.sum_univ_three,poly_dir, (components _ _).1, (components _ _).2.1,
    (components _ _).2.2, hw, hi, hz, h₀, h₁]
  simp

theorem explicit_angular : Angular A :=
  ⟨smooth_poly _ _ _ _, tangent, solenoidal, homogeneous, harmonic⟩

theorem nontrivial : A (unitVector 1) 2 = 1 := by
  have h : w (unitVector 1) = Complex.I := by simp [w,unitVector,show (0:Fin 3) ≠ 1 by decide]
  unfold A poly
  rw [(components _ _).2.2, h, show (19 : ℕ) = 2*9+1 by decide,
    pow_succ, pow_mul, Complex.I_sq]
  norm_num

theorem split_sq (x : Space) : ‖w x‖^2 + ‖z x‖^2 = ‖x‖^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_three,w_formula,z_formula,pow_two]

theorem w_bound (x : Space) : ‖w x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),← split_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem z_bound (x : Space) : ‖z x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),← split_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem combined_sq (p q : ℂ) : ‖L p + V q‖^2 = ‖p‖^2 + q.im^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,
    (components p q).1, (components p q).2.1, (components p q).2.2,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

theorem combined_le (p q : ℂ) : ‖L p + V q‖ ≤ ‖p‖ + ‖q‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),combined_sq]
  have h := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm q) 2
  rw [sq_abs] at h
  nlinarith only [h,mul_nonneg (norm_nonneg p) (norm_nonneg q)]

theorem angular_size (x : Space) : ‖A x‖ ≤ ‖x‖^19 := by
  have h : A x = L (z x*w x^18) + V (w x^19) := by simp [A,poly]
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),h,combined_sq]
  have hi := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm (w x^19)) 2
  rw [sq_abs] at hi
  apply le_trans (add_le_add (le_refl _) hi)
  rw [norm_mul, norm_pow, norm_pow]
  calc
    _ = ‖w x‖^36 * (‖w x‖^2+‖z x‖^2) := by ring
    _ ≤ ‖x‖^36 * ‖x‖^2 := by
      rw [split_sq]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (w_bound x) 36)
        (sq_nonneg _)
    _ = _ := by ring

theorem directional_size (x v : Space) : ‖dir v A x‖ ≤ 38 * ‖x‖^18 * ‖v‖ := by
  unfold A
  rw [poly_dir]
  apply le_trans (combined_le _ _)
  apply le_trans (add_le_add (norm_add_le _ _) (le_refl _))
  simp only [one_mul,norm_mul,norm_pow, Nat.reduceSub, Complex.norm_natCast]
  push_cast
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (w_bound x) 18
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (w_bound x) 17
  calc
    _ ≤ ‖v‖*‖x‖^18 + ‖x‖*18*‖x‖^17*‖v‖ + 19*‖x‖^18*‖v‖ := by
      gcongr <;> first | apply w_bound | apply z_bound
    _ = _ := by ring

theorem nonlinear_size (x : Space) : ‖advectionAt A x‖ ≤ 38 * ‖x‖^37 := by
  apply le_trans (directional_size x (A x))
  apply le_trans (mul_le_mul_of_nonneg_left (angular_size x) (by positivity))
  apply le_of_eq
  ring

theorem trial_residual {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {B M N : ℝ} (hb : ∀ t, |f t| ≤ B)
    (hM : ∀ t, |H f t| ≤ M) (hN : ∀ t, |deriv (H f) t| ≤ N)
    (s : ℝ) (x : Space) (hx : 0 < ‖x‖) :
    ‖SimilarityResidual (trial f A) (fun _ _ => 0) s x‖ ≤
      (83*M+4*N+B^2*38)/‖x‖^3 :=
  actual_bound hf explicit_angular (by norm_num) hb hM hN s x hx (angular_size x) (nonlinear_size x)

end IndependentAudit.Tail.Mode

namespace IndependentAudit
#print axioms Tail.Mode.smooth_poly
#print axioms Tail.Mode.poly_dir
#print axioms Tail.Mode.planar_dir
#print axioms Tail.Mode.vertical_dir
#print axioms Tail.Mode.harmonic
#print axioms Tail.Mode.components
#print axioms Tail.Mode.w_formula
#print axioms Tail.Mode.z_formula
#print axioms Tail.Mode.tangent
#print axioms Tail.Mode.homogeneous
#print axioms Tail.Mode.solenoidal
#print axioms Tail.Mode.explicit_angular
#print axioms Tail.Mode.nontrivial
#print axioms Tail.Mode.split_sq
#print axioms Tail.Mode.w_bound
#print axioms Tail.Mode.z_bound
#print axioms Tail.Mode.combined_sq
#print axioms Tail.Mode.combined_le
#print axioms Tail.Mode.angular_size
#print axioms Tail.Mode.directional_size
#print axioms Tail.Mode.nonlinear_size
#print axioms Tail.Mode.trial_residual
end IndependentAudit
