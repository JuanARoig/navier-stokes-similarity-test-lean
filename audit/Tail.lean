import Breakdown.Defs

/-!
Scalar radial calculation for the linear similarity operator on a
homogeneous harmonic of degree 19. Here ρ denotes squared spatial radius.
No claim is made about the nonlinear terms or the transition region.
-/
noncomputable section
open MeasureTheory Set
namespace IndependentAudit.Tail

def phase (s ρ : ℝ) := s - Real.log (1+ρ)
def radial (f : ℝ → ℝ) (s ρ : ℝ) := f (phase s ρ) / (1+ρ)^10
def H (f : ℝ → ℝ) (t : ℝ) := 10*f t + deriv f t

/-- The radial operator on a degree-19 homogeneous harmonic in dimension
three. Terms of the Laplacian carry 4ρ and 4·19+6 = 82. -/
def linear (f : ℝ → ℝ) (s ρ : ℝ) :=
  deriv (fun t => radial f t ρ) s + 10*radial f s ρ + ρ*deriv (radial f s) ρ -
    (4*ρ*deriv (deriv (radial f s)) ρ + 82*deriv (radial f s) ρ)

variable {f : ℝ → ℝ} {ρ : ℝ}

theorem phase_deriv (s : ℝ) (hr : -1 < ρ) :
    HasDerivAt (phase s) (-(1/(1+ρ))) ρ := by
  have h := (((hasDerivAt_id' ρ).const_add 1).log (by linarith : 1+ρ ≠ 0)).const_sub s
  exact h

theorem radial_time (hf : Differentiable ℝ f) (s ρ : ℝ) :
    deriv (fun t => radial f t ρ) s = deriv f (phase s ρ) / (1+ρ)^10 := by
  have h := ((hf (phase s ρ)).hasDerivAt.comp s
    ((hasDerivAt_id' s).sub_const (Real.log (1+ρ)))).div_const ((1+ρ)^10)
  simpa only [mul_one,radial,phase,Function.comp_apply] using h.deriv

theorem radial_space (hf : Differentiable ℝ f) (s : ℝ) (hr : -1 < ρ) :
    deriv (radial f s) ρ = -H f (phase s ρ) / (1+ρ)^11 := by
  have hp : 0 < 1+ρ := by linarith
  have h := ((hf (phase s ρ)).hasDerivAt.comp ρ (phase_deriv s hr)).div
    (((hasDerivAt_id' ρ).const_add 1).pow 10) (show (1+ρ)^10 ≠ 0 from pow_ne_zero _ hp.ne')
  refine h.deriv.trans ?_
  unfold H
  norm_num [Function.comp_apply]
  field_simp
  ring

theorem radial_second (hf : Differentiable ℝ f) (hh : Differentiable ℝ (H f))
    (s : ℝ) (hr : -1 < ρ) :
    deriv (deriv (radial f s)) ρ =
      (11*H f (phase s ρ) + deriv (H f) (phase s ρ)) / (1+ρ)^12 := by
  have hp : 0 < 1+ρ := by linarith
  have he : deriv (radial f s) =ᶠ[nhds ρ] fun r => -H f (phase s r) / (1+r)^11 :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hr) (fun _ hy => radial_space hf s hy)
  have h := ((hh (phase s ρ)).hasDerivAt.comp ρ (phase_deriv s hr)).neg.div
    (((hasDerivAt_id' ρ).const_add 1).pow 11) (show (1+ρ)^11 ≠ 0 from pow_ne_zero _ hp.ne')
  rw [he.deriv_eq]
  refine h.deriv.trans ?_
  norm_num [Function.comp_apply]
  field_simp
  ring

theorem drift_cancel (hf : Differentiable ℝ f) (s : ℝ) (hr : 0 ≤ ρ) :
    deriv (fun t => radial f t ρ) s + 10*radial f s ρ + ρ*deriv (radial f s) ρ =
      H f (phase s ρ) / (1+ρ)^11 := by
  rw [radial_time hf, radial_space hf s (by linarith)]
  unfold radial H
  field_simp
  ring

theorem linear_formula (hf : Differentiable ℝ f) (hh : Differentiable ℝ (H f))
    (s : ℝ) (hr : 0 ≤ ρ) :
    linear f s ρ =
    ((83+39*ρ)*H f (phase s ρ) - 4*ρ*deriv (H f) (phase s ρ)) / (1+ρ)^12 := by
  unfold linear
  rw [drift_cancel hf s hr, radial_second hf hh s (by linarith), radial_space hf s (by linarith)]
  field_simp
  ring

theorem linear_bound (hf : Differentiable ℝ f) (hh : Differentiable ℝ (H f))
    {M N : ℝ} (hM : ∀ t, |H f t| ≤ M) (hN : ∀ t, |deriv (H f) t| ≤ N)
    (s : ℝ) (hr : 0 ≤ ρ) :
    |linear f s ρ| ≤ (83*M+4*N)/(1+ρ)^11 := by
  have h₀ := (abs_nonneg _).trans (hM (phase s ρ))
  have h₁ := (abs_nonneg _).trans (hN (phase s ρ))
  rw [linear_formula hf hh s hr, abs_div, abs_of_pos (by positivity : 0 < (1+ρ)^12)]
  rw [show (1+ρ)^12 = (1+ρ) * (1+ρ)^11 by ring, ← div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity : 0 < 1+ρ)]
  apply le_trans (abs_sub _ _)
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 83+39*ρ),
      abs_of_nonneg (by positivity : 0 ≤ 4*ρ)]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (hM _) (by positivity))
    (mul_le_mul_of_nonneg_left (hN _) (by positivity)))
  nlinarith only [h₁,mul_nonneg h₀ hr]


theorem far_linear (hf : Differentiable ℝ f) (hh : Differentiable ℝ (H f))
    {M N : ℝ} (hM : ∀ t, |H f t| ≤ M) (hN : ∀ t, |deriv (H f) t| ≤ N)
    (s : ℝ) {r : ℝ} (hr : 0 < r) :
    r^19 * |linear f s (r^2)| ≤ (83*M+4*N)/r^3 := by
  have hm := (abs_nonneg _).trans (hM 0)
  have hn := (abs_nonneg _).trans (hN 0)
  apply le_trans (mul_le_mul_of_nonneg_left (linear_bound hf hh hM hN s (sq_nonneg r))
    (by positivity : 0 ≤ r^19))
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  rw [show r^19*(83*M+4*N)*r^3 = (83*M+4*N)*(r^2)^11 by ring]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sq_nonneg r) (by linarith) 11) (by positivity)

theorem radial_majorant_integral (C : ℝ) {R : ℝ} (hr : 0 < R) :
    (∫ r : ℝ in Ioi R, (C / r^3)^2*r^2) = C^2/(3*R^3) := by
  have he (r : ℝ) (h : r ∈ Ioi R) : (C/r^3)^2*r^2 = C^2 * r^(-4 : ℝ) := by
    have hpos : 0 < r := hr.trans h
    rw [Real.rpow_neg hpos.le]
    norm_num
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) hr]
  norm_num [Real.rpow_neg hr.le]
  field_simp


theorem tail_integral (hf : Differentiable ℝ f) (hh : Differentiable ℝ (H f))
    {M N : ℝ} (hM : ∀ t, |H f t| ≤ M) (hN : ∀ t, |deriv (H f) t| ≤ N)
    (s : ℝ) {R : ℝ} (hr : 0 < R)
    (ha : AEStronglyMeasurable (fun r : ℝ => (r^19 * |linear f s (r^2)|)^2*r^2)
      (volume.restrict (Ioi R))) :
    IntegrableOn (fun r : ℝ => (r^19 * |linear f s (r^2)|)^2*r^2) (Ioi R) ∧
    (∫ r : ℝ in Ioi R, (r^19 * |linear f s (r^2)|)^2*r^2) ≤
      (83*M+4*N)^2/(3*R^3) := by
  let C := 83*M+4*N
  let G := fun r : ℝ => (C/r^3)^2*r^2
  have hi : IntegrableOn G (Ioi R) := by
    have h := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) hr).const_mul (C^2)
    refine Integrable.congr h ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hmem
    have hpos : 0 < r := hr.trans hmem
    change C^2 * r^(-4 : ℝ) = (C/r^3)^2*r^2
    rw [Real.rpow_neg hpos.le]
    norm_num
    field_simp
  have hle (r : ℝ) (h : r ∈ Ioi R) : (r^19 * |linear f s (r^2)|)^2*r^2 ≤ G r := by
    have hpos : 0 < r := hr.trans h
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (far_linear hf hh hM hN s hpos) 2) (sq_nonneg _)
  have hfi : IntegrableOn (fun r : ℝ => (r^19 * |linear f s (r^2)|)^2*r^2) (Ioi R) := by
    refine Integrable.mono' hi ha ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r h
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact hle r h
  exact ⟨hfi, (setIntegral_mono_on hfi hi measurableSet_Ioi hle).trans_eq
    (radial_majorant_integral C hr)⟩

end IndependentAudit.Tail

namespace IndependentAudit
#print axioms Tail.phase_deriv
#print axioms Tail.radial_time
#print axioms Tail.radial_space
#print axioms Tail.radial_second
#print axioms Tail.drift_cancel
#print axioms Tail.linear_formula
#print axioms Tail.linear_bound
#print axioms Tail.far_linear
#print axioms Tail.radial_majorant_integral
#print axioms Tail.tail_integral
end IndependentAudit
