import Mathlib

/-! Exact latitude integrals of the two zonal interactions with the
degree 19 toroidal velocity. The angular contraction is stated explicitly. -/
noncomputable section
namespace IndependentAudit.Tail.Mode

def polarWeight (x : ℝ) := (1-x^2)^18
def polarNorm := ∫ x in (-1:ℝ)..1, polarWeight x*(1+x^2)

def polarKernel (P D E : ℝ → ℝ) (a b x : ℝ) :=
  polarWeight x * (a*(1+x^2)*P x+b*((1-x^2)*E x-(18*x+20*x^3)*D x))

/-- A weighted primitive, vanishing at both poles, evaluates the integral
without numerical quadrature. -/
theorem polar_primitive {f Q R : ℝ → ℝ} (c : ℝ) (hf : Continuous f)
    (hq : ∀ x, HasDerivAt Q (R x) x)
    (he : ∀ x, f x-c*polarWeight x*(1+x^2) =
      polarWeight x*((1-x^2)*R x-38*x*Q x)) :
    (∫ x in (-1:ℝ)..1, f x) = c*polarNorm := by
  have hd (x : ℝ) : HasDerivAt (fun y => (1-y^2)^19*Q y)
      (f x-c*(polarWeight x*(1+x^2))) x := by
    rw [← mul_assoc,he]
    convert! ((((hasDerivAt_id' x).pow 2).const_sub 1).pow 19).mul (hq x) using 1
    unfold polarWeight
    simp only [Pi.pow_apply]
    ring
  have hg : Continuous (fun x => c*(polarWeight x*(1+x^2))) := by
    unfold polarWeight
    fun_prop
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (-1:ℝ)) (b := 1) (f := fun y => (1-y^2)^19*Q y)
    (f' := fun x => f x-c*(polarWeight x*(1+x^2))) (fun x _ => hd x)
    ((hf.sub hg).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at ht
  unfold polarNorm
  apply sub_eq_zero.mp
  exact ht.trans (by norm_num)

def zonal6 (x : ℝ) := ((-5/16)) + ((105/16))*x^2 + ((-315/16))*x^4 + ((231/16))*x^6
def zonal6' (x : ℝ) := ((105/8))*x^1 + ((-315/4))*x^3 + ((693/8))*x^5

theorem zonal6_d1 (x : ℝ) : HasDerivAt zonal6 (zonal6' x) x := by
  unfold zonal6 zonal6'
  convert! ((((hasDerivAt_const x ((-5/16):ℝ)).add
      (((hasDerivAt_id' x).pow 2).const_mul ((105/16):ℝ))).add
      (((hasDerivAt_id' x).pow 4).const_mul ((-315/16):ℝ))).add
      (((hasDerivAt_id' x).pow 6).const_mul ((231/16):ℝ))) using 1
  ring

def zonal6'' (x : ℝ) := ((105/8)) + ((-945/4))*x^2 + ((3465/8))*x^4

theorem zonal6_d2 (x : ℝ) : HasDerivAt zonal6' (zonal6'' x) x := by
  unfold zonal6' zonal6''
  convert! (((((hasDerivAt_id' x).pow 1).const_mul ((105/8):ℝ)).add
      (((hasDerivAt_id' x).pow 3).const_mul ((-315/4):ℝ))).add
      (((hasDerivAt_id' x).pow 5).const_mul ((693/8):ℝ))) using 1
  ring

def polarA6 (x : ℝ) := ((-19663/141040))*x^1 + ((27811/84624))*x^3 + ((721/10320))*x^5 + ((-77/240))*x^7
def polarA6' (x : ℝ) := ((-19663/141040)) + ((27811/28208))*x^2 + ((721/2064))*x^4 + ((-539/240))*x^6

theorem polarA6_d1 (x : ℝ) : HasDerivAt polarA6 (polarA6' x) x := by
  unfold polarA6 polarA6'
  convert! ((((((hasDerivAt_id' x).pow 1).const_mul ((-19663/141040):ℝ)).add
      (((hasDerivAt_id' x).pow 3).const_mul ((27811/84624):ℝ))).add
      (((hasDerivAt_id' x).pow 5).const_mul ((721/10320):ℝ))).add
      (((hasDerivAt_id' x).pow 7).const_mul ((-77/240):ℝ))) using 1
  ring

def polarB6 (x : ℝ) := ((130851/14104))*x^1 + ((-300055/7052))*x^3 + ((5495/344))*x^5 + ((77/2))*x^7
def polarB6' (x : ℝ) := ((130851/14104)) + ((-900165/7052))*x^2 + ((27475/344))*x^4 + ((539/2))*x^6

theorem polarB6_d1 (x : ℝ) : HasDerivAt polarB6 (polarB6' x) x := by
  unfold polarB6 polarB6'
  convert! ((((((hasDerivAt_id' x).pow 1).const_mul ((130851/14104):ℝ)).add
      (((hasDerivAt_id' x).pow 3).const_mul ((-300055/7052):ℝ))).add
      (((hasDerivAt_id' x).pow 5).const_mul ((5495/344):ℝ))).add
      (((hasDerivAt_id' x).pow 7).const_mul ((77/2):ℝ))) using 1
  ring

theorem cross_zonal6 (a b : ℝ) :
    (∫ x in (-1:ℝ)..1, polarKernel zonal6 zonal6' zonal6'' a b x) =
    (a*(-6103/35260)+b*(6783/1763))*polarNorm := by
  refine polar_primitive (Q := fun x => a*polarA6 x+b*polarB6 x)
    (R := fun x => a*polarA6' x+b*polarB6' x) _ ?_ ?_ ?_
  · unfold polarKernel polarWeight zonal6 zonal6' zonal6''
    fun_prop
  · intro x
    exact ((polarA6_d1 x).const_mul a).add ((polarB6_d1 x).const_mul b)
  · intro x
    unfold polarKernel zonal6 zonal6' zonal6'' polarA6 polarB6 polarA6' polarB6'
    ring

def zonal10 (x : ℝ) := ((-63/256)) + ((3465/256))*x^2 + ((-15015/128))*x^4 + ((45045/128))*x^6 + ((-109395/256))*x^8 + ((46189/256))*x^10
def zonal10' (x : ℝ) := ((3465/128))*x^1 + ((-15015/32))*x^3 + ((135135/64))*x^5 + ((-109395/32))*x^7 + ((230945/128))*x^9

theorem zonal10_d1 (x : ℝ) : HasDerivAt zonal10 (zonal10' x) x := by
  unfold zonal10 zonal10'
  convert! ((((((hasDerivAt_const x ((-63/256):ℝ)).add
      (((hasDerivAt_id' x).pow 2).const_mul ((3465/256):ℝ))).add
      (((hasDerivAt_id' x).pow 4).const_mul ((-15015/128):ℝ))).add
      (((hasDerivAt_id' x).pow 6).const_mul ((45045/128):ℝ))).add
      (((hasDerivAt_id' x).pow 8).const_mul ((-109395/256):ℝ))).add
      (((hasDerivAt_id' x).pow 10).const_mul ((46189/256):ℝ))) using 1
  ring

def zonal10'' (x : ℝ) := ((3465/128)) + ((-45045/32))*x^2 + ((675675/64))*x^4 + ((-765765/32))*x^6 + ((2078505/128))*x^8

theorem zonal10_d2 (x : ℝ) : HasDerivAt zonal10' (zonal10'' x) x := by
  unfold zonal10' zonal10''
  convert! (((((((hasDerivAt_id' x).pow 1).const_mul ((3465/128):ℝ)).add
      (((hasDerivAt_id' x).pow 3).const_mul ((-15015/32):ℝ))).add
      (((hasDerivAt_id' x).pow 5).const_mul ((135135/64):ℝ))).add
      (((hasDerivAt_id' x).pow 7).const_mul ((-109395/32):ℝ))).add
      (((hasDerivAt_id' x).pow 9).const_mul ((230945/128):ℝ))) using 1
  ring

def polarA10 (x : ℝ) := ((-28903941/148486912))*x^1 + ((284545305/148486912))*x^3 + ((-9126975/1810816))*x^5 + ((752895/294784))*x^7 + ((2589015/589568))*x^9 + ((-46189/12544))*x^11
def polarA10' (x : ℝ) := ((-28903941/148486912)) + ((853635915/148486912))*x^2 + ((-45634875/1810816))*x^4 + ((752895/42112))*x^6 + ((23301135/589568))*x^8 + ((-508079/12544))*x^10

theorem polarA10_d1 (x : ℝ) : HasDerivAt polarA10 (polarA10' x) x := by
  unfold polarA10 polarA10'
  convert! ((((((((hasDerivAt_id' x).pow 1).const_mul ((-28903941/148486912):ℝ)).add
      (((hasDerivAt_id' x).pow 3).const_mul ((284545305/148486912):ℝ))).add
      (((hasDerivAt_id' x).pow 5).const_mul ((-9126975/1810816):ℝ))).add
      (((hasDerivAt_id' x).pow 7).const_mul ((752895/294784):ℝ))).add
      (((hasDerivAt_id' x).pow 9).const_mul ((2589015/589568):ℝ))).add
      (((hasDerivAt_id' x).pow 11).const_mul ((-46189/12544):ℝ))) using 1
  ring

def polarB10 (x : ℝ) := ((1764210195/74243456))*x^1 + ((-772257585/2320108))*x^3 + ((1126796385/905408))*x^5 + ((-101023065/73696))*x^7 + ((-72480265/294784))*x^9 + ((1154725/1568))*x^11
def polarB10' (x : ℝ) := ((1764210195/74243456)) + ((-2316772755/2320108))*x^2 + ((5633981925/905408))*x^4 + ((-101023065/10528))*x^6 + ((-652322385/294784))*x^8 + ((12701975/1568))*x^10

theorem polarB10_d1 (x : ℝ) : HasDerivAt polarB10 (polarB10' x) x := by
  unfold polarB10 polarB10'
  convert! ((((((((hasDerivAt_id' x).pow 1).const_mul ((1764210195/74243456):ℝ)).add
      (((hasDerivAt_id' x).pow 3).const_mul ((-772257585/2320108):ℝ))).add
      (((hasDerivAt_id' x).pow 5).const_mul ((1126796385/905408):ℝ))).add
      (((hasDerivAt_id' x).pow 7).const_mul ((-101023065/73696):ℝ))).add
      (((hasDerivAt_id' x).pow 9).const_mul ((-72480265/294784):ℝ))).add
      (((hasDerivAt_id' x).pow 11).const_mul ((1154725/1568):ℝ))) using 1
  ring

theorem cross_zonal10 (a b : ℝ) :
    (∫ x in (-1:ℝ)..1, polarKernel zonal10 zonal10' zonal10'' a b x) =
    (a*(-29835/580027)+b*(1918620/580027))*polarNorm := by
  refine polar_primitive (Q := fun x => a*polarA10 x+b*polarB10 x)
    (R := fun x => a*polarA10' x+b*polarB10' x) _ ?_ ?_ ?_
  · unfold polarKernel polarWeight zonal10 zonal10' zonal10''
    fun_prop
  · intro x
    exact ((polarA10_d1 x).const_mul a).add ((polarB10_d1 x).const_mul b)
  · intro x
    unfold polarKernel zonal10 zonal10' zonal10'' polarA10 polarB10 polarA10' polarB10'
    ring

theorem polar_norm_pos : 0 < polarNorm := by
  unfold polarNorm polarWeight
  apply intervalIntegral.integral_pos (by norm_num)
  · fun_prop
  · intro x _
    exact mul_nonneg (Even.pow_nonneg (by decide : Even 18) _) (by positivity)
  · exact ⟨0,by norm_num,by norm_num⟩

/-- After removing the common factor sin(θ)^36 the two summands are
the coefficients of sin(19φ)^2 and cos(19φ)^2, respectively. -/
theorem polar_contraction (P D E : ℝ → ℝ) (a b x : ℝ) :
    polarWeight x * ((a*P x + b*(-18*x*D x-x*D x+(1-x^2)*E x)) +
      (a*x^2*P x+b*(-x*(18*x^2-(1-x^2))*D x-x^3*D x))) =
      polarKernel P D E a b x := by
  unfold polarKernel
  ring

theorem cross_zonal_signs :
    (∫ x in (-1:ℝ)..1, polarKernel zonal6 zonal6' zonal6'' 1 0 x) < 0 ∧
    (∫ x in (-1:ℝ)..1, polarKernel zonal10 zonal10' zonal10'' 1 0 x) < 0 ∧
    0 < (∫ x in (-1:ℝ)..1, polarKernel zonal6 zonal6' zonal6'' 0 1 x) ∧
    0 < (∫ x in (-1:ℝ)..1, polarKernel zonal10 zonal10' zonal10'' 0 1 x) := by
  rw [cross_zonal6,cross_zonal10,cross_zonal6,cross_zonal10]
  have h := polar_norm_pos
  constructor
  · exact mul_neg_of_neg_of_pos (by norm_num) h
  refine ⟨mul_neg_of_neg_of_pos (by norm_num) h, mul_pos (by norm_num) h, mul_pos (by norm_num) h⟩

end IndependentAudit.Tail.Mode
