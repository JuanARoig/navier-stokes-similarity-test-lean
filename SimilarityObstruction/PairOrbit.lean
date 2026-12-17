import SimilarityObstruction.PairSymmetry

/-! The character hypotheses follow from a single nonidentity 19th root.
No quadrature assumptions for the radius, latitude or time enter here. -/
noncomputable section
namespace IndependentAudit.Tail.Mode

variable {u : ℂ}

theorem rotation_norm (hu : u^19 = 1) (j : ℕ) :
    Complex.normSq (u^j) = 1 := by
  have ht : Complex.normSq u ^ 19 = 1 := by rw [← map_pow,hu,map_one]
  have h : Complex.normSq u = 1 :=
    (show Odd 19 from ⟨9,rfl⟩).strictMono_pow.injective (ht.trans (one_pow _).symm)
  rw [map_pow,h,one_pow]

theorem rotation_moments (hu : u^19 = 1) (hn : u ≠ 1) (n : ℕ) (h : 1 ≤ n) (hh : n ≤ 4) :
    ∑ j ∈ Finset.range 19, (u^j)^n = 0 := by
  have hp : (u^n)^19 = 1 := by rw [← pow_mul,mul_comm,pow_mul,hu,one_pow]
  have hq : u^n ≠ 1 := by
    intro he
    apply hn
    interval_cases n
    · simpa using he
    · rw [show 19 = 2*9+1 by decide,pow_succ,pow_mul,he,one_pow,one_mul] at hu
      exact hu
    · rw [show 19 = 3*6+1 by decide,pow_succ,pow_mul,he,one_pow,one_mul] at hu
      exact hu
    · calc
        u = u^19*u := by rw [hu,one_mul]
        _ = (u^4)^5 := by ring
        _ = 1 := by rw [he,one_pow]
  have eq := rotation_cancel hp (one_pow 19) hq 1
  simp only [div_one,mul_one] at eq
  refine Eq.trans (Finset.sum_congr rfl ?_) eq
  intro i _
  rw [← pow_mul,mul_comm,pow_mul]

theorem orbit_square (hu : u^19 = 1) (hn : u ≠ 1) (F S : ℝ) (J H : ℂ) (t : ℝ) :
    (∑ j ∈ Finset.range 19,
      (F+t*(u^j*J).re+t^2*(S+((u^j)^2*H).re))^2)/19 =
      F^2+t^2*(Complex.normSq J/2+2*F*S)+t^4*(S^2+Complex.normSq H/2) :=
  sector_energy F S J H t (fun j => u^j) (fun j _ => rotation_norm hu j)
    (by simpa using rotation_moments hu hn 1 le_rfl (by decide))
    (rotation_moments hu hn 2 (by decide) (by decide))
    (rotation_moments hu hn 3 (by decide) (by decide))
    (rotation_moments hu hn 4 (by decide) (by decide))

/-- One entry of the convective product, in the rotating frame. -/
theorem rotated_product {w : ℂ} (hw : Complex.normSq w = 1) (v g : ℂ) :
    (w*v).re*(w*g).re = (star v*g).re/2+(w^2*(v*g/2)).re := by
  rw [pair_sector_split,show star (w*v)*(w*g) = star v*g by
    rw [star_mul,show star v*star w*(w*g) = star w*w*(star v*g) by ring,
      Complex.star_def,mul_comm ((starRingEnd ℂ) w) w,Complex.mul_conj,hw,Complex.ofReal_one,one_mul]]
  rw [show w*v*(w*g) = w^2*(v*g/2)*2 by ring]
  simp [Complex.mul_re]

theorem orbit_transport (hu : u^19 = 1) (hn : u ≠ 1) (F : ℝ) (J v g : ℂ) (t : ℝ) :
    (∑ j ∈ Finset.range 19,
      (F+t*(u^j*J).re+t^2*((u^j*v).re*(u^j*g).re)))/19 =
      F+t^2*((star v*g).re/2) := by
  have h₁ : ∑ j ∈ Finset.range 19, u^j = 0 := by
    simpa using rotation_moments hu hn 1 le_rfl (by decide)
  have h₂ := rotation_moments hu hn 2 (by decide) (by decide)
  simp_rw [rotated_product (rotation_norm hu _)]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Complex.re_sum,
    ← Finset.sum_mul,h₁,h₂]
  simp
  ring

end IndependentAudit.Tail.Mode
