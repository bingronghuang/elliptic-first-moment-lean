import EllipticFirstMoment.LocalRecurrence
import Mathlib.NumberTheory.GaussSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp

/-!
# The finite Fourier transform of the cubic trace

This file proves the finite-field calculation underlying `raw:finite-transform`.
The cubic trace is the actual character sum defined in `LocalRecurrence`; all
additive characters and Gauss sums are mathlib's objects. No Fourier-transform
formula is assumed as an input.
-/

namespace EllipticFirstMoment

open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The actual quadratic character, with values embedded in the complex numbers. -/
def complexQuadraticChar (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    MulChar F ℂ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)

@[simp] theorem complexQuadraticChar_apply (x : F) :
    complexQuadraticChar F x = (quadraticChar F x : ℂ) := rfl

omit [DecidableEq F] in
/-- Translation of the multiplicative character inside the one-dimensional
Fourier transform, with the sign of the phase retained exactly. -/
theorem translated_character_fourier (χ : MulChar F ℂ) (ψ : AddChar F ℂ)
    (c k : F) :
    (∑ b : F, χ (c + b) * ψ (k * b)) =
      ψ (-k * c) * gaussSum χ (ψ.mulShift k) := by
  calc
    _ = ∑ t : F, χ (c + (t + -c)) * ψ (k * (t + -c)) :=
      (Equiv.sum_comp (Equiv.addRight (-c))
        (fun b : F => χ (c + b) * ψ (k * b))).symm
    _ = ∑ t : F, χ t * ψ (-k * c + k * t) := by
      apply Finset.sum_congr rfl
      intro t _
      congr 2 <;> ring
    _ = _ := by
      simp only [AddChar.map_add_eq_mul, gaussSum, AddChar.mulShift_apply,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring

/-- The second Fourier sum imposes the equation `h = k*x`. -/
theorem cubic_linear_fourier (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (h k x : F) :
    (∑ a : F, ψ (h * a) * ψ (-k * (x ^ 3 + a * x))) =
      ψ (-k * x ^ 3) * if h - k * x = 0 then (Fintype.card F : ℂ) else 0 := by
  have hp (a : F) : h * a + -k * (x ^ 3 + a * x) =
      -k * x ^ 3 + a * (h - k * x) := by ring
  simp_rw [← AddChar.map_add_eq_mul, hp, AddChar.map_add_eq_mul]
  rw [← Finset.mul_sum, AddChar.sum_mulShift _ hψ]
  split_ifs <;> rfl

/-- Scaling the additive character in a quadratic Gauss sum. -/
theorem quadratic_gaussSum_mulShift (ψ : AddChar F ℂ) {k : F} (hk : k ≠ 0) :
    gaussSum (complexQuadraticChar F) (ψ.mulShift k) =
      complexQuadraticChar F k * gaussSum (complexQuadraticChar F) ψ := by
  have hχ : (complexQuadraticChar F).IsQuadratic :=
    (quadraticChar_isQuadratic F).comp (Int.castRingHom ℂ)
  simpa only [hχ.inv, Units.val_mk0] using
    gaussSum_mulShift_eq (complexQuadraticChar F) ψ (Units.mk0 k hk)

/-- In odd characteristic the complex quadratic character is nonprincipal. -/
theorem complexQuadraticChar_ne_one (hF : ringChar F ≠ 2) :
    complexQuadraticChar F ≠ 1 := by
  obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one (F := F) hF
  have hu0 : u ≠ 0 := by
    intro h
    simp [h] at hu
  intro heq
  have hval := congrArg (fun χ : MulChar F ℂ => χ u) heq
  simp only [complexQuadraticChar_apply, hu, Int.cast_neg, Int.cast_one,
    MulChar.one_apply (isUnit_iff_ne_zero.mpr hu0)] at hval
  norm_num at hval

/-- The Gauss factor has exactly the square-root magnitude needed in the
Poisson normalization, proved for the actual quadratic character. -/
theorem norm_quadratic_gaussSum (hF : ringChar F ≠ 2)
    (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) :
    ‖gaussSum (complexQuadraticChar F) ψ‖ = Real.sqrt (Fintype.card F) := by
  have hprod : gaussSum (complexQuadraticChar F) ψ *
      star (gaussSum (complexQuadraticChar F) ψ) = (Fintype.card F : ℂ) := by
    rw [star_gaussSum_eq]
    exact gaussSum_mul_gaussSum_eq_card (complexQuadraticChar_ne_one hF) hψ
  have hsq : ‖gaussSum (complexQuadraticChar F) ψ‖ ^ 2 = (Fintype.card F : ℝ) := by
    apply Complex.ofReal_injective
    simpa only [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow,
      Complex.ofReal_natCast] using hprod
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- The unnormalized transform at every nonzero second frequency. -/
theorem cubicTrace_fourier_nonzero (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (h : F) {k : F} (hk : k ≠ 0) :
    (∑ a : F, ∑ b : F, (cubicTrace a b : ℂ) * ψ (h * a + k * b)) =
      -(Fintype.card F : ℂ) * gaussSum (complexQuadraticChar F) ψ *
        complexQuadraticChar F k * ψ (-(h ^ 3) / k ^ 2) := by
  have hinner (x a : F) :
      (∑ b : F, complexQuadraticChar F (x ^ 3 + a * x + b) *
        ψ (h * a + k * b)) =
      gaussSum (complexQuadraticChar F) (ψ.mulShift k) *
        (ψ (h * a) * ψ (-k * (x ^ 3 + a * x))) := by
    calc
      _ = ψ (h * a) * ∑ b : F,
          complexQuadraticChar F (x ^ 3 + a * x + b) * ψ (k * b) := by
        simp only [AddChar.map_add_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ = _ := by
        rw [translated_character_fourier]
        ring
  have hcond (x : F) : h - k * x = 0 ↔ x = h / k := by
    rw [sub_eq_zero, mul_comm k x, eq_comm, ← eq_div_iff hk]
  have hphase : -k * (h / k) ^ 3 = -(h ^ 3) / k ^ 2 := by
    field_simp
  calc
    _ = -(∑ a : F, ∑ b : F, ∑ x : F,
        complexQuadraticChar F (x ^ 3 + a * x + b) * ψ (h * a + k * b)) := by
      simp only [cubicTrace, Int.cast_neg, Int.cast_sum, neg_mul,
        Finset.sum_mul, Finset.sum_neg_distrib, complexQuadraticChar_apply]
    _ = -(∑ x : F, ∑ a : F, ∑ b : F,
        complexQuadraticChar F (x ^ 3 + a * x + b) * ψ (h * a + k * b)) := by
      congr 1
      calc
        _ = ∑ a : F, ∑ x : F, ∑ b : F,
            complexQuadraticChar F (x ^ 3 + a * x + b) * ψ (h * a + k * b) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = -(gaussSum (complexQuadraticChar F) (ψ.mulShift k) *
        ∑ x : F, ψ (-k * x ^ 3) *
          if h - k * x = 0 then (Fintype.card F : ℂ) else 0) := by
      simp_rw [hinner, ← Finset.mul_sum, cubic_linear_fourier ψ hψ]
    _ = -(gaussSum (complexQuadraticChar F) (ψ.mulShift k) *
        (ψ (-(h ^ 3) / k ^ 2) * (Fintype.card F : ℂ))) := by
      simp only [hcond, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, hphase]
    _ = _ := by
      rw [quadratic_gaussSum_mulShift ψ hk]
      ring

/-- The entire `k=0` axis vanishes, including `h=0`. -/
theorem cubicTrace_fourier_zero (hF : ringChar F ≠ 2)
    (ψ : AddChar F ℂ) (h : F) :
    (∑ a : F, ∑ b : F, (cubicTrace a b : ℂ) * ψ (h * a + (0 : F) * b)) = 0 := by
  simp only [zero_mul, add_zero, ← Finset.sum_mul]
  have hb (a : F) : (∑ b : F, (cubicTrace a b : ℂ)) = 0 := by
    exact_mod_cast sum_cubicTrace_right hF a
  simp only [hb, zero_mul, Finset.sum_const_zero]

/-- Analytic normalization of the local cubic trace. -/
noncomputable def normalizedCubicTrace (a b : F) : ℂ :=
  (cubicTrace a b : ℂ) / (Real.sqrt (Fintype.card F) : ℂ)

/-- Dividing the actual trace by `sqrt #F` gives the precise `-sqrt #F`
Fourier normalization used at a prime in the manuscript. -/
theorem normalizedCubicTrace_fourier_nonzero (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (h : F) {k : F} (hk : k ≠ 0) :
    (∑ a : F, ∑ b : F, normalizedCubicTrace a b * ψ (h * a + k * b)) =
      -(Real.sqrt (Fintype.card F) : ℂ) * gaussSum (complexQuadraticChar F) ψ *
        complexQuadraticChar F k * ψ (-(h ^ 3) / k ^ 2) := by
  have hs : (Fintype.card F : ℂ) / (Real.sqrt (Fintype.card F) : ℂ) =
      (Real.sqrt (Fintype.card F) : ℂ) := by
    exact_mod_cast (Real.div_sqrt (x := (Fintype.card F : ℝ)))
  simp only [normalizedCubicTrace, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [cubicTrace_fourier_nonzero ψ hψ h hk]
  calc
    _ = -((Fintype.card F : ℂ) / (Real.sqrt (Fintype.card F) : ℂ)) *
        gaussSum (complexQuadraticChar F) ψ * complexQuadraticChar F k *
          ψ (-(h ^ 3) / k ^ 2) := by ring
    _ = _ := by rw [hs]

theorem normalizedCubicTrace_fourier_zero (hF : ringChar F ≠ 2)
    (ψ : AddChar F ℂ) (h : F) :
    (∑ a : F, ∑ b : F, normalizedCubicTrace a b *
      ψ (h * a + (0 : F) * b)) = 0 := by
  simp only [normalizedCubicTrace, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [cubicTrace_fourier_zero hF ψ h, zero_div]

#print axioms translated_character_fourier
#print axioms cubic_linear_fourier
#print axioms quadratic_gaussSum_mulShift
#print axioms complexQuadraticChar_ne_one
#print axioms norm_quadratic_gaussSum
#print axioms cubicTrace_fourier_nonzero
#print axioms cubicTrace_fourier_zero
#print axioms normalizedCubicTrace_fourier_nonzero
#print axioms normalizedCubicTrace_fourier_zero

end EllipticFirstMoment
