import EllipticFirstMoment.CharacterMoment
import EllipticFirstMoment.PrimeFourier

/-! Exact two-dimensional Parseval for the periodic weight in
`raw:additive-parseval`. The modulus is arbitrary and positive. -/

namespace EllipticFirstMoment

open scoped BigOperators ComplexConjugate

variable {q : ℕ} [NeZero q]

theorem standardAddChar_orthogonality (a b : ZMod q) :
    (∑ h : ZMod q, star (ZMod.stdAddChar (h * a)) * ZMod.stdAddChar (h * b)) =
      if a = b then (q : ℂ) else 0 := by
  have he (h : ZMod q) : -(h * a) + h * b = h * (b - a) := by ring
  simp only [Complex.star_def, ← AddChar.map_neg_eq_conj,
    ← AddChar.map_add_eq_mul, he]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q)]
  simp only [sub_eq_zero, eq_comm, ZMod.card]
  split_ifs <;> rfl

/-- Parseval for a finite matrix whose orthogonality is specified exactly.
This algebraic lemma is instantiated below with actual additive characters. -/
theorem finite_transform_parseval {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (K : κ → ι → ℂ) (C : ℝ)
    (hK : ∀ a b, (∑ h, star (K h a) * K h b) = if a = b then (C : ℂ) else 0)
    (f : ι → ℂ) :
    (∑ h, ‖∑ a, f a * K h a‖ ^ 2) = C * ∑ a, ‖f a‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
    ← Complex.conj_mul']
  simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ h, ∑ a, ∑ b, (star (f b) * f a) * (star (K h b) * K h a) := by
      apply Finset.sum_congr rfl
      intro h _
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      exact mul_mul_mul_comm (star (f b)) (star (K h b)) (f a) (K h a)
    _ = ∑ a, ∑ b, (star (f b) * f a) * ∑ h, star (K h b) * K h a := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      exact (Finset.mul_sum _ _ _).symm
    _ = _ := by simp_rw [hK]; simp [mul_comm]

theorem standardAddChar_parseval (f : ZMod q → ℂ) :
    (∑ h : ZMod q, ‖∑ a : ZMod q, f a * ZMod.stdAddChar (h * a)‖ ^ 2) =
      (q : ℝ) * ∑ a : ZMod q, ‖f a‖ ^ 2 := by
  exact finite_transform_parseval (fun h a : ZMod q => ZMod.stdAddChar (h * a))
    q (by intro a b; simpa using standardAddChar_orthogonality a b) f

noncomputable def periodicFourier (G : ZMod q → ZMod q → ℂ) (u v : ZMod q) : ℂ :=
  ∑ a : ZMod q, ∑ b : ZMod q, G a b * ZMod.stdAddChar (u * a + v * b)

theorem periodicFourier_parseval (G : ZMod q → ZMod q → ℂ) :
    (∑ u : ZMod q, ∑ v : ZMod q, ‖periodicFourier G u v‖ ^ 2) =
      (q : ℝ) ^ 2 * ∑ a : ZMod q, ∑ b : ZMod q, ‖G a b‖ ^ 2 := by
  have he (u v : ZMod q) : periodicFourier G u v =
      ∑ a : ZMod q, (∑ b : ZMod q, G a b * ZMod.stdAddChar (v * b)) *
        ZMod.stdAddChar (u * a) := by
    simp only [periodicFourier, Finset.sum_mul, AddChar.map_add_eq_mul]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  simp_rw [he]
  rw [Finset.sum_comm]
  simp_rw [standardAddChar_parseval, ← Finset.mul_sum]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  simp_rw [standardAddChar_parseval, ← Finset.mul_sum]
  ring

noncomputable def normalizedPeriodicFourier
    (G : ZMod q → ZMod q → ℂ) (u v : ZMod q) : ℂ :=
  periodicFourier G u v / (q : ℂ) ^ 2

theorem normalizedPeriodicFourier_parseval (G : ZMod q → ZMod q → ℂ) :
    (∑ u : ZMod q, ∑ v : ZMod q, ‖normalizedPeriodicFourier G u v‖ ^ 2) =
      (∑ a : ZMod q, ∑ b : ZMod q, ‖G a b‖ ^ 2) / (q : ℝ) ^ 2 := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  simp only [normalizedPeriodicFourier, norm_div, norm_pow, Complex.norm_natCast,
    div_pow, ← Finset.sum_div]
  rw [periodicFourier_parseval]
  field_simp

/-- The exact bound in `raw:additive-parseval`, including both powers of
the modulus in the Fourier normalization. -/
theorem normalizedPeriodicFourier_mass_le_one (G : ZMod q → ZMod q → ℂ)
    (hG : ∀ a b, ‖G a b‖ ≤ 1) :
    (∑ u : ZMod q, ∑ v : ZMod q, ‖normalizedPeriodicFourier G u v‖ ^ 2) ≤ 1 := by
  rw [normalizedPeriodicFourier_parseval]
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  apply (div_le_one (by positivity : (0 : ℝ) < (q : ℝ) ^ 2)).mpr
  calc
    _ ≤ ∑ _a : ZMod q, ∑ _b : ZMod q, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      nlinarith [hG a b, norm_nonneg (G a b)]
    _ = _ := by simp [pow_two]

end EllipticFirstMoment
