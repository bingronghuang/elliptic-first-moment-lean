import EllipticFirstMoment.ImprimitiveGauss
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.MulChar.Lemmas

/-! # The actual multiplicative character expansion of the additive phase -/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped BigOperators ComplexConjugate

variable {q : ℕ} [NeZero q]

theorem gauss_character_sum (a : ZMod q) (ha : IsUnit a) :
    (∑ χ : DirichletCharacter ℂ q,
      gaussSum χ ZMod.stdAddChar * χ a⁻¹) =
        (q.totient : ℂ) * ZMod.stdAddChar a := by
  let : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod q)ˣ) :=
    HasEnoughRootsOfUnity.of_card_le (by rw [Complex.card_rootsOfUnity])
  calc
    _ = ∑ x : ZMod q, ZMod.stdAddChar x *
        ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * χ x := by
      simp only [gaussSum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro χ hχ
      ring
    _ = ∑ x : ZMod q, ZMod.stdAddChar x *
        (if a = x then (q.totient : ℂ) else 0) := by
      simp_rw [sum_char_inv_mul_char_eq ℂ ha]
    _ = _ := by simp [eq_comm, mul_comm]

theorem dirichlet_character_inverse_eq_conj (χ : DirichletCharacter ℂ q)
    (a : ZMod q) (ha : IsUnit a) : χ a⁻¹ = star (χ a) := by
  obtain ⟨u, rfl⟩ := ha
  rw [ZMod.inv_coe_unit, MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit]

/-- Positive additive exponent and the usual conjugate on the character
at the phase argument, with exactly the factor `1/φ(q)`. -/
theorem gauss_character_expansion (a : ZMod q) (ha : IsUnit a) :
    ZMod.stdAddChar a = (q.totient : ℂ)⁻¹ *
      ∑ χ : DirichletCharacter ℂ q, gaussSum χ ZMod.stdAddChar * star (χ a) := by
  have hφ : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  simp_rw [← dirichlet_character_inverse_eq_conj _ a ha]
  rw [gauss_character_sum a ha, ← mul_assoc, inv_mul_cancel₀ hφ, one_mul]

/-- The numerator and the inverse variable are separated into their
respective conjugate and direct multiplicative characters. -/
theorem gauss_character_expansion_mul_inv (a r : (ZMod q)ˣ) :
    ZMod.stdAddChar ((a * r⁻¹ : (ZMod q)ˣ) : ZMod q) =
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
        gaussSum χ ZMod.stdAddChar * star (χ a) * χ r := by
  rw [gauss_character_expansion _ (Units.isUnit _)]
  congr 1
  apply Finset.sum_congr rfl
  intro χ hχ
  have hr : χ ((r⁻¹ : (ZMod q)ˣ) : ZMod q) = star (χ r) := by
    rw [← ZMod.inv_coe_unit]
    exact dirichlet_character_inverse_eq_conj χ r (Units.isUnit r)
  rw [Units.val_mul, map_mul, hr, star_mul, star_star]
  ring

/-- The exact cubic numerator in `lf:characters`. The first unit is the
residue of `g₀³/g`, and the second is the residue of the remaining variable. -/
theorem gauss_character_expansion_cubic (a u r : (ZMod q)ˣ) :
    ZMod.stdAddChar (((a * u ^ 3) * r⁻¹ : (ZMod q)ˣ) : ZMod q) =
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
        gaussSum χ ZMod.stdAddChar * star (χ a) * (star (χ u)) ^ 3 * χ r := by
  rw [gauss_character_expansion_mul_inv]
  congr 1
  apply Finset.sum_congr rfl
  intro χ hχ
  rw [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, star_mul, star_pow]
  ring

#print axioms gauss_character_expansion
#print axioms gauss_character_expansion_mul_inv
#print axioms gauss_character_expansion_cubic

end EllipticFirstMoment
