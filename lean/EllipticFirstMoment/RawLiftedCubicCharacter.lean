import EllipticFirstMoment.InducedGauss
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-! # The lifted cubic character at every signed integer

The product at lcm(q,m) agrees with the product of the original character
values at every integer, including nonunits. An individual character
need not retain its value at a nonunit of the larger modulus. The proof
therefore separates units at the least common multiple from the two
possible original nonunit conditions, where the product vanishes.

The final identities split a signed positive integer into its constant
sign factor and the positive-variable character. They require no unit
condition on either factor. In particular, q=m=1 and the argument zero
are retained. No analytic input or original-block identity is assumed.
New source awaiting root-controlled compilation and axiom audit.
-/

namespace EllipticFirstMoment

open DirichletCharacter

theorem raw_intCast_isUnit_iff_natAbs_coprime (z : ℤ) (q : ℕ) :
    IsUnit (z : ZMod q) ↔ z.natAbs.Coprime q := by
  rw [ZMod.isUnit_intCast_iff_isCoprime, Int.isCoprime_iff_gcd_eq_one,
    Int.gcd_def, Int.natAbs_natCast, Nat.coprime_iff_gcd_eq_one,
    Nat.gcd_comm q z.natAbs]

theorem raw_natAbs_coprime_lcm_iff (z : ℤ) (q m : ℕ) :
    z.natAbs.Coprime (q.lcm m) ↔ z.natAbs.Coprime q ∧ z.natAbs.Coprime m := by
  constructor
  · intro hz
    exact ⟨hz.of_dvd_right (Nat.dvd_lcm_left q m),
      hz.of_dvd_right (Nat.dvd_lcm_right q m)⟩
  · rintro ⟨hzq, hzm⟩
    exact (Nat.coprime_mul_iff_right.mpr ⟨hzq, hzm⟩).of_dvd_right (Nat.lcm_dvd_mul q m)

/-- An individual value is preserved only under the stated unit condition
at the new modulus. No pointwise extension to its nonunits is used. -/
theorem raw_changeLevel_intCast_of_coprime {q ℓ : ℕ} [NeZero q] [NeZero ℓ]
    (hq : q ∣ ℓ) (χ : DirichletCharacter ℂ q) (z : ℤ)
    (hz : z.natAbs.Coprime ℓ) :
    changeLevel hq χ (z : ZMod ℓ) = χ (z : ZMod q) := by
  have hu : IsUnit (z : ZMod ℓ) := (raw_intCast_isUnit_iff_natAbs_coprime z ℓ).mpr hz
  simpa only [map_intCast] using changeLevel_apply_castHom_of_isUnit hq χ (z : ZMod ℓ) hu

/-- The actual lifted cubic character has the required pointwise value
at every signed integer, including all zero-value cases. -/
theorem raw_lifted_cubic_character_intCast {q m : ℕ} [NeZero q] [NeZero m]
    (χ : DirichletCharacter ℂ q) (ξ : DirichletCharacter ℂ m) (z : ℤ) :
    ((changeLevel (Nat.dvd_lcm_left q m) χ)⁻¹ ^ 3 *
      changeLevel (Nat.dvd_lcm_right q m) ξ) (z : ZMod (q.lcm m)) =
        (star (χ (z : ZMod q))) ^ 3 * ξ (z : ZMod m) := by
  letI : NeZero (q.lcm m) := ⟨Nat.lcm_ne_zero (NeZero.ne q) (NeZero.ne m)⟩
  by_cases hz : z.natAbs.Coprime (q.lcm m)
  · rw [MulChar.mul_apply, MulChar.pow_apply' _ (by decide : (3 : ℕ) ≠ 0),
      ← MulChar.star_apply',
      raw_changeLevel_intCast_of_coprime (Nat.dvd_lcm_left q m) χ z hz,
      raw_changeLevel_intCast_of_coprime (Nat.dvd_lcm_right q m) ξ z hz]
  · have hleft : ((changeLevel (Nat.dvd_lcm_left q m) χ)⁻¹ ^ 3 *
        changeLevel (Nat.dvd_lcm_right q m) ξ) (z : ZMod (q.lcm m)) = 0 :=
      MulChar.map_nonunit _ (fun hu => hz ((raw_intCast_isUnit_iff_natAbs_coprime z _).mp hu))
    rw [hleft]
    by_cases hzq : z.natAbs.Coprime q
    · have hzm : ¬z.natAbs.Coprime m :=
        fun hm => hz ((raw_natAbs_coprime_lcm_iff z q m).mpr ⟨hzq, hm⟩)
      have hzero : ξ (z : ZMod m) = 0 :=
        MulChar.map_nonunit ξ (fun hu => hzm ((raw_intCast_isUnit_iff_natAbs_coprime z m).mp hu))
      simp only [hzero, mul_zero]
    · have hzero : χ (z : ZMod q) = 0 :=
        MulChar.map_nonunit χ (fun hu => hzq ((raw_intCast_isUnit_iff_natAbs_coprime z q).mp hu))
      simp only [hzero, star_zero, zero_pow (by decide : (3 : ℕ) ≠ 0), zero_mul]

theorem raw_lifted_cubic_character_natCast {q m : ℕ} [NeZero q] [NeZero m]
    (χ : DirichletCharacter ℂ q) (ξ : DirichletCharacter ℂ m) (n : ℕ) :
    ((changeLevel (Nat.dvd_lcm_left q m) χ)⁻¹ ^ 3 *
      changeLevel (Nat.dvd_lcm_right q m) ξ) (n : ZMod (q.lcm m)) =
        (star (χ (n : ZMod q))) ^ 3 * ξ (n : ZMod m) := by
  simpa only [Int.cast_natCast] using raw_lifted_cubic_character_intCast χ ξ (n : ℤ)

/-- Vanishing uses noninvertibility rather than a claim that every
character vanishes at zero. The latter would be false at modulus one. -/
theorem raw_lifted_cubic_character_zero_of_not_coprime
    {q m : ℕ} [NeZero q] [NeZero m]
    (χ : DirichletCharacter ℂ q) (ξ : DirichletCharacter ℂ m) (z : ℤ)
    (hz : ¬z.natAbs.Coprime (q.lcm m)) :
    ((changeLevel (Nat.dvd_lcm_left q m) χ)⁻¹ ^ 3 *
      changeLevel (Nat.dvd_lcm_right q m) ξ) (z : ZMod (q.lcm m)) = 0 :=
  MulChar.map_nonunit _ (fun hu => hz ((raw_intCast_isUnit_iff_natAbs_coprime z _).mp hu))

/-- This factorization needs neither ε=±1 nor invertibility. It therefore
applies to both signs without excluding the positive variable n=0. -/
theorem raw_cubic_character_signed_natCast {q m : ℕ} [NeZero q] [NeZero m]
    (χ : DirichletCharacter ℂ q) (ξ : DirichletCharacter ℂ m) (ε : ℤ) (n : ℕ) :
    (star (χ ((ε * (n : ℤ) : ℤ) : ZMod q))) ^ 3 *
        ξ ((ε * (n : ℤ) : ℤ) : ZMod m) =
      ((star (χ (ε : ZMod q))) ^ 3 * ξ (ε : ZMod m)) *
        ((star (χ (n : ZMod q))) ^ 3 * ξ (n : ZMod m)) := by
  simp only [Int.cast_mul, Int.cast_natCast, map_mul, star_mul, mul_pow]
  ring

/-- The sign scalar in the actual Mellin character formula. For ε=±1
it is exactly bar(χ(ε))³ ξ(ε), while the n-dependent factor is the
single character at lcm(q,m). -/
theorem raw_lifted_cubic_character_signed_natCast
    {q m : ℕ} [NeZero q] [NeZero m]
    (χ : DirichletCharacter ℂ q) (ξ : DirichletCharacter ℂ m) (ε : ℤ) (n : ℕ) :
    ((changeLevel (Nat.dvd_lcm_left q m) χ)⁻¹ ^ 3 *
      changeLevel (Nat.dvd_lcm_right q m) ξ)
        ((ε * (n : ℤ) : ℤ) : ZMod (q.lcm m)) =
      ((star (χ (ε : ZMod q))) ^ 3 * ξ (ε : ZMod m)) *
        (((changeLevel (Nat.dvd_lcm_left q m) χ)⁻¹ ^ 3 *
          changeLevel (Nat.dvd_lcm_right q m) ξ) (n : ZMod (q.lcm m))) := by
  rw [raw_lifted_cubic_character_intCast, raw_cubic_character_signed_natCast,
    ← raw_lifted_cubic_character_natCast χ ξ n]

#print axioms raw_intCast_isUnit_iff_natAbs_coprime
#print axioms raw_natAbs_coprime_lcm_iff
#print axioms raw_changeLevel_intCast_of_coprime
#print axioms raw_lifted_cubic_character_intCast
#print axioms raw_lifted_cubic_character_natCast
#print axioms raw_lifted_cubic_character_zero_of_not_coprime
#print axioms raw_cubic_character_signed_natCast
#print axioms raw_lifted_cubic_character_signed_natCast

end EllipticFirstMoment
