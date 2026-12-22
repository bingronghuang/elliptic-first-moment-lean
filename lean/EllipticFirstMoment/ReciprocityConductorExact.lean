import EllipticFirstMoment.JacobiConductorExact
import EllipticFirstMoment.TwistedConductor

/-!
# Quadraticity and exact odd-prime conductors of the reciprocity character

The factors at moduli four and eight have conductor supported at two.
Consequently they do not change an odd-prime conductor exponent. All
characters here are the actual characters used in `fixedReciprocityTwist`.
-/

namespace EllipticFirstMoment

open DirichletCharacter

theorem complexModFourChar_sq_eq_one : complexModFourChar ^ 2 = 1 :=
  (ZMod.isQuadratic_χ₄.comp (Int.castRingHom ℂ)).sq_eq_one

theorem complexModEightChar_sq_eq_one : complexModEightChar ^ 2 = 1 :=
  (ZMod.isQuadratic_χ₈.comp (Int.castRingHom ℂ)).sq_eq_one

private theorem changeLevel_sq_eq_one {d q : ℕ} (hd : d ∣ q)
    (χ : DirichletCharacter ℂ d) (hχ : χ ^ 2 = 1) :
    (changeLevel hd χ) ^ 2 = 1 := by
  rw [← map_pow, hχ, map_one]

private theorem pow_sq_eq_one_of_sq_eq_one {G : Type*} [CommMonoid G]
    (x : G) (hx : x ^ 2 = 1) (k : ℕ) : (x ^ k) ^ 2 = 1 := by
  rw [← pow_mul, Nat.mul_comm k 2, pow_mul, hx, one_pow]

/-- The actual positive reciprocity character is quadratic, including on
moduli that are not squarefree. -/
theorem reciprocityCharacter_sq_eq_one (v m : ℕ) [NeZero m] :
    reciprocityCharacter v m ^ 2 = 1 := by
  let A : DirichletCharacter ℂ (8 * m) :=
    changeLevel (Nat.dvd_mul_right 8 m) complexModEightChar
  let B : DirichletCharacter ℂ (8 * m) :=
    changeLevel ((show 4 ∣ 8 by decide).trans (Nat.dvd_mul_right 8 m))
      complexModFourChar
  let C : DirichletCharacter ℂ (8 * m) :=
    changeLevel (Nat.dvd_mul_left m 8) (jacobiChar m)
  have hA : A ^ 2 = 1 :=
    changeLevel_sq_eq_one _ _ complexModEightChar_sq_eq_one
  have hB : B ^ 2 = 1 :=
    changeLevel_sq_eq_one _ _ complexModFourChar_sq_eq_one
  have hC : C ^ 2 = 1 :=
    changeLevel_sq_eq_one _ _ (jacobiChar_isQuadratic m).sq_eq_one
  change (A ^ v * B ^ (m / 2) * C) ^ 2 = 1
  rw [mul_pow, mul_pow, pow_sq_eq_one_of_sq_eq_one A hA v,
    pow_sq_eq_one_of_sq_eq_one B hB (m / 2), hC, one_mul, one_mul]

theorem negativeReciprocityCharacter_sq_eq_one (v m : ℕ) [NeZero m] :
    negativeReciprocityCharacter v m ^ 2 = 1 := by
  rw [negativeReciprocityCharacter, mul_pow, reciprocityCharacter_sq_eq_one, mul_one]
  exact changeLevel_sq_eq_one _ _ complexModFourChar_sq_eq_one

/-- The sign in quadratic reciprocity preserves the square-one identity
in the full character group, whose identity vanishes at nonunits. -/
theorem signedReciprocityCharacter_sq_eq_one (neg : Bool) (v m : ℕ) [NeZero m] :
    signedReciprocityCharacter neg v m ^ 2 = 1 := by
  cases neg
  · exact reciprocityCharacter_sq_eq_one v m
  · exact negativeReciprocityCharacter_sq_eq_one v m

/-- A twist whose conductor has exponent zero preserves the original
conductor exponent, also when that exponent is zero. -/
theorem conductor_twist_factorization_eq_of_eq_zero {q : ℕ} [NeZero q]
    (χ ψ : DirichletCharacter ℂ q) (p : ℕ) (hψ : ψ.conductor.factorization p = 0) :
    (χ * ψ).conductor.factorization p = χ.conductor.factorization p := by
  have h₁ := conductor_twist_factorization_le χ ψ p
  have h₂ := conductor_factorization_le_twist χ ψ p
  omega

theorem reciprocityCharacter_conductor_factorization_eq_mod_two
    (v m p : ℕ) [NeZero m] (hp : p.Prime) (hp2 : p ≠ 2) :
    (reciprocityCharacter v m).conductor.factorization p = m.factorization p % 2 := by
  let A : DirichletCharacter ℂ (8 * m) :=
    (changeLevel (Nat.dvd_mul_right 8 m) complexModEightChar) ^ v
  let B : DirichletCharacter ℂ (8 * m) :=
    (changeLevel ((show 4 ∣ 8 by decide).trans (Nat.dvd_mul_right 8 m)) complexModFourChar) ^
      (m / 2)
  let C : DirichletCharacter ℂ (8 * m) :=
    changeLevel (Nat.dvd_mul_left m 8) (jacobiChar m)
  have hA : A.conductor ∣ 8 := by
    apply (conductor_pow_dvd _ v).trans
    rw [conductor_changeLevel]
    exact complexModEightChar.conductor_dvd_level
  have hB : B.conductor ∣ 8 := by
    apply (conductor_pow_dvd _ (m / 2)).trans
    rw [conductor_changeLevel]
    exact complexModFourChar.conductor_dvd_level.trans (by decide : 4 ∣ 8)
  have hAB : (A * B).conductor ∣ 8 :=
    (conductor_mul_dvd_lcm_conductor A B).trans (Nat.lcm_dvd hA hB)
  have hsmall : (A * B).conductor.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd
      (fun h ↦ prime_not_dvd_eight hp hp2 (h.trans hAB))
  have he : ((A * B) * C).conductor.factorization p = C.conductor.factorization p := by
    rw [mul_comm (A * B) C]
    exact conductor_twist_factorization_eq_of_eq_zero C (A * B) p hsmall
  change ((A * B) * C).conductor.factorization p = _
  rw [he]
  change (changeLevel (Nat.dvd_mul_left m 8) (jacobiChar m)).conductor.factorization p = _
  rw [conductor_changeLevel, jacobiChar_conductor_factorization_eq_mod_two m p hp hp2]

theorem negativeReciprocityCharacter_conductor_factorization_eq_mod_two
    (v m p : ℕ) [NeZero m] (hp : p.Prime) (hp2 : p ≠ 2) :
    (negativeReciprocityCharacter v m).conductor.factorization p =
      m.factorization p % 2 := by
  let B : DirichletCharacter ℂ (8 * m) :=
    changeLevel ((show 4 ∣ 8 by decide).trans (Nat.dvd_mul_right 8 m)) complexModFourChar
  have hB : B.conductor ∣ 8 := by
    dsimp only [B]
    rw [conductor_changeLevel]
    exact complexModFourChar.conductor_dvd_level.trans (by decide : 4 ∣ 8)
  have hsmall : B.conductor.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd
      (fun h ↦ prime_not_dvd_eight hp hp2 (h.trans hB))
  change (B * reciprocityCharacter v m).conductor.factorization p = _
  rw [mul_comm B (reciprocityCharacter v m),
    conductor_twist_factorization_eq_of_eq_zero _ B p hsmall,
    reciprocityCharacter_conductor_factorization_eq_mod_two v m p hp hp2]

/-- The exact odd-prime formula for the signed character used in the
manuscript's principal-character fibers. -/
theorem signedReciprocityCharacter_conductor_factorization_eq_mod_two
    (neg : Bool) (v m p : ℕ) [NeZero m] (hp : p.Prime) (hp2 : p ≠ 2) :
    (signedReciprocityCharacter neg v m).conductor.factorization p =
      m.factorization p % 2 := by
  cases neg
  · exact reciprocityCharacter_conductor_factorization_eq_mod_two v m p hp hp2
  · exact negativeReciprocityCharacter_conductor_factorization_eq_mod_two v m p hp hp2

#print axioms complexModFourChar_sq_eq_one
#print axioms complexModEightChar_sq_eq_one
#print axioms reciprocityCharacter_sq_eq_one
#print axioms negativeReciprocityCharacter_sq_eq_one
#print axioms signedReciprocityCharacter_sq_eq_one
#print axioms conductor_twist_factorization_eq_of_eq_zero
#print axioms reciprocityCharacter_conductor_factorization_eq_mod_two
#print axioms negativeReciprocityCharacter_conductor_factorization_eq_mod_two
#print axioms signedReciprocityCharacter_conductor_factorization_eq_mod_two

end EllipticFirstMoment
