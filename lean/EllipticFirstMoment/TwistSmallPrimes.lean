import EllipticFirstMoment.TwistedConductor

/-! # Uniform bounds at the two small primes for the actual extra twist -/

namespace EllipticFirstMoment

open DirichletCharacter

theorem fixedPeriod_character_conductor_small_exponent (c₁ : ℕ)
    (hs : Squarefree c₁) (ξ : DirichletCharacter ℂ ((2 ^ 7 * 3 ^ 7) * c₁))
    (p : ℕ) (hp : p = 2 ∨ p = 3) : ξ.conductor.factorization p ≤ 8 := by
  haveI : NeZero c₁ := ⟨hs.ne_zero⟩
  have hn : (2 ^ 7 * 3 ^ 7 : ℕ) ≠ 0 := by norm_num
  have hperiod : (2 ^ 7 * 3 ^ 7 : ℕ).factorization p = 7 := by
    rw [Nat.factorization_mul (by decide : (2 : ℕ) ^ 7 ≠ 0)
      (by decide : (3 : ℕ) ^ 7 ≠ 0), Finsupp.add_apply,
      Nat.factorization_pow, Nat.factorization_pow,
      Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
      Nat.prime_two.factorization, Nat.prime_three.factorization,
      Finsupp.single_apply, Finsupp.single_apply]
    rcases hp with rfl | rfl <;> norm_num
  have he := (Nat.factorization_le_iff_dvd ξ.conductor_ne_zero
    (Nat.mul_ne_zero hn hs.ne_zero)).mpr ξ.conductor_dvd_level
  have he' := he p
  rw [Nat.factorization_mul hn hs.ne_zero, Finsupp.add_apply, hperiod] at he'
  have hle := hs.natFactorization_le_one p
  omega

theorem signedReciprocityCharacter_conductor_small_exponent
    (neg : Bool) (v m : ℕ) [NeZero m] (p : ℕ) (hp : p = 2 ∨ p = 3) :
    (signedReciprocityCharacter neg v m).conductor.factorization p ≤ 4 := by
  have hs := Nat.squarefree_prod_primeFactors m
  have h8 : (8 : ℕ).factorization p ≤ 3 := by
    rw [show (8 : ℕ) = 2 ^ 3 by decide, Nat.factorization_pow,
      Finsupp.smul_apply, smul_eq_mul, Nat.prime_two.factorization, Finsupp.single_apply]
    rcases hp with rfl | rfl <;> norm_num
  have he := (Nat.factorization_le_iff_dvd
    (signedReciprocityCharacter neg v m).conductor_ne_zero
    (Nat.mul_ne_zero (by decide) hs.ne_zero)).mpr
      (signedReciprocityCharacter_conductor_dvd neg v m)
  have he' := he p
  rw [Nat.factorization_mul (by decide : (8 : ℕ) ≠ 0) hs.ne_zero, Finsupp.add_apply] at he'
  have hle := hs.natFactorization_le_one p
  omega

/-- A fixed bound at 2 and 3, independent of the integer whose Jacobi
symbol is being reciprocated. The bound 8 allows squarefree `c₁` to contain
2 or 3, so it also covers the manuscript's narrower coprimality condition. -/
theorem fixedReciprocityTwist_conductor_small_exponent
    {Q : ℕ} [NeZero Q] (c₁ : ℕ) (hs : Squarefree c₁)
    (hc : ((2 ^ 7 * 3 ^ 7) * c₁) ∣ Q)
    (neg : Bool) (v m : ℕ) [NeZero m] (hm : 8 * m ∣ Q)
    (ξ : DirichletCharacter ℂ ((2 ^ 7 * 3 ^ 7) * c₁))
    (p : ℕ) (hp : p = 2 ∨ p = 3) :
    (fixedReciprocityTwist hc neg v m hm ξ).conductor.factorization p ≤ 8 := by
  have h₁ := fixedPeriod_character_conductor_small_exponent c₁ hs ξ p hp
  have h₂ := signedReciprocityCharacter_conductor_small_exponent neg v m p hp
  have he := conductor_twist_factorization_le (changeLevel hc ξ)
    (changeLevel hm (signedReciprocityCharacter neg v m)) p
  simp only [conductor_changeLevel] at he
  change (changeLevel hc ξ * changeLevel hm (signedReciprocityCharacter neg v m)).conductor.factorization p ≤ 8
  omega

#print axioms fixedReciprocityTwist_conductor_small_exponent

end EllipticFirstMoment
