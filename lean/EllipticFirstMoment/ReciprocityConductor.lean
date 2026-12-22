import EllipticFirstMoment.ReciprocityCharacter

/-! # Conductor bounds for the actual reciprocity character -/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped BigOperators

theorem reciprocityCharacter_conductor_dvd (v m : ℕ) [NeZero m] :
    (reciprocityCharacter v m).conductor ∣ 8 * ∏ p ∈ m.primeFactors, p := by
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
  have hC : C.conductor ∣ ∏ p ∈ m.primeFactors, p := by
    rw [conductor_changeLevel]
    exact jacobiChar_conductor_dvd_radical m
  have hAB : (A * B).conductor ∣ 8 :=
    (conductor_mul_dvd_lcm_conductor A B).trans (Nat.lcm_dvd hA hB)
  change (A * B * C).conductor ∣ _
  apply (conductor_mul_dvd_lcm_conductor (A * B) C).trans
  exact Nat.lcm_dvd (hAB.trans (Nat.dvd_mul_right _ _))
    (hC.trans (Nat.dvd_mul_left _ _))

theorem prime_not_dvd_eight {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ p ∣ 8 := by
  intro he
  have hpow : p ∣ (2 : ℕ) ^ 3 := by simpa using he
  have ht := hp.dvd_of_dvd_pow hpow
  rcases (Nat.dvd_prime Nat.prime_two).mp ht with h | h
  · exact hp.ne_one h
  · exact hp2 h

/-- Away from two, the exact reciprocity character has conductor exponent
at most one, without assuming that the odd displayed modulus is squarefree. -/
theorem reciprocityCharacter_conductor_exponent_le_one (v m : ℕ) [NeZero m]
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (reciprocityCharacter v m).conductor.factorization p ≤ 1 := by
  have hs := Nat.squarefree_prod_primeFactors m
  have he := (Nat.factorization_le_iff_dvd
    (reciprocityCharacter v m).conductor_ne_zero (Nat.mul_ne_zero (by decide) hs.ne_zero)).mpr
      (reciprocityCharacter_conductor_dvd v m)
  have he' := he p
  rw [Nat.factorization_mul (by decide : (8 : ℕ) ≠ 0) hs.ne_zero, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (prime_not_dvd_eight hp hp2), zero_add] at he'
  exact he'.trans (hs.natFactorization_le_one p)

noncomputable def negativeReciprocityCharacter (v m : ℕ) [NeZero m] :
    DirichletCharacter ℂ (8 * m) :=
  changeLevel ((show 4 ∣ 8 by decide).trans (Nat.dvd_mul_right 8 m)) complexModFourChar *
    reciprocityCharacter v m

theorem negativeReciprocityCharacter_apply (v m r : ℕ) [NeZero m]
    (hm : Odd m) (hr : Odd r) (hc : r.Coprime (8 * m)) :
    negativeReciprocityCharacter v m (r : ZMod (8 * m)) =
      (jacobiSym (-((2 ^ v * m : ℕ) : ℤ)) r : ℂ) := by
  have hu := (ZMod.isUnit_iff_coprime r (8 * m)).mpr hc
  rw [negativeReciprocityCharacter, MulChar.mul_apply,
    changeLevel_apply_castHom_of_isUnit _ _ _ hu, map_natCast,
    reciprocityCharacter_apply v m r hm hr hc, jacobiSym.neg _ hr, Int.cast_mul]
  rfl

theorem negativeReciprocityCharacter_conductor_dvd (v m : ℕ) [NeZero m] :
    (negativeReciprocityCharacter v m).conductor ∣ 8 * ∏ p ∈ m.primeFactors, p := by
  apply (conductor_mul_dvd_lcm_conductor _ _).trans
  apply Nat.lcm_dvd
  · rw [conductor_changeLevel]
    exact complexModFourChar.conductor_dvd_level.trans
      ((show 4 ∣ 8 by decide).trans (Nat.dvd_mul_right _ _))
  · exact reciprocityCharacter_conductor_dvd v m

#print axioms reciprocityCharacter_conductor_dvd
#print axioms reciprocityCharacter_conductor_exponent_le_one
#print axioms negativeReciprocityCharacter_apply

end EllipticFirstMoment
