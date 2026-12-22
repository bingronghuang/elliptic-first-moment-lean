import EllipticFirstMoment.ReciprocityConductor

/-!
# Conductor comparison for the manuscript's actual reciprocity twists

The twist is the product of a character of the fixed extra period and the
explicit quadratic-reciprocity character. The tame conductor bound is proved
for these factors, not included as a hypothesis on the resulting twist.
-/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped BigOperators

theorem prime_not_dvd_small_period {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    ¬ p ∣ (2 ^ 7 * 3 ^ 7 : ℕ) := by
  intro hd
  rcases hp.dvd_mul.mp hd with h | h
  · have ht := hp.dvd_of_dvd_pow h
    have hle := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) ht
    omega
  · have ht := hp.dvd_of_dvd_pow h
    have hle := Nat.le_of_dvd (by decide : 0 < (3 : ℕ)) ht
    omega

theorem fixedPeriod_character_conductor_exponent_le_one (c₁ : ℕ)
    (hs : Squarefree c₁) (ξ : DirichletCharacter ℂ ((2 ^ 7 * 3 ^ 7) * c₁))
    (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) : ξ.conductor.factorization p ≤ 1 := by
  haveI : NeZero c₁ := ⟨hs.ne_zero⟩
  have hn : (2 ^ 7 * 3 ^ 7 : ℕ) ≠ 0 := by norm_num
  have he := (Nat.factorization_le_iff_dvd ξ.conductor_ne_zero
    (Nat.mul_ne_zero hn hs.ne_zero)).mpr ξ.conductor_dvd_level
  have he' := he p
  rw [Nat.factorization_mul hn hs.ne_zero, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (prime_not_dvd_small_period hp hp3), zero_add] at he'
  exact he'.trans (hs.natFactorization_le_one p)

noncomputable def signedReciprocityCharacter (neg : Bool) (v m : ℕ) [NeZero m] :
    DirichletCharacter ℂ (8 * m) :=
  if neg then negativeReciprocityCharacter v m else reciprocityCharacter v m

theorem signedReciprocityCharacter_conductor_dvd (neg : Bool) (v m : ℕ) [NeZero m] :
    (signedReciprocityCharacter neg v m).conductor ∣ 8 * ∏ p ∈ m.primeFactors, p := by
  cases neg
  · exact reciprocityCharacter_conductor_dvd v m
  · exact negativeReciprocityCharacter_conductor_dvd v m

theorem signedReciprocityCharacter_conductor_exponent_le_one
    (neg : Bool) (v m : ℕ) [NeZero m] (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (signedReciprocityCharacter neg v m).conductor.factorization p ≤ 1 := by
  have hs := Nat.squarefree_prod_primeFactors m
  have he := (Nat.factorization_le_iff_dvd
    (signedReciprocityCharacter neg v m).conductor_ne_zero
    (Nat.mul_ne_zero (by decide) hs.ne_zero)).mpr
      (signedReciprocityCharacter_conductor_dvd neg v m)
  have he' := he p
  rw [Nat.factorization_mul (by decide : (8 : ℕ) ≠ 0) hs.ne_zero, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (prime_not_dvd_eight hp hp2), zero_add] at he'
  exact he'.trans (hs.natFactorization_le_one p)

noncomputable def fixedReciprocityTwist {c Q : ℕ} (hc : c ∣ Q)
    (neg : Bool) (v m : ℕ) [NeZero m] (hm : 8 * m ∣ Q)
    (ξ : DirichletCharacter ℂ c) : DirichletCharacter ℂ Q :=
  changeLevel hc ξ * changeLevel hm (signedReciprocityCharacter neg v m)

/-- The actual combined extra twist is tame at every `p>3`. -/
theorem fixedReciprocityTwist_conductor_exponent_le_one
    {Q : ℕ} [NeZero Q] (c₁ : ℕ) (hs : Squarefree c₁)
    (hc : ((2 ^ 7 * 3 ^ 7) * c₁) ∣ Q)
    (neg : Bool) (v m : ℕ) [NeZero m] (hm : 8 * m ∣ Q)
    (ξ : DirichletCharacter ℂ ((2 ^ 7 * 3 ^ 7) * c₁))
    (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) :
    (fixedReciprocityTwist hc neg v m hm ξ).conductor.factorization p ≤ 1 := by
  apply conductor_twist_tame_exponent_le_one
  · rw [conductor_changeLevel]
    exact fixedPeriod_character_conductor_exponent_le_one c₁ hs ξ p hp hp3
  · rw [conductor_changeLevel]
    exact signedReciprocityCharacter_conductor_exponent_le_one neg v m p hp (by omega)

/-- With nonzero original Gauss sum, all modulus exponents at least two
away from 2 and 3 survive this concrete fixed and reciprocity twist exactly. -/
theorem actual_twisted_conductor_high_exponent
    {q Q : ℕ} [NeZero q] [NeZero Q] (hq : q ∣ Q)
    (χ : DirichletCharacter ℂ q) (hτ : gaussSum χ ZMod.stdAddChar ≠ 0)
    (c₁ : ℕ) (hs : Squarefree c₁) (hc : ((2 ^ 7 * 3 ^ 7) * c₁) ∣ Q)
    (neg : Bool) (v m : ℕ) [NeZero m] (hm : 8 * m ∣ Q)
    (ξ : DirichletCharacter ℂ ((2 ^ 7 * 3 ^ 7) * c₁))
    (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) (he : 2 ≤ q.factorization p) :
    (changeLevel hq χ * fixedReciprocityTwist hc neg v m hm ξ).conductor.factorization p =
      q.factorization p := by
  have hχ := conductor_factorization_eq_of_gaussSum_ne_zero χ hτ p hp he
  have hψ := fixedReciprocityTwist_conductor_exponent_le_one c₁ hs hc neg v m hm ξ p hp hp3
  have hhigh : 2 ≤ (changeLevel hq χ).conductor.factorization p := by
    simpa only [conductor_changeLevel, hχ] using he
  have heq := conductor_twist_preserves_high_exponent (changeLevel hq χ)
    (fixedReciprocityTwist hc neg v m hm ξ) p hhigh hψ
  simpa only [conductor_changeLevel, hχ] using heq

#print axioms fixedReciprocityTwist_conductor_exponent_le_one
#print axioms actual_twisted_conductor_high_exponent

end EllipticFirstMoment
