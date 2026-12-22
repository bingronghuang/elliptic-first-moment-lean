import EllipticFirstMoment.ActualConductorFiber
import EllipticFirstMoment.ReciprocityDenominator

/-! # The final twisted character: conductor range and common coefficient support -/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped BigOperators Classical

/-- After the actual reciprocity twist and primitive reduction, all lost
coprimality zeros are supported on `c*g`. -/
theorem actual_twisted_removedPrimes_subset_cg
    {q c c₁ g k : ℕ} [NeZero q] [NeZero c] [NeZero g] [NeZero k]
    (hc : c = (2 ^ 7 * 3 ^ 7) * c₁) (hs : Squarefree c₁)
    (hprod : q * g = c * k ^ 2) (hq : q ∣ c * k ^ 2)
    (χ : DirichletCharacter ℂ q) (hτ : gaussSum χ ZMod.stdAddChar ≠ 0)
    (neg : Bool) (v m : ℕ) [NeZero m] (hm : 8 * m ∣ c * k ^ 2)
    (ξ : DirichletCharacter ℂ c) :
    removedConductorPrimes (denominatorTwistedCharacter hq χ neg v m hm ξ) ⊆
      (c * g).primeFactors := by
  intro p hpm
  have hpQ := (Finset.mem_sdiff.mp hpm).1
  have hp := Nat.prime_of_mem_primeFactors hpQ
  apply Nat.mem_primeFactors.mpr
  refine ⟨hp, ?_, Nat.mul_ne_zero (NeZero.ne c) (NeZero.ne g)⟩
  by_contra hpcg
  have hpg : ¬ p ∣ g := fun h => hpcg (dvd_mul_of_dvd_right h c)
  have hpqg : p ∣ q * g := by
    rw [hprod]
    exact Nat.dvd_of_mem_primeFactors hpQ
  have hpq : p ∣ q := (hp.dvd_mul.mp hpqg).resolve_right hpg
  have hf : ¬ p ∣ (denominatorTwistedCharacter hq χ neg v m hm ξ).conductor := by
    intro hpf
    exact (Finset.mem_sdiff.mp hpm).2
      (Nat.mem_primeFactors.mpr ⟨hp, hpf,
        (denominatorTwistedCharacter hq χ neg v m hm ξ).conductor_ne_zero⟩)
  have hfzero := Nat.factorization_eq_zero_of_not_dvd hf
  have he := actual_twisted_conductor_outside_cg hc hs hprod hq χ hτ neg v m hm ξ p hp hpcg
  have hpos := hp.factorization_pos_of_dvd (NeZero.ne q) hpq
  omega

/-- The precise common-coefficient identity for the final twisted character,
with the ambient prime set now proved to be `(c*g).primeFactors`. -/
theorem actual_twisted_common_coefficients
    {q c c₁ g k : ℕ} [NeZero q] [NeZero c] [NeZero g] [NeZero k]
    (hc : c = (2 ^ 7 * 3 ^ 7) * c₁) (hs : Squarefree c₁)
    (hprod : q * g = c * k ^ 2) (hq : q ∣ c * k ^ 2)
    (χ : DirichletCharacter ℂ q) (hτ : gaussSum χ ZMod.stdAddChar ≠ 0)
    (neg : Bool) (v m : ℕ) [NeZero m] (hm : 8 * m ∣ c * k ^ 2)
    (ξ : DirichletCharacter ℂ c) (s : Finset ℕ) (a : ℕ → ℂ) :
    let δ := denominatorTwistedCharacter hq χ neg v m hm ξ
    (∑ n ∈ s, a n * δ (n : ZMod (c * k ^ 2))) =
      ∑ t ∈ (c * g).primeFactors.powerset,
        (if t ⊆ removedConductorPrimes δ then (-1 : ℂ) ^ t.card else 0) *
          ∑ n ∈ s, (a n * divisibilityMask t n) *
            δ.primitiveCharacter (n : ZMod δ.conductor) := by
  dsimp only
  apply dirichletPolynomial_primitive_common_coefficients
  exact actual_twisted_removedPrimes_subset_cg hc hs hprod hq χ hτ neg v m hm ξ

theorem denominatorTwistedCharacter_conductor_le
    {q c k : ℕ} [NeZero c] [NeZero k] (hq : q ∣ c * k ^ 2)
    (χ : DirichletCharacter ℂ q) (neg : Bool) (v m : ℕ) [NeZero m]
    (hm : 8 * m ∣ c * k ^ 2) (ξ : DirichletCharacter ℂ c) :
    (denominatorTwistedCharacter hq χ neg v m hm ξ).conductor ≤ c * k ^ 2 :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne (c * k ^ 2)))
    (denominatorTwistedCharacter hq χ neg v m hm ξ).conductor_dvd_level

/-- The primitive-conductor range used for the joint large sieve. -/
theorem denominatorTwistedCharacter_conductor_le_dyadic
    {q c k : ℕ} [NeZero c] [NeZero k] (hq : q ∣ c * k ^ 2)
    (χ : DirichletCharacter ℂ q) (neg : Bool) (v m : ℕ) [NeZero m]
    (hm : 8 * m ∣ c * k ^ 2) (ξ : DirichletCharacter ℂ c)
    (K : ℕ) (hk : k ≤ 2 * K) :
    (denominatorTwistedCharacter hq χ neg v m hm ξ).conductor ≤ 4 * c * K ^ 2 := by
  calc
    _ ≤ c * k ^ 2 := denominatorTwistedCharacter_conductor_le hq χ neg v m hm ξ
    _ ≤ c * (2 * K) ^ 2 := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hk 2)
    _ = _ := by ring

#print axioms actual_twisted_removedPrimes_subset_cg
#print axioms actual_twisted_common_coefficients
#print axioms denominatorTwistedCharacter_conductor_le_dyadic

end EllipticFirstMoment
