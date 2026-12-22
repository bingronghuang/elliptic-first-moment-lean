import EllipticFirstMoment.PrimitiveCharacterZeros

/-!
# Common coefficient sequences and the support of removed coprimality zeros
-/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped BigOperators Classical

variable {q : ℕ} [NeZero q]

/-- If the removed primes lie in a fixed finite set, every character sum
uses the same family `a n * divisibilityMask t n`, indexed by its powerset.
Only the outer subset selector and the primitive character depend on χ. -/
theorem dirichletPolynomial_primitive_common_coefficients (χ : DirichletCharacter ℂ q)
    (T : Finset ℕ) (hT : removedConductorPrimes χ ⊆ T)
    (s : Finset ℕ) (a : ℕ → ℂ) :
    (∑ n ∈ s, a n * χ (n : ZMod q)) =
      ∑ t ∈ T.powerset,
        (if t ⊆ removedConductorPrimes χ then (-1 : ℂ) ^ t.card else 0) *
          ∑ n ∈ s, (a n * divisibilityMask t n) *
            χ.primitiveCharacter (n : ZMod χ.conductor) := by
  rw [dirichletPolynomial_primitive_subset_expansion]
  have he : T.powerset.filter (fun t => t ⊆ removedConductorPrimes χ) =
      (removedConductorPrimes χ).powerset := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨h.trans hT, h⟩⟩
  symm
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter, he]

/-- For a nonzero Gauss sum, every prime present in the level and absent
from the primitive conductor occurs in the level to exponent exactly one. -/
theorem removedConductorPrimes_factorization_eq_one (χ : DirichletCharacter ℂ q)
    (hτ : gaussSum χ ZMod.stdAddChar ≠ 0) {p : ℕ}
    (hpm : p ∈ removedConductorPrimes χ) : q.factorization p = 1 := by
  have hpq := (Finset.mem_sdiff.mp hpm).1
  have hp := Nat.prime_of_mem_primeFactors hpq
  have hpf : ¬ p ∣ χ.conductor := by
    intro hpf
    exact (Finset.mem_sdiff.mp hpm).2
      (Nat.mem_primeFactors.mpr ⟨hp, hpf, χ.conductor_ne_zero⟩)
  have hf : χ.conductor.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hpf
  have hlo := hp.factorization_pos_of_dvd (NeZero.ne q) (Nat.dvd_of_mem_primeFactors hpq)
  by_contra he
  have hhi : 2 ≤ q.factorization p := by omega
  have heq := conductor_factorization_eq_of_gaussSum_ne_zero χ hτ p hp hhi
  omega

/-- For the actual denominator relation `q g = c k²`, every coprimality zero
lost from χ with nonzero Gauss sum is supported on `c g`. -/
theorem removedConductorPrimes_subset_cg (c g k : ℕ)
    [NeZero c] [NeZero g] [NeZero k]
    (hq : q * g = c * k ^ 2) (χ : DirichletCharacter ℂ q)
    (hτ : gaussSum χ ZMod.stdAddChar ≠ 0) :
    removedConductorPrimes χ ⊆ (c * g).primeFactors := by
  intro p hpm
  have hpq := (Finset.mem_sdiff.mp hpm).1
  have hp := Nat.prime_of_mem_primeFactors hpq
  apply Nat.mem_primeFactors.mpr
  refine ⟨hp, ?_, Nat.mul_ne_zero (NeZero.ne c) (NeZero.ne g)⟩
  by_contra hpcg
  have hpc : ¬ p ∣ c := fun hpc => hpcg (dvd_mul_of_dvd_left hpc g)
  have hpg : ¬ p ∣ g := fun hpg => hpcg (dvd_mul_of_dvd_right hpg c)
  have he := congrArg (fun v : ℕ => v.factorization p) hq
  simp only [Nat.factorization_mul (NeZero.ne q) (NeZero.ne g),
    Nat.factorization_mul (NeZero.ne c) (pow_ne_zero 2 (NeZero.ne k)),
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_eq_zero_of_not_dvd hpc,
    Nat.factorization_eq_zero_of_not_dvd hpg,
    removedConductorPrimes_factorization_eq_one χ hτ hpm] at he
  omega

#print axioms dirichletPolynomial_primitive_common_coefficients
#print axioms removedConductorPrimes_subset_cg

end EllipticFirstMoment
