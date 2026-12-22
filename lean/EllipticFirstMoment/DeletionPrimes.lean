import EllipticFirstMoment.DeletedAFE
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Deletion at the actual prime factors of a scaling integer

This module instantiates the finite Euler-deletion construction at
`v.primeFactors`, proves support in `rad(v)^2`, and derives `d ≤ v^2`.
The coprimality condition with 6 supplies the deleted-prime range needed
for strict positivity. No property of a chosen prime set is assumed.
-/

namespace EllipticFirstMoment.EulerDeletion

open Finset

abbrev DeletionPrime (v : ℕ) := ↥v.primeFactors

def primeLabel (v : ℕ) (p : DeletionPrime v) : ℕ := p.val

def radical (v : ℕ) : ℕ := ∏ p ∈ v.primeFactors, p

theorem primeLabel_prime (v : ℕ) (p : DeletionPrime v) : (primeLabel v p).Prime :=
  Nat.prime_of_mem_primeFactors p.property

theorem primeLabel_pos (v : ℕ) (p : DeletionPrime v) : 0 < primeLabel v p :=
  (primeLabel_prime v p).pos

theorem primeLabel_dvd (v : ℕ) (p : DeletionPrime v) : primeLabel v p ∣ v :=
  Nat.dvd_of_mem_primeFactors p.property

theorem radical_pos (v : ℕ) : 0 < radical v := by
  exact Finset.prod_pos (fun p hp => Nat.pos_of_mem_primeFactors hp)

theorem radical_dvd (v : ℕ) : radical v ∣ v := Nat.prod_primeFactors_dvd v

theorem radical_sq_dvd_sq (v : ℕ) : radical v ^ 2 ∣ v ^ 2 :=
  pow_dvd_pow_of_dvd (radical_dvd v) 2

theorem primeLabels_squareProduct (v : ℕ) :
    (∏ p : DeletionPrime v, (primeLabel v p) ^ 2) = radical v ^ 2 := by
  change (∏ p : ↥v.primeFactors, p.val ^ 2) = (∏ p ∈ v.primeFactors, p) ^ 2
  rw [Finset.prod_coe_sort v.primeFactors (fun n : ℕ => n ^ 2), Finset.prod_pow]

theorem primeLabel_four_lt {v : ℕ} (hv6 : v.Coprime 6) (p : DeletionPrime v) :
    4 < primeLabel v p := by
  have hprime := primeLabel_prime v p
  have hpc : (primeLabel v p).Coprime 6 := hv6.coprime_dvd_left (primeLabel_dvd v p)
  have h2 : primeLabel v p ≠ 2 := by
    intro h
    rw [h] at hpc
    exact (by decide : ¬Nat.Coprime 2 6) hpc
  have h3 : primeLabel v p ≠ 3 := by
    intro h
    rw [h] at hpc
    exact (by decide : ¬Nat.Coprime 3 6) hpc
  have h4 : primeLabel v p ≠ 4 := by
    intro h
    rw [h] at hprime
    exact (by decide : ¬Nat.Prime 4) hprime
  have hge := hprime.two_le
  omega

theorem primeDeletionCenter_pos {v : ℕ} (hv6 : v.Coprime 6)
    (a : DeletionPrime v → ℝ) (g : DeletionPrime v → Bool)
    (ha : ∀ p, |a p| ≤ 2) : 0 < deletionCenter (primeLabel v) a g :=
  deletionCenter_pos (primeLabel v) a g (primeLabel_four_lt hv6) ha

/-- The coefficients vanish outside the manuscript's exact divisor support. -/
theorem primeDeletionCoeff_zero_unless_dvd (v : ℕ)
    (a : DeletionPrime v → ℝ) (g : DeletionPrime v → Bool) {d : ℕ}
    (hd : ¬ d ∣ radical v ^ 2) : deletionCoeff (primeLabel v) a g d = 0 := by
  apply aggregate_eq_zero_of_not_mem
  intro hmem
  have h := (Nat.mem_divisors.mp
    (deletionIndices_subset_divisors (primeLabel v) (primeLabel_pos v) hmem)).1
  rw [primeLabels_squareProduct] at h
  exact hd h

theorem primeDeletionIndex_le {v d : ℕ} (hv : 0 < v)
    (hd : d ∈ (radical v ^ 2).divisors) : d ≤ v ^ 2 := by
  apply Nat.le_of_dvd (pow_pos hv 2)
  exact (Nat.mem_divisors.mp hd).1.trans (radical_sq_dvd_sq v)

theorem primeDeletionMajorant_sum (v : ℕ) :
    (∑ d ∈ (radical v ^ 2).divisors,
      deletionMajorant (primeLabel v) d / Real.sqrt d) =
      ∏ p : DeletionPrime v,
        (1 + 2 / Real.sqrt (primeLabel v p) + 1 / (primeLabel v p : ℝ)) := by
  simpa only [primeLabels_squareProduct] using
    deletionMajorant_sum_divisors (primeLabel v) (primeLabel_pos v)

theorem primeDeletionCoeff_weighted_abs_sum_le (v : ℕ)
    (a : DeletionPrime v → ℝ) (g : DeletionPrime v → Bool)
    (ha : ∀ p, |a p| ≤ 2) :
    (∑ d ∈ (radical v ^ 2).divisors,
      |deletionCoeff (primeLabel v) a g d| / Real.sqrt d) ≤
      ∏ p : DeletionPrime v,
        (1 + 2 / Real.sqrt (primeLabel v p) + 1 / (primeLabel v p : ℝ)) := by
  simpa only [primeLabels_squareProduct] using
    deletionCoeff_weighted_abs_sum_divisors_le (primeLabel v) a g (primeLabel_pos v) ha

theorem prime_deleted_AFE (v : ℕ)
    (a : DeletionPrime v → ℝ) (g : DeletionPrime v → Bool)
    {N ε L U : ℝ} {S : ℝ → ℝ} (hU : 0 < U) (hbase : BaseAFE N ε L S) :
    deletionCenter (primeLabel v) a g * L =
      (∑ d ∈ (radical v ^ 2).divisors,
        (deletionCoeff (primeLabel v) a g d / Real.sqrt d) * S (U / d)) +
      ε * (∑ d ∈ (radical v ^ 2).divisors,
        (deletionCoeff (primeLabel v) a g d / Real.sqrt d) * S (N * d / U)) := by
  simpa only [primeLabels_squareProduct] using
    deleted_AFE_divisors (primeLabel v) a g (primeLabel_pos v) hU hbase

/-- The actual `rad(v)^2` support yields the `v^(-10)` length bound. -/
theorem prime_deleted_dual_length_bound {v d : ℕ} (hv : 0 < v)
    (hd : d ∈ (radical v ^ 2).divisors) {N X U : ℝ}
    (hX : 0 ≤ X) (hU : 0 < U) (hN : N ≤ X / (v : ℝ) ^ 12) :
    N * d / U ≤ X / (U * (v : ℝ) ^ 10) := by
  apply deleted_dual_length_bound hX hU (by exact_mod_cast hv) (Nat.cast_nonneg d) hN
  exact_mod_cast primeDeletionIndex_le hv hd

#print axioms primeLabel_prime
#print axioms primeLabel_pos
#print axioms primeLabel_dvd
#print axioms radical_pos
#print axioms radical_dvd
#print axioms radical_sq_dvd_sq
#print axioms primeLabels_squareProduct
#print axioms primeLabel_four_lt
#print axioms primeDeletionCenter_pos
#print axioms primeDeletionCoeff_zero_unless_dvd
#print axioms primeDeletionIndex_le
#print axioms primeDeletionMajorant_sum
#print axioms primeDeletionCoeff_weighted_abs_sum_le
#print axioms prime_deleted_AFE
#print axioms prime_deleted_dual_length_bound

end EllipticFirstMoment.EulerDeletion
