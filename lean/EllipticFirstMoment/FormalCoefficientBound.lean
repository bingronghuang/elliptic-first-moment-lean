import EllipticFirstMoment.PrimeCubicCoefficientBound
import EllipticFirstMoment.SmallPrimeCoefficientBound
import EllipticFirstMoment.HighPrimeModelDeletion
import EllipticFirstMoment.EulerProductPrimePowers
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The full formal coefficient system and its divisor bound

The local series at primes greater than three is the existing
`primeCubicSeries`. At two and three the actual `extendedLocalPowerSeries`
is mapped to the reals and rescaled by `sqrt(p)⁻¹`. As in the manuscript,
these two factors are set to one when `smallKappa = 0`.

The full formal Euler product is multiplicative. Prime-power extraction
and finite prime factorization prove its divisor bound from the proved
local estimates; the only upstream mathematical parameter is the named
good-reduction Hasse input at primes greater than three. The coefficient
system multiplied by `smallKappa` also satisfies the bound, but it is not
asserted to be multiplicative.

All integer pairs are allowed. This file does not identify their formal
coefficients with the coefficients of the corresponding minimal rational
elliptic curve. That identification requires the separate arithmetic
hypotheses and comparison theorems.

Development draft awaiting the coordinated Lean build.
-/

namespace EllipticFirstMoment

open scoped BigOperators

/-- Analytic normalization of the actual small-prime inverse series. -/
noncomputable def normalizedExtendedLocalSeries (p : ℕ) [NeZero p]
    (a b : ℤ) : PowerSeries ℝ :=
  PowerSeries.rescale (Real.sqrt p)⁻¹
    ((SmallPrime.extendedLocalPowerSeries p a b).map (Int.castRingHom ℝ))

theorem normalizedExtendedLocalSeries_coeff (p : ℕ) [NeZero p]
    (a b : ℤ) (n : ℕ) :
    (normalizedExtendedLocalSeries p a b).coeff n =
      (SmallPrime.extendedLocalCoefficient p a b n : ℝ) / (Real.sqrt p) ^ n := by
  rw [normalizedExtendedLocalSeries, PowerSeries.coeff_rescale, PowerSeries.coeff_map]
  change (Real.sqrt p)⁻¹ ^ n * (SmallPrime.extendedLocalCoefficient p a b n : ℝ) = _
  simp only [inv_pow, div_eq_mul_inv, mul_comm]

theorem normalizedExtendedLocalSeries_constantCoeff (p : ℕ) [NeZero p]
    (a b : ℤ) : (normalizedExtendedLocalSeries p a b).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, normalizedExtendedLocalSeries_coeff]
  simp [SmallPrime.extendedLocalCoefficient, SmallPrime.extendedLocalPowerSeries,
    PowerSeries.coeff_zero_eq_constantCoeff]

theorem normalizedExtendedLocalSeries_coeff_abs_le_succ {p : ℕ} [NeZero p]
    (hp : p = 2 ∨ p = 3) (a b : ℤ) (n : ℕ) :
    |(normalizedExtendedLocalSeries p a b).coeff n| ≤ (n : ℝ) + 1 := by
  rw [normalizedExtendedLocalSeries_coeff]
  exact SmallPrime.extendedLocalCoefficient_normalized_abs_le_succ hp a b n

private instance formalPrimeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- The manuscript's local convention, including the factors equal to
one at two and three when the small-prime primitivity mask vanishes. -/
noncomputable def formalLocalSeries (p : Nat.Primes) (a b : ℤ) : PowerSeries ℝ :=
  if p.val = 2 ∨ p.val = 3 then
    if SmallPrime.smallKappa a b = 1 then normalizedExtendedLocalSeries p.val a b else 1
  else primeCubicSeries p.val a b

theorem formalLocalSeries_constantCoeff (p : Nat.Primes) (a b : ℤ) :
    (formalLocalSeries p a b).constantCoeff = 1 := by
  unfold formalLocalSeries
  split_ifs
  · exact normalizedExtendedLocalSeries_constantCoeff p.val a b
  · simp
  · exact eulerRecurrenceSeries_constantCoeff _ _

/-- The exact local coefficients retain both the small-prime convention
and the already defined cubic coefficient system. -/
theorem formalLocalSeries_coeff (p : Nat.Primes) (a b : ℤ) (n : ℕ) :
    (formalLocalSeries p a b).coeff n =
      if p.val = 2 ∨ p.val = 3 then
        if SmallPrime.smallKappa a b = 1 then
          (SmallPrime.extendedLocalCoefficient p.val a b n : ℝ) /
            (Real.sqrt p.val) ^ n
        else if n = 0 then 1 else 0
      else primeCubicCoeff p.val a b n := by
  by_cases hp : p.val = 2 ∨ p.val = 3 <;>
    by_cases hκ : SmallPrime.smallKappa a b = 1 <;>
    simp [formalLocalSeries, hp, hκ, normalizedExtendedLocalSeries_coeff,
      primeCubicSeries_coeff, PowerSeries.coeff_one]

theorem formalLocalSeries_coeff_abs_le_succ (hH : PrimeCubicHasseInput)
    (p : Nat.Primes) (a b : ℤ) (n : ℕ) :
    |(formalLocalSeries p a b).coeff n| ≤ (n : ℝ) + 1 := by
  by_cases hp : p.val = 2 ∨ p.val = 3
  · by_cases hκ : SmallPrime.smallKappa a b = 1
    · simpa only [formalLocalSeries, if_pos hp, if_pos hκ] using
        normalizedExtendedLocalSeries_coeff_abs_le_succ hp a b n
    · rw [formalLocalSeries, if_pos hp, if_neg hκ, PowerSeries.coeff_one]
      split_ifs <;> simp <;> positivity
  · have hp3 : 3 < p.val := by
      have hp2 : 2 ≤ p.val := p.property.two_le
      omega
    simpa only [formalLocalSeries, if_neg hp, primeCubicSeries_coeff] using
      primeCubicCoeff_abs_le_succ hH hp3 a b n

/-- The complete, unmasked formal coefficient system on all integer
short models, defined as the actual formal Euler product over the primes. -/
noncomputable def formalCoefficientModel (a b : ℤ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.eulerProduct (fun p : Nat.Primes =>
    ArithmeticFunction.ofPowerSeries p.val (formalLocalSeries p a b))

theorem formalCoefficientModel_isMultiplicative (a b : ℤ) :
    (formalCoefficientModel a b).IsMultiplicative := by
  apply ArithmeticFunction.isMultiplicative_eulerProduct
  intro p
  exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow
    p.val p.property.isPrimePow (formalLocalSeries p a b)
      (formalLocalSeries_constantCoeff p a b)

theorem formalCoefficientModel_zero (a b : ℤ) : formalCoefficientModel a b 0 = 0 :=
  ArithmeticFunction.map_zero

theorem formalCoefficientModel_one (a b : ℤ) : formalCoefficientModel a b 1 = 1 :=
  (formalCoefficientModel_isMultiplicative a b).map_one

/-- Extraction from the genuine Euler product, using injective prime
labels and constant coefficients one. This includes exponent zero. -/
theorem formalCoefficientModel_apply_prime_pow (p : Nat.Primes)
    (a b : ℤ) (n : ℕ) :
    formalCoefficientModel a b (p.val ^ n) = (formalLocalSeries p a b).coeff n := by
  exact EulerProduct.eulerProduct_apply_prime_pow
    (fun q : Nat.Primes => q.val) (fun q => q.property)
    Nat.Primes.coe_nat_injective (fun q => formalLocalSeries q a b)
    (fun q => formalLocalSeries_constantCoeff q a b) p n

theorem formalCoefficientModel_abs_apply_prime_pow_le (hH : PrimeCubicHasseInput)
    (p : Nat.Primes) (a b : ℤ) (n : ℕ) :
    |formalCoefficientModel a b (p.val ^ n)| ≤ (n : ℝ) + 1 := by
  rw [formalCoefficientModel_apply_prime_pow]
  exact formalLocalSeries_coeff_abs_le_succ hH p a b n

/-- The finite prime factorization of the actual formal Euler product. -/
theorem formalCoefficientModel_factorization (a b : ℤ) {n : ℕ} (hn : n ≠ 0) :
    formalCoefficientModel a b n =
      ∏ p ∈ n.primeFactors, formalCoefficientModel a b (p ^ n.factorization p) := by
  simpa only [Finsupp.prod, Nat.support_factorization] using
    (formalCoefficientModel_isMultiplicative a b).multiplicative_factorization
      (formalCoefficientModel a b) hn

/-- The manuscript's full divisor bound. It holds for all integer models
and every natural index, with no primitivity or discriminant hypothesis. -/
theorem formalCoefficientModel_abs_le_divisors (hH : PrimeCubicHasseInput)
    (a b : ℤ) (n : ℕ) :
    |formalCoefficientModel a b n| ≤ (n.divisors.card : ℝ) := by
  by_cases hn : n = 0
  · subst n
    simp [formalCoefficientModel_zero]
  calc
    |formalCoefficientModel a b n| =
        ∏ p ∈ n.primeFactors, |formalCoefficientModel a b (p ^ n.factorization p)| := by
      rw [formalCoefficientModel_factorization a b hn, Finset.abs_prod]
    _ ≤ ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
      apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      intro p hp
      exact formalCoefficientModel_abs_apply_prime_pow_le hH
        ⟨p, Nat.prime_of_mem_primeFactors hp⟩ a b (n.factorization p)
    _ = (n.divisors.card : ℝ) := by
      rw [Nat.card_divisors hn]
      simp only [Nat.cast_prod, Nat.cast_add, Nat.cast_one]

/-- The coefficients used in the manuscript's polynomial means.
Multiplication here is scalar multiplication of each coefficient; no
multiplicativity assertion is made for this masked function. -/
noncomputable def formalCoefficient0 (a b : ℤ) (n : ℕ) : ℝ :=
  (SmallPrime.smallKappa a b : ℝ) * formalCoefficientModel a b n

theorem formalCoefficient0_one (a b : ℤ) :
    formalCoefficient0 a b 1 = (SmallPrime.smallKappa a b : ℝ) := by
  rw [formalCoefficient0, formalCoefficientModel_one, mul_one]

theorem formalCoefficient0_eq_zero_of_smallKappa_zero (a b : ℤ)
    (hκ : SmallPrime.smallKappa a b = 0) (n : ℕ) :
    formalCoefficient0 a b n = 0 := by
  simp [formalCoefficient0, hκ]

theorem formalCoefficient0_abs_le_divisors (hH : PrimeCubicHasseInput)
    (a b : ℤ) (n : ℕ) :
    |formalCoefficient0 a b n| ≤ (n.divisors.card : ℝ) := by
  by_cases hprim : SmallPrime.PrimitiveAt 2 a b ∧ SmallPrime.PrimitiveAt 3 a b
  · simpa only [formalCoefficient0, SmallPrime.smallKappa, if_pos hprim,
      Int.cast_one, one_mul] using formalCoefficientModel_abs_le_divisors hH a b n
  · simp [formalCoefficient0, SmallPrime.smallKappa, hprim]

#print axioms normalizedExtendedLocalSeries
#print axioms normalizedExtendedLocalSeries_coeff
#print axioms normalizedExtendedLocalSeries_constantCoeff
#print axioms normalizedExtendedLocalSeries_coeff_abs_le_succ
#print axioms formalLocalSeries
#print axioms formalLocalSeries_constantCoeff
#print axioms formalLocalSeries_coeff
#print axioms formalLocalSeries_coeff_abs_le_succ
#print axioms formalCoefficientModel
#print axioms formalCoefficientModel_isMultiplicative
#print axioms formalCoefficientModel_zero
#print axioms formalCoefficientModel_one
#print axioms formalCoefficientModel_apply_prime_pow
#print axioms formalCoefficientModel_abs_apply_prime_pow_le
#print axioms formalCoefficientModel_factorization
#print axioms formalCoefficientModel_abs_le_divisors
#print axioms formalCoefficient0
#print axioms formalCoefficient0_one
#print axioms formalCoefficient0_eq_zero_of_smallKappa_zero
#print axioms formalCoefficient0_abs_le_divisors

end EllipticFirstMoment
