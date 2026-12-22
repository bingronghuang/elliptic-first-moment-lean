import EllipticFirstMoment.DivisorGrowth
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! # Uniform counts for conductor ratios and common coefficient sequences

The constants in the small-power bound precede the integer, all characters,
and any finite family. Both the divisor pairs and the full powerset of
coprimality masks are counted.
-/

namespace EllipticFirstMoment

open scoped BigOperators

theorem primeFactors_powerset_card_le_divisors {n : ℕ} (hn : n ≠ 0) :
    n.primeFactors.powerset.card ≤ n.divisors.card := by
  rw [Finset.card_powerset, Nat.card_divisors hn]
  calc
    2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by simp
    _ ≤ _ := Finset.prod_le_prod fun p hp => by
      have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
        (Nat.dvd_of_mem_primeFactors hp)
      omega

/-- An exact integer bound for the number of ratio pairs and masks. -/
theorem conductor_ratio_masks_count_le {C n : ℕ} (hC : C ≠ 0) (hn : n ≠ 0) :
    ((C * ∏ p ∈ n.primeFactors, p).divisors.card) ^ 2 *
        n.primeFactors.powerset.card ≤ ((C * n).divisors.card) ^ 3 := by
  have hCn : C * n ≠ 0 := Nat.mul_ne_zero hC hn
  have ha : (C * ∏ p ∈ n.primeFactors, p).divisors.card ≤ (C * n).divisors.card :=
    Finset.card_le_card (Nat.divisors_subset_of_dvd hCn
      (Nat.mul_dvd_mul_left C (Nat.prod_primeFactors_dvd n)))
  have hb : n.primeFactors.powerset.card ≤ (C * n).divisors.card :=
    (primeFactors_powerset_card_le_divisors hn).trans
      (Finset.card_le_card (Nat.divisors_subset_of_dvd hCn (Nat.dvd_mul_left n C)))
  calc
    _ ≤ ((C * n).divisors.card) ^ 2 * (C * n).divisors.card :=
      Nat.mul_le_mul (Nat.pow_le_pow_left ha 2) hb
    _ = _ := by ring

/-- The fixed conductor-ratio constant may be arbitrary. In particular the
actual twist uses `C = 2^8 * 3^8`. -/
theorem conductor_ratio_masks_subpolynomial (C : ℕ) (hC : 0 < C)
    {η : ℝ} (hη : 0 < η) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 0 < n →
      ((((C * ∏ p ∈ n.primeFactors, p).divisors.card) ^ 2 *
        n.primeFactors.powerset.card : ℕ) : ℝ) ≤ A * (n : ℝ) ^ η := by
  obtain ⟨B, hB, hb⟩ := card_divisors_pow_subpolynomial 3 hη
  refine ⟨B * (C : ℝ) ^ η, mul_pos hB (Real.rpow_pos_of_pos (by exact_mod_cast hC) _), ?_⟩
  intro n hn
  have hcount := conductor_ratio_masks_count_le hC.ne' hn.ne'
  have hcast :
      ((((C * ∏ p ∈ n.primeFactors, p).divisors.card) ^ 2 *
        n.primeFactors.powerset.card : ℕ) : ℝ) ≤ ((C * n).divisors.card : ℝ) ^ 3 := by
    exact_mod_cast hcount
  calc
    _ ≤ ((C * n).divisors.card : ℝ) ^ 3 := hcast
    _ ≤ B * ((C * n : ℕ) : ℝ) ^ η := hb (C * n) (Nat.mul_pos hC hn)
    _ = _ := by
      rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg C) (Nat.cast_nonneg n)]
      ring

/-- Two powerset factors occur after Cauchy and summing the common
coefficient sequences. Both are retained in this bound. -/
theorem conductor_ratio_masks_square_count_le {C n : ℕ} (hC : C ≠ 0) (hn : n ≠ 0) :
    ((C * ∏ p ∈ n.primeFactors, p).divisors.card) ^ 2 *
        n.primeFactors.powerset.card ^ 2 ≤ ((C * n).divisors.card) ^ 4 := by
  have hCn : C * n ≠ 0 := Nat.mul_ne_zero hC hn
  have ha : (C * ∏ p ∈ n.primeFactors, p).divisors.card ≤ (C * n).divisors.card :=
    Finset.card_le_card (Nat.divisors_subset_of_dvd hCn
      (Nat.mul_dvd_mul_left C (Nat.prod_primeFactors_dvd n)))
  have hb : n.primeFactors.powerset.card ≤ (C * n).divisors.card :=
    (primeFactors_powerset_card_le_divisors hn).trans
      (Finset.card_le_card (Nat.divisors_subset_of_dvd hCn (Nat.dvd_mul_left n C)))
  calc
    _ ≤ ((C * n).divisors.card) ^ 2 * ((C * n).divisors.card) ^ 2 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left ha 2) (Nat.pow_le_pow_left hb 2)
    _ = _ := by ring

theorem conductor_ratio_masks_square_subpolynomial (C : ℕ) (hC : 0 < C)
    {η : ℝ} (hη : 0 < η) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 0 < n →
      ((((C * ∏ p ∈ n.primeFactors, p).divisors.card) ^ 2 *
        n.primeFactors.powerset.card ^ 2 : ℕ) : ℝ) ≤ A * (n : ℝ) ^ η := by
  obtain ⟨B, hB, hb⟩ := card_divisors_pow_subpolynomial 4 hη
  refine ⟨B * (C : ℝ) ^ η, mul_pos hB (Real.rpow_pos_of_pos (by exact_mod_cast hC) _), ?_⟩
  intro n hn
  have hcount := conductor_ratio_masks_square_count_le hC.ne' hn.ne'
  have hcast :
      ((((C * ∏ p ∈ n.primeFactors, p).divisors.card) ^ 2 *
        n.primeFactors.powerset.card ^ 2 : ℕ) : ℝ) ≤ ((C * n).divisors.card : ℝ) ^ 4 := by
    exact_mod_cast hcount
  calc
    _ ≤ ((C * n).divisors.card : ℝ) ^ 4 := hcast
    _ ≤ B * ((C * n : ℕ) : ℝ) ^ η := hb (C * n) (Nat.mul_pos hC hn)
    _ = _ := by
      rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg C) (Nat.cast_nonneg n)]
      ring

#print axioms primeFactors_powerset_card_le_divisors
#print axioms conductor_ratio_masks_subpolynomial
#print axioms conductor_ratio_masks_square_subpolynomial

end EllipticFirstMoment
