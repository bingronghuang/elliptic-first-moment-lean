import EllipticFirstMoment.HeadRowSeries
import EllipticFirstMoment.HeadPowerfulSeries

set_option autoImplicit false

/-!
# Summing the two terms of the actual row bound over complete heads

The inverse square-base term has the proved tail saving for delta<1/6.
The inverse lattice-width term uses the proved subpolynomial head sum.
The square-base divisor count is absorbed using actual divisibility.
Source awaiting independent review and root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

theorem squarePrimeBase_dvd {n : ℕ} (hn : 0 < n) : squarePrimeBase n ∣ n := by
  apply (Nat.factorization_le_iff_dvd (squarePrimeBase_pos n).ne' hn.ne').mp
  intro p
  rw [squarePrimeBase_factorization]
  split_ifs <;> omega

theorem squarePrimeBase_powerfulPart_dvd {n : ℕ} (hn : 0 < n) :
    squarePrimeBase (powerfulPart n) ∣ n :=
  (squarePrimeBase_dvd (powerfulPart_pos n)).trans (primeFactorPart_dvd _ n)

theorem squarePrimeBase_powerfulPart_divisor_card_le {n : ℕ} (hn : 0 < n) :
    (squarePrimeBase (powerfulPart n)).divisors.card ≤ n.divisors.card :=
  Finset.card_le_card (Nat.divisors_subset_of_dvd hn.ne'
    (squarePrimeBase_powerfulPart_dvd hn))

theorem head_row_weight_tail_bound (k : ℕ) {δ η : ℝ}
    (hδ : 0 ≤ δ) (hδmax : δ < 1 / 6) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ S U A : ℝ, 0 < S → 0 < U → 0 < A →
      ∀ s : Finset ℕ,
      (∀ n ∈ s, 0 < n ∧ squarefreePart n = 1 ∧ S ≤ (n : ℝ) ∧ (n : ℝ) ≤ U) →
      (∑ n ∈ s, (n.divisors.card : ℝ) ^ k / Real.sqrt n *
        (1 / (squarePrimeBase (powerfulPart n) : ℝ) + 1 / A)) ≤
          C * (S ^ (-δ) + (1 / A) * U ^ η) := by
  obtain ⟨C₁, hC₁, htail⟩ := head_divisor_sqrt_squareBase_tail_bound k
    (η := 0) hδ (by simpa only [zero_add] using hδmax)
  obtain ⟨C₂, hC₂, hhead⟩ := head_divisor_sqrt_bound k hη
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, ?_⟩
  intro S U A hS hU hA s hs
  have ht : (∑ n ∈ s, (n.divisors.card : ℝ) ^ k /
      (Real.sqrt n * (squarePrimeBase (powerfulPart n) : ℝ))) ≤ C₁ * S ^ (-δ) := by
    simpa only [Real.rpow_zero, mul_one] using
      htail S hS s (fun n hn => ⟨(hs n hn).1, (hs n hn).2.1, (hs n hn).2.2.1⟩)
  have hh := hhead U hU s
    (fun n hn => ⟨(hs n hn).1, (hs n hn).2.1, (hs n hn).2.2.2⟩)
  calc
    _ = (∑ n ∈ s, (n.divisors.card : ℝ) ^ k /
        (Real.sqrt n * (squarePrimeBase (powerfulPart n) : ℝ))) +
        (1 / A) * (∑ n ∈ s, (n.divisors.card : ℝ) ^ k / Real.sqrt n) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n hn
      ring
    _ ≤ C₁ * S ^ (-δ) + (1 / A) * (C₂ * U ^ η) :=
      add_le_add ht (mul_le_mul_of_nonneg_left hh (by positivity))
    _ = C₁ * S ^ (-δ) + C₂ * ((1 / A) * U ^ η) := by ring
    _ ≤ (C₁ + C₂) * S ^ (-δ) + (C₁ + C₂) * ((1 / A) * U ^ η) :=
      add_le_add
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂.le) (by positivity))
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁.le) (by positivity))
    _ = _ := by ring

theorem head_row_divisor_tail_bound (k : ℕ) {δ η : ℝ}
    (hδ : 0 ≤ δ) (hδmax : δ < 1 / 6) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ S U A : ℝ, 0 < S → 0 < U → 0 < A →
      ∀ s : Finset ℕ,
      (∀ n ∈ s, 0 < n ∧ squarefreePart n = 1 ∧ S ≤ (n : ℝ) ∧ (n : ℝ) ≤ U) →
      (∑ n ∈ s, (n.divisors.card : ℝ) ^ k *
        ((squarePrimeBase (powerfulPart n)).divisors.card : ℝ) / Real.sqrt n *
        (1 / (squarePrimeBase (powerfulPart n) : ℝ) + 1 / A)) ≤
          C * (S ^ (-δ) + (1 / A) * U ^ η) := by
  obtain ⟨C, hC, hbound⟩ := head_row_weight_tail_bound (k + 1) hδ hδmax hη
  refine ⟨C, hC, ?_⟩
  intro S U A hS hU hA s hs
  apply le_trans (Finset.sum_le_sum (fun n hn => ?_)) (hbound S U A hS hU hA s hs)
  have hc : ((squarePrimeBase (powerfulPart n)).divisors.card : ℝ) ≤ n.divisors.card := by
    exact_mod_cast squarePrimeBase_powerfulPart_divisor_card_le (hs n hn).1
  have hp : (n.divisors.card : ℝ) ^ k *
      ((squarePrimeBase (powerfulPart n)).divisors.card : ℝ) ≤
      (n.divisors.card : ℝ) ^ (k + 1) := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hp (Real.sqrt_nonneg _)) (by positivity)

#print axioms squarePrimeBase_dvd
#print axioms squarePrimeBase_powerfulPart_dvd
#print axioms squarePrimeBase_powerfulPart_divisor_card_le
#print axioms head_row_weight_tail_bound
#print axioms head_row_divisor_tail_bound

end EllipticFirstMoment
