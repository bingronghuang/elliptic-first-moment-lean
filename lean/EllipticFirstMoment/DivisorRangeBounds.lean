import EllipticFirstMoment.DivisorGrowth
import Mathlib.NumberTheory.Harmonic.Bounds

set_option autoImplicit false

/-! # Uniform bounds for the divisor range in principal residues

The exact radical-divisor set embeds in the common positive interval.
Its cardinality and the ordinary harmonic sum have arbitrarily small
power growth. These bounds are independent of all characters.
Draft pending compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

theorem radical_divisors_subset_real_range {n : ℕ} (hn : 0 < n)
    {R : ℝ} (hR : (n : ℝ) ≤ R) :
    (∏ p ∈ n.primeFactors, p).divisors ⊆ Finset.Icc 1 ⌊R⌋₊ := by
  intro r hr
  have hdvd : r ∣ n := (Nat.mem_divisors.mp hr).1.trans n.prod_primeFactors_dvd
  refine Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hr, ?_⟩
  exact (Nat.le_floor_iff ((Nat.cast_nonneg n).trans hR)).mpr
    ((Nat.cast_le.mpr (Nat.le_of_dvd hn hdvd)).trans hR)

theorem radical_divisor_card_le_real_power {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ R : ℝ,
      (n : ℝ) ≤ R →
      ((∏ p ∈ n.primeFactors, p).divisors.card : ℝ) ≤ C * R ^ δ := by
  obtain ⟨C, hC, hbound⟩ := card_divisors_subpolynomial hδ
  refine ⟨C, hC, ?_⟩
  intro n hn R hR
  have hcard : ((∏ p ∈ n.primeFactors, p).divisors.card : ℝ) ≤ n.divisors.card := by
    exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hn.ne' n.prod_primeFactors_dvd)
  exact hcard.trans ((hbound n hn).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg n) hR hδ.le) hC.le))

theorem reciprocal_sum_Icc_floor_le_small_power {δ R : ℝ}
    (hδ : 0 < δ) (hR : 1 ≤ R) :
    (∑ r ∈ Finset.Icc 1 ⌊R⌋₊, 1 / (r : ℝ)) ≤ (1 + δ⁻¹) * R ^ δ := by
  have hh : (∑ r ∈ Finset.Icc 1 ⌊R⌋₊, 1 / (r : ℝ)) = (harmonic ⌊R⌋₊ : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
  rw [hh]
  exact (harmonic_floor_le_one_add_log R hR).trans (one_add_log_le_rpow hδ hR)

/-- The two inverse-divisor sums are bounded together. The sharper
boundedness of the inverse-square sum is unnecessary for the epsilon bound. -/
theorem ordinary_divisor_sum_le_small_power {δ R P : ℝ}
    (hδ : 0 < δ) (hR : 1 ≤ R) (hP : 0 ≤ P) :
    (∑ r ∈ Finset.Icc 1 ⌊R⌋₊, (R ^ 2 + P / (r : ℝ)) / (r : ℝ)) ≤
      (1 + δ⁻¹) * R ^ δ * (R ^ 2 + P) := by
  calc
    _ ≤ ∑ r ∈ Finset.Icc 1 ⌊R⌋₊, (R ^ 2 + P) * (1 / (r : ℝ)) := by
      apply Finset.sum_le_sum
      intro r hr
      have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (Finset.mem_Icc.mp hr).1
      have hPr : P / (r : ℝ) ≤ P := div_le_self hP hr1
      have hh := div_le_div_of_nonneg_right (add_le_add (le_refl (R ^ 2)) hPr)
        (Nat.cast_nonneg r)
      simpa only [div_eq_mul_inv, one_mul] using hh
    _ = (R ^ 2 + P) * ∑ r ∈ Finset.Icc 1 ⌊R⌋₊, 1 / (r : ℝ) := by
      rw [Finset.mul_sum]
    _ ≤ (R ^ 2 + P) * ((1 + δ⁻¹) * R ^ δ) :=
      mul_le_mul_of_nonneg_left (reciprocal_sum_Icc_floor_le_small_power hδ hR)
        (add_nonneg (sq_nonneg R) hP)
    _ = _ := by ring

#print axioms radical_divisors_subset_real_range
#print axioms radical_divisor_card_le_real_power
#print axioms reciprocal_sum_Icc_floor_le_small_power
#print axioms ordinary_divisor_sum_le_small_power

end EllipticFirstMoment
