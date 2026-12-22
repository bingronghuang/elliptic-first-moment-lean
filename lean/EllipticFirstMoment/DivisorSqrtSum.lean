import EllipticFirstMoment.DivisorGrowth
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false

/-! Elementary coefficient bounds used in the singular-model removal.
The divisor estimate is proved in this project; no polynomial moment
estimate is a premise. This development file awaits its logged check. -/

namespace EllipticFirstMoment

open scoped BigOperators

theorem reciprocal_sqrt_succ_le (n : ℕ) :
    1 / Real.sqrt (n + 1 : ℕ) ≤
      2 * (Real.sqrt (n + 1 : ℕ) - Real.sqrt n) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hn1)).mpr
  have hsq := Real.sq_sqrt hn
  have hsq1 := Real.sq_sqrt hn1.le
  push_cast at hsq1 ⊢
  nlinarith [sq_nonneg (Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ))]

theorem sum_reciprocal_sqrt_le (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, 1 / Real.sqrt n) ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
      have h := reciprocal_sqrt_succ_le N
      exact (add_le_add ih h).trans_eq (by ring)

theorem divisor_sqrt_sum_small_power {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N →
      (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) / Real.sqrt n) ≤
        C * (N : ℝ) ^ (1 / 2 + η) := by
  obtain ⟨C, hC, hdiv⟩ := card_divisors_subpolynomial hη
  refine ⟨2 * C, by positivity, ?_⟩
  intro N hN
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, (C * (N : ℝ) ^ η) * (1 / Real.sqrt n) := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hn0, hnN⟩ := Finset.mem_Icc.mp hn
      have hnNR : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
      have hc : (n.divisors.card : ℝ) ≤ C * (N : ℝ) ^ η := (hdiv n (by omega)).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg n) hnNR hη.le) hC.le)
      simpa only [div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_right hc (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = (C * (N : ℝ) ^ η) * ∑ n ∈ Finset.Icc 1 N, 1 / Real.sqrt n := by
      rw [Finset.mul_sum]
    _ ≤ (C * (N : ℝ) ^ η) * (2 * Real.sqrt N) :=
      mul_le_mul_of_nonneg_left (sum_reciprocal_sqrt_le N) (by positivity)
    _ = _ := by
      rw [Real.sqrt_eq_rpow, Real.rpow_add hN0]
      ring

/-- The constant precedes the model, cutoff, and arbitrary bounded complex
coefficient sequence. This lemma does not assume cancellation. -/
theorem divisor_bounded_polynomial_norm {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 0 < N → ∀ c α : ℕ → ℂ,
      (∀ n ∈ Finset.Icc 1 N, ‖c n‖ ≤ (n.divisors.card : ℝ)) →
      (∀ n ∈ Finset.Icc 1 N, ‖α n‖ ≤ 1) →
      ‖∑ n ∈ Finset.Icc 1 N, α n * c n / (Real.sqrt n : ℂ)‖ ≤
        C * (N : ℝ) ^ (1 / 2 + η) := by
  obtain ⟨C, hC, hbound⟩ := divisor_sqrt_sum_small_power hη
  refine ⟨C, hC, ?_⟩
  intro N hN c α hc hα
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (s := Finset.Icc 1 N) (fun n hn => ?_)).trans (hbound N hN)
  simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact (mul_le_mul (hα n hn) (hc n hn) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

#print axioms reciprocal_sqrt_succ_le
#print axioms sum_reciprocal_sqrt_le
#print axioms divisor_sqrt_sum_small_power
#print axioms divisor_bounded_polynomial_norm

end EllipticFirstMoment
