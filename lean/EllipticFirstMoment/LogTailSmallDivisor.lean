import EllipticFirstMoment.LogDivisorMeanInput

set_option autoImplicit false

namespace EllipticFirstMoment

open scoped BigOperators

/-- The small-square-divisor part of the cubic-discriminant count.
Only generic classical divisor means are supplied by the caller. -/
theorem log_tail_small_divisor_sum_le (hdivisor : LogDivisorMeanInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ A B T Z : ℝ,
      0 ≤ A → 0 ≤ B → 1 ≤ T → 1 ≤ Z →
      ∀ R : Finset ℕ,
      (∀ r ∈ R, T < (r : ℝ) ∧ (r : ℝ) ≤ Z ∧ Squarefree r ∧ r.Coprime 6) →
      ∀ s : Finset (ℤ × ℤ),
      (∀ ab ∈ s, ab.1 ≠ 0) →
      (∀ ab ∈ s, |(ab.1 : ℝ)| ≤ A) →
      (∀ ab ∈ s, |(ab.2 : ℝ)| ≤ B) →
      (∑ r ∈ R, ((s.filter (fun ab =>
        (r : ℤ) ^ 2 ∣ 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2)).card : ℝ)) ≤
      C * (A * B / T * (1 + Real.log T) ^ 3 +
        A * Z * (1 + Real.log Z) ^ 3) := by
  classical
  obtain ⟨C₁, hC₁, hsum⟩ := hdivisor.squarefree_sum
  obtain ⟨C₂, hC₂, htail⟩ := hdivisor.squarefree_tail
  refine ⟨4 * C₂ + 2 * C₁, by positivity, ?_⟩
  intro A B T Z hA hB hT hZ R hR s ha0 haA hbB
  have hRpos (r : ℕ) (hr : r ∈ R) : 0 < r := by
    have hrT := (hR r hr).1
    have : (0 : ℝ) < r := by linarith
    exact_mod_cast this
  have ht := htail T hT R (fun r hr => ⟨(hR r hr).1, (hR r hr).2.2.1⟩)
  have hs := hsum Z hZ R
    (fun r hr => ⟨hRpos r hr, (hR r hr).2.1, (hR r hr).2.2.1⟩)
  have hfixed (r : ℕ) (hr : r ∈ R) :
      ((s.filter (fun ab => (r : ℤ) ^ 2 ∣
        4 * ab.1 ^ 3 + 27 * ab.2 ^ 2)).card : ℝ) ≤
      2 * A * (r.divisors.card : ℝ) ^ 2 * (2 * B / (r : ℝ) ^ 2 + 1) :=
    tail_fixed_square_divisor_box_le hA hB r (hR r hr).2.2.1 (hR r hr).2.2.2
      (s.filter (fun ab => (r : ℤ) ^ 2 ∣ 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2))
      (fun ab hab => ha0 ab (Finset.mem_filter.mp hab).1)
      (fun ab hab => haA ab (Finset.mem_filter.mp hab).1)
      (fun ab hab => hbB ab (Finset.mem_filter.mp hab).1)
      (fun _ hab => (Finset.mem_filter.mp hab).2)
  calc
    _ ≤ ∑ r ∈ R, 2 * A * (r.divisors.card : ℝ) ^ 2 *
        (2 * B / (r : ℝ) ^ 2 + 1) := Finset.sum_le_sum hfixed
    _ = 4 * A * B * (∑ r ∈ R, (r.divisors.card : ℝ) ^ 2 / (r : ℝ) ^ 2) +
        2 * A * (∑ r ∈ R, (r.divisors.card : ℝ) ^ 2) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      ring
    _ ≤ 4 * A * B * (C₂ / T * (1 + Real.log T) ^ 3) +
        2 * A * (C₁ * Z * (1 + Real.log Z) ^ 3) :=
      add_le_add (mul_le_mul_of_nonneg_left ht (by positivity))
        (mul_le_mul_of_nonneg_left hs (by positivity))
    _ ≤ (4 * C₂ + 2 * C₁) *
        (A * B / T * (1 + Real.log T) ^ 3 +
          A * Z * (1 + Real.log Z) ^ 3) := by
      have hlogT := Real.log_nonneg hT
      have hlogZ := Real.log_nonneg hZ
      have h₁ : 0 ≤ 2 * C₁ * (A * B / T * (1 + Real.log T) ^ 3) := by positivity
      have h₂ : 0 ≤ 4 * C₂ * (A * Z * (1 + Real.log Z) ^ 3) := by positivity
      apply sub_nonneg.mp
      convert add_nonneg h₁ h₂ using 1 <;> ring

#print axioms log_tail_small_divisor_sum_le

end EllipticFirstMoment
