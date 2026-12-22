import EllipticFirstMoment.DirichletPolynomialMoment

set_option autoImplicit false

/-!
# Coefficient normalization with its original multiplicative constant

The actual finite Dirichlet polynomial is linear in one common coefficient
sequence. A bound C_b tau(n)^j is normalized without changing the finite
support or allowing a modulus-dependent constant. The case C_b = 0 is
included explicitly. No moment or integral estimate is a premise.

Development source awaiting compilation and axiom audit.
-/

namespace EllipticFirstMoment

open scoped BigOperators

theorem dirichletPolynomial_coeff_congr {q : ℕ}
    (χ : DirichletCharacter ℂ q) (a b : ℕ → ℂ) (s : Finset ℕ)
    (hab : ∀ n ∈ s, a n = b n) (z : ℂ) :
    dirichletPolynomial χ a s z = dirichletPolynomial χ b s z := by
  rw [dirichletPolynomial_eq_sum, dirichletPolynomial_eq_sum]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hzero : n = 0
  · simp [hzero]
  · simp only [LSeries.term_of_ne_zero hzero, hab n hn]

theorem dirichletPolynomial_coeff_const_mul {q : ℕ}
    (χ : DirichletCharacter ℂ q) (a : ℕ → ℂ) (s : Finset ℕ)
    (C z : ℂ) :
    dirichletPolynomial χ (fun n => C * a n) s z =
      C * dirichletPolynomial χ a s z := by
  rw [dirichletPolynomial_eq_sum, dirichletPolynomial_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hzero : n = 0
  · simp [hzero]
  · simp only [LSeries.term_of_ne_zero hzero]
    ring

theorem dirichletPolynomial_zero_of_coeff_zero {q : ℕ}
    (χ : DirichletCharacter ℂ q) (a : ℕ → ℂ) (s : Finset ℕ)
    (ha : ∀ n ∈ s, a n = 0) (z : ℂ) :
    dirichletPolynomial χ a s z = 0 := by
  rw [dirichletPolynomial_eq_sum]
  apply Finset.sum_eq_zero
  intro n hn
  by_cases hzero : n = 0
  · simp [hzero]
  · simp only [LSeries.term_of_ne_zero hzero, ha n hn, zero_div, zero_mul]

/-- One normalized sequence works for every character and every complex
argument. Its reconstruction is required only on the original finite set. -/
theorem exists_normalized_divisor_coefficients
    (s : Finset ℕ) (a : ℕ → ℂ) (j : ℕ) {C_b : ℝ} (hC_b : 0 ≤ C_b)
    (ha : ∀ n ∈ s, ‖a n‖ ≤ C_b * (n.divisors.card : ℝ) ^ j) :
    ∃ a₀ : ℕ → ℂ,
      (∀ n ∈ s, ‖a₀ n‖ ≤ (n.divisors.card : ℝ) ^ j) ∧
      (∀ n ∈ s, a n = (C_b : ℂ) * a₀ n) := by
  by_cases hzero : C_b = 0
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · intro n _
      simp only [norm_zero]
      positivity
    · intro n hn
      have han : a n = 0 := norm_eq_zero.mp
        (le_antisymm (by simpa only [hzero, zero_mul] using ha n hn) (norm_nonneg _))
      simp only [han, mul_zero]
  · have hpos : 0 < C_b := lt_of_le_of_ne hC_b (Ne.symm hzero)
    refine ⟨fun n => a n / (C_b : ℂ), ?_, ?_⟩
    · intro n hn
      rw [norm_div, Complex.norm_of_nonneg hC_b]
      exact (div_le_iff₀ hpos).mpr (by simpa only [mul_comm] using ha n hn)
    · intro n _
      field_simp [Complex.ofReal_ne_zero.mpr hzero]

/-- The same normalized coefficients recover all the actual polynomials,
with the original nonnegative constant outside and no extra hypotheses. -/
theorem exists_normalized_divisor_polynomials
    (s : Finset ℕ) (a : ℕ → ℂ) (j : ℕ) {C_b : ℝ} (hC_b : 0 ≤ C_b)
    (ha : ∀ n ∈ s, ‖a n‖ ≤ C_b * (n.divisors.card : ℝ) ^ j) :
    ∃ a₀ : ℕ → ℂ,
      (∀ n ∈ s, ‖a₀ n‖ ≤ (n.divisors.card : ℝ) ^ j) ∧
      ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (z : ℂ),
        dirichletPolynomial χ a s z = (C_b : ℂ) * dirichletPolynomial χ a₀ s z := by
  obtain ⟨a₀, ha₀, heq⟩ := exists_normalized_divisor_coefficients s a j hC_b ha
  refine ⟨a₀, ha₀, ?_⟩
  intro q χ z
  rw [dirichletPolynomial_coeff_congr χ a (fun n => (C_b : ℂ) * a₀ n) s heq z]
  exact dirichletPolynomial_coeff_const_mul χ a₀ s (C_b : ℂ) z

#print axioms dirichletPolynomial_coeff_congr
#print axioms dirichletPolynomial_coeff_const_mul
#print axioms dirichletPolynomial_zero_of_coeff_zero
#print axioms exists_normalized_divisor_coefficients
#print axioms exists_normalized_divisor_polynomials

end EllipticFirstMoment
