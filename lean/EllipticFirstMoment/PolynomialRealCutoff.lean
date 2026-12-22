import EllipticFirstMoment.PolynomialHeightMoments
import Mathlib.Algebra.Order.Floor.Semiring

set_option autoImplicit false

/-!
# Polynomial moments for every real cutoff

The positive integer indices n <= M are exactly 1 <= n <= floor(M).
The support identity below preserves both the original coefficient and
the sharp real endpoint. Monotonicity then transfers the two actual
height moment estimates to every real M >= 2, with the same constants.
No moment estimate is an additional hypothesis.

Development source awaiting root-controlled compilation and axiom audit.
-/

namespace EllipticFirstMoment

open scoped BigOperators SchwartzMap

theorem real_polynomial_cutoff_support {M : ℝ} (hM : 0 ≤ M)
    (K : ℕ) (hMK : M ≤ (K : ℝ)) :
    (Finset.Icc 1 K).filter (fun n : ℕ => (n : ℝ) ≤ M) = Finset.Icc 1 ⌊M⌋₊ := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hn, _⟩, hnM⟩
    exact ⟨hn, Nat.le_floor hnM⟩
  · rintro ⟨hn, hnM⟩
    exact ⟨⟨hn, hnM.trans (Nat.floor_le_of_le hMK)⟩, (Nat.le_floor_iff hM).mp hnM⟩

/-- Any finite containing range gives exactly the real sharp cutoff.
This identity also applies to the two cutoffs before squaring. -/
theorem formalWeightedPolynomial_real_cutoff (a b : ℤ) {M : ℝ} (hM : 0 ≤ M)
    (K : ℕ) (hMK : M ≤ (K : ℝ)) (α : ℕ → ℂ) :
    formalWeightedPolynomial a b ⌊M⌋₊ α =
      ∑ n ∈ Finset.Icc 1 K, if (n : ℝ) ≤ M then
        α n * (formalCoefficient0 a b n : ℂ) / (Real.sqrt n : ℂ) else 0 := by
  rw [← Finset.sum_filter, real_polynomial_cutoff_support hM K hMK]
  rfl

namespace PolynomialHeight

theorem first_shape_mono {X N M : ℝ} (hX : 0 ≤ X) (hN : 0 ≤ N) (hNM : N ≤ M) :
    1 + X ^ (-(2 / 3 : ℝ)) * N + X ^ (-(1 / 3 : ℝ)) * Real.sqrt N +
        X ^ (-(7 / 6 : ℝ)) * N ^ (3 / 2 : ℝ) ≤
      1 + X ^ (-(2 / 3 : ℝ)) * M + X ^ (-(1 / 3 : ℝ)) * Real.sqrt M +
        X ^ (-(7 / 6 : ℝ)) * M ^ (3 / 2 : ℝ) := by
  apply add_le_add
  · apply add_le_add
    · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hNM (Real.rpow_nonneg hX _))
    · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hNM) (Real.rpow_nonneg hX _)
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hN hNM (by norm_num)) (Real.rpow_nonneg hX _)

theorem second_shape_mono {X N M : ℝ} (hX : 0 ≤ X) (hN : 0 ≤ N) (hNM : N ≤ M) :
    1 + X ^ (-(2 / 3 : ℝ)) * N ^ 2 + X ^ (-(1 / 3 : ℝ)) * N +
        X ^ (-(7 / 6 : ℝ)) * N ^ 3 ≤
      1 + X ^ (-(2 / 3 : ℝ)) * M ^ 2 + X ^ (-(1 / 3 : ℝ)) * M +
        X ^ (-(7 / 6 : ℝ)) * M ^ 3 := by
  apply add_le_add
  · apply add_le_add
    · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hN hNM 2) (Real.rpow_nonneg hX _))
    · exact mul_le_mul_of_nonneg_left hNM (Real.rpow_nonneg hX _)
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hN hNM 3) (Real.rpow_nonneg hX _)

end PolynomialHeight

/-- The original first average with all positive integer indices n <= M.
The constant is chosen before both real parameters and the coefficients. -/
theorem formalPolynomialAverage_real_height_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) {η : ℝ} (hη : 0 < η) (w : 𝓢(ℝ × ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ M : ℝ, 2 ≤ M →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      ‖formalPolynomialAverage w ((X / 4) ^ (1 / 3 : ℝ)) (Real.sqrt (X / 27)) ⌊M⌋₊ α‖ ≤
        C * (X * M) ^ η *
          (1 + X ^ (-(2 / 3 : ℝ)) * M + X ^ (-(1 / 3 : ℝ)) * Real.sqrt M +
            X ^ (-(7 / 6 : ℝ)) * M ^ (3 / 2 : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := formalPolynomialAverage_height_bound poisson hMS hH hη w
  refine ⟨C, hC, ?_⟩
  intro X hX M hM α hα
  have hX0 : 0 ≤ X := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hN : 0 < ⌊M⌋₊ := Nat.lt_of_lt_of_le Nat.zero_lt_one
    ((Nat.one_le_floor_iff M).mpr (by linarith))
  have hNM : (⌊M⌋₊ : ℝ) ≤ M := Nat.floor_le hM0
  have hpow : (X * (⌊M⌋₊ : ℝ)) ^ η ≤ (X * M) ^ η :=
    Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hNM hX0) hη.le
  have hshape := PolynomialHeight.first_shape_mono hX0 (Nat.cast_nonneg ⌊M⌋₊) hNM
  exact (hb X hX ⌊M⌋₊ hN α hα).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hpow hC.le) hshape (by positivity) (by positivity))

/-- The square moment retains the same floor in each original factor;
only its nonnegative upper-bound expression is enlarged from floor(M) to M. -/
theorem formalPolynomialSquareAverage_real_height_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) {η : ℝ} (hη : 0 < η) (w : 𝓢(ℝ × ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ M : ℝ, 2 ≤ M →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      ‖formalPolynomialSquareAverage w ((X / 4) ^ (1 / 3 : ℝ))
          (Real.sqrt (X / 27)) ⌊M⌋₊ α‖ ≤
        C * (X * M) ^ η *
          (1 + X ^ (-(2 / 3 : ℝ)) * M ^ 2 + X ^ (-(1 / 3 : ℝ)) * M +
            X ^ (-(7 / 6 : ℝ)) * M ^ 3) := by
  obtain ⟨C, hC, hb⟩ := formalPolynomialSquareAverage_height_bound poisson hMS hH hη w
  refine ⟨C, hC, ?_⟩
  intro X hX M hM α hα
  have hX0 : 0 ≤ X := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hN : 0 < ⌊M⌋₊ := Nat.lt_of_lt_of_le Nat.zero_lt_one
    ((Nat.one_le_floor_iff M).mpr (by linarith))
  have hNM : (⌊M⌋₊ : ℝ) ≤ M := Nat.floor_le hM0
  have hpow : (X * (⌊M⌋₊ : ℝ)) ^ η ≤ (X * M) ^ η :=
    Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hNM hX0) hη.le
  have hshape := PolynomialHeight.second_shape_mono hX0 (Nat.cast_nonneg ⌊M⌋₊) hNM
  exact (hb X hX ⌊M⌋₊ hN α hα).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hpow hC.le) hshape (by positivity) (by positivity))

#print axioms real_polynomial_cutoff_support
#print axioms formalWeightedPolynomial_real_cutoff
#print axioms PolynomialHeight.first_shape_mono
#print axioms PolynomialHeight.second_shape_mono
#print axioms formalPolynomialAverage_real_height_bound
#print axioms formalPolynomialSquareAverage_real_height_bound

end EllipticFirstMoment
