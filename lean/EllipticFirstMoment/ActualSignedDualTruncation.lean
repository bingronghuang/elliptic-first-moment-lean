import EllipticFirstMoment.ActualSignedDualSmoothing

set_option autoImplicit false
set_option maxHeartbeats 1400000

/-!
# Truncating the actual signed deleted family sum

The original root number and actual deletion coefficient remain inside
the model sum. The proved exponential tail is summed with the actual
nonnegative weight mass. Only the finite polynomial is estimated by
weighted Cauchy. No covariance moment estimate is an assumption.
Development source awaiting root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

theorem actual_signed_deletion_weight_norm_le
    (hH : PrimeCubicHasseInput) (hFE : EllipticFunctionalEquationInput)
    (E : ShortModel) (hΔ : E.discriminant ≠ 0) {W : ℝ} (hW : 0 ≤ W)
    {v : ℕ} (hv6 : v.Coprime 6) (k : ℕ) :
    ‖(W : ℂ) * ellipticFERootNumber E.curve *
      ((ActualDeletedDualBound.modelDeletionCoeff E v k / Real.sqrt k : ℝ) : ℂ)‖ ≤
      (EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) k / Real.sqrt k) * W := by
  rw [norm_mul, norm_mul, actual_root_number_norm hFE E hΔ, mul_one]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hW,
    abs_div, abs_of_nonneg (Real.sqrt_nonneg (k : ℝ))]
  exact (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (ActualDeletedDualBound.modelDeletionCoeff_abs_le hH E hv6 k)
      (Real.sqrt_nonneg (k : ℝ))) hW).trans_eq (mul_comm _ _)

theorem actual_deleted_signed_polynomial_cauchy
    (hH : PrimeCubicHasseInput) (hFE : EllipticFunctionalEquationInput)
    (s : Finset ShortModel) (hΔ : ∀ E ∈ s, E.discriminant ≠ 0)
    (W : ShortModel → ℝ) (hW : ∀ E ∈ s, 0 ≤ W E)
    (D : Finset ℕ) {v : ℕ} (hv6 : v.Coprime 6) (k r : ℕ) (U : ℝ) (N : ℕ) :
    ‖∑ E ∈ s, ((W E : ℂ) * ellipticFERootNumber E.curve *
        ((ActualDeletedDualBound.modelDeletionCoeff E v k / Real.sqrt k : ℝ) : ℂ)) *
        actualDeletedCovariancePolynomial D v k r U N E‖ ≤
      (EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) k / Real.sqrt k) *
        Real.sqrt (∑ E ∈ s, W E) *
        Real.sqrt (∑ E ∈ s, W E * ‖actualDeletedCovariancePolynomial D v k r U N E‖ ^ 2) := by
  let M : ℝ := EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) k / Real.sqrt k
  have hM : 0 ≤ M := div_nonneg
    (ActualDeletedDualBound.deletionMajorant_nonneg v k) (Real.sqrt_nonneg _)
  have hmass : 0 ≤ ∑ E ∈ s, W E := Finset.sum_nonneg hW
  have hmoment : 0 ≤ ∑ E ∈ s, W E * ‖actualDeletedCovariancePolynomial D v k r U N E‖ ^ 2 :=
    Finset.sum_nonneg (fun E hE => mul_nonneg (hW E hE) (sq_nonneg _))
  have h := norm_sum_sq_le_weight_sum_mul_sq_sum s (fun E => M * W E)
    (fun E => (W E : ℂ) * ellipticFERootNumber E.curve *
      ((ActualDeletedDualBound.modelDeletionCoeff E v k / Real.sqrt k : ℝ) : ℂ))
    (actualDeletedCovariancePolynomial D v k r U N)
    (fun E hE => mul_nonneg hM (hW E hE))
    (fun E hE => actual_signed_deletion_weight_norm_le hH hFE E (hΔ E hE) (hW E hE) hv6 k)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt hmass, Real.sq_sqrt hmoment]
  calc
    _ ≤ (∑ E ∈ s, M * W E) *
        ∑ E ∈ s, (M * W E) * ‖actualDeletedCovariancePolynomial D v k r U N E‖ ^ 2 := h
    _ = _ := by
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      dsimp only [M]
      ring

/-- The true weighted truncation error is linear in the model mass and
retains the number of twists. Its exponential expression is explicit. -/
theorem actual_deleted_signed_family_truncation_error
    (hH : PrimeCubicHasseInput) (hFE : EllipticFunctionalEquationInput)
    (s : Finset ShortModel) (hprim : ∀ E ∈ s, E.Primitive)
    (hΔ : ∀ E ∈ s, E.discriminant ≠ 0)
    (W : ShortModel → ℝ) (hW : ∀ E ∈ s, 0 ≤ W E)
    (D : Finset ℕ) {v : ℕ} (hv6 : v.Coprime 6) (k r : ℕ) (U : ℝ)
    {L R : ℝ} (hL : 0 < L)
    (hV : ∀ E ∈ s, ∀ d ∈ D, 0 < actualDeletedCovarianceScale E k U * (d : ℝ) ^ 2)
    (hVL : ∀ E ∈ s, ∀ d ∈ D, actualDeletedCovarianceScale E k U * (d : ℝ) ^ 2 ≤ L) :
    ‖∑ E ∈ s, ((W E : ℂ) * ellipticFERootNumber E.curve *
        ((ActualDeletedDualBound.modelDeletionCoeff E v k / Real.sqrt k : ℝ) : ℂ)) *
        (actualDeletedCovarianceSum D v k r U E -
          actualDeletedCovariancePolynomial D v k r U ⌊R⌋₊ E)‖ ≤
      (EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) k / Real.sqrt k) *
        (D.card : ℝ) * ((2 * L) * Real.exp (-R / (2 * L)) * (1 + 2 * L)) *
        (∑ E ∈ s, W E) := by
  let M : ℝ := EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) k / Real.sqrt k
  let T : ℝ := (D.card : ℝ) * ((2 * L) * Real.exp (-R / (2 * L)) * (1 + 2 * L))
  have hM : 0 ≤ M := div_nonneg
    (ActualDeletedDualBound.deletionMajorant_nonneg v k) (Real.sqrt_nonneg _)
  have hpoint (E : ShortModel) (hE : E ∈ s) :
      ‖((W E : ℂ) * ellipticFERootNumber E.curve *
        ((ActualDeletedDualBound.modelDeletionCoeff E v k / Real.sqrt k : ℝ) : ℂ)) *
        (actualDeletedCovarianceSum D v k r U E -
          actualDeletedCovariancePolynomial D v k r U ⌊R⌋₊ E)‖ ≤ (M * T) * W E := by
    rw [norm_mul]
    have hc := actual_signed_deletion_weight_norm_le hH hFE E (hΔ E hE) (hW E hE) hv6 k
    have ht := actualDeletedCovarianceSum_truncation_le hH E (hprim E hE) (hΔ E hE)
      D v k r U hL (hV E hE) (hVL E hE) (R := R)
    calc
      _ ≤ (M * W E) * T := mul_le_mul hc ht (norm_nonneg _) (mul_nonneg hM (hW E hE))
      _ = _ := by ring
  calc
    _ ≤ ∑ E ∈ s, ‖((W E : ℂ) * ellipticFERootNumber E.curve *
        ((ActualDeletedDualBound.modelDeletionCoeff E v k / Real.sqrt k : ℝ) : ℂ)) *
        (actualDeletedCovarianceSum D v k r U E -
          actualDeletedCovariancePolynomial D v k r U ⌊R⌋₊ E)‖ := norm_sum_le _ _
    _ ≤ ∑ E ∈ s, (M * T) * W E := Finset.sum_le_sum hpoint
    _ = (M * T) * ∑ E ∈ s, W E := (Finset.mul_sum _ _ _).symm
    _ = _ := by dsimp only [M, T]; ring

/-- The infinite signed family sum is controlled by the finite actual
polynomial square plus the explicit exponentially small truncation.
The original root-number phase has not been changed or made periodic. -/
theorem actual_deleted_signed_family_truncation_cauchy
    (hH : PrimeCubicHasseInput) (hFE : EllipticFunctionalEquationInput)
    (s : Finset ShortModel) (hprim : ∀ E ∈ s, E.Primitive)
    (hΔ : ∀ E ∈ s, E.discriminant ≠ 0)
    (W : ShortModel → ℝ) (hW : ∀ E ∈ s, 0 ≤ W E)
    (D : Finset ℕ) {v : ℕ} (hv6 : v.Coprime 6) (k r : ℕ) (U : ℝ)
    {L R : ℝ} (hL : 0 < L)
    (hV : ∀ E ∈ s, ∀ d ∈ D, 0 < actualDeletedCovarianceScale E k U * (d : ℝ) ^ 2)
    (hVL : ∀ E ∈ s, ∀ d ∈ D, actualDeletedCovarianceScale E k U * (d : ℝ) ^ 2 ≤ L) :
    ‖∑ E ∈ s, ((W E : ℂ) * ellipticFERootNumber E.curve *
        ((ActualDeletedDualBound.modelDeletionCoeff E v k / Real.sqrt k : ℝ) : ℂ)) *
        actualDeletedCovarianceSum D v k r U E‖ ≤
      (EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) k / Real.sqrt k) *
        Real.sqrt (∑ E ∈ s, W E) *
        Real.sqrt (∑ E ∈ s, W E * ‖actualDeletedCovariancePolynomial D v k r U ⌊R⌋₊ E‖ ^ 2) +
      (EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) k / Real.sqrt k) *
        (D.card : ℝ) * ((2 * L) * Real.exp (-R / (2 * L)) * (1 + 2 * L)) *
        (∑ E ∈ s, W E) := by
  let c : ShortModel → ℂ := fun E => (W E : ℂ) * ellipticFERootNumber E.curve *
    ((ActualDeletedDualBound.modelDeletionCoeff E v k / Real.sqrt k : ℝ) : ℂ)
  have he : (∑ E ∈ s, c E * actualDeletedCovarianceSum D v k r U E) =
      (∑ E ∈ s, c E * actualDeletedCovariancePolynomial D v k r U ⌊R⌋₊ E) +
      ∑ E ∈ s, c E * (actualDeletedCovarianceSum D v k r U E -
        actualDeletedCovariancePolynomial D v k r U ⌊R⌋₊ E) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro E hE
    ring
  change ‖∑ E ∈ s, c E * actualDeletedCovarianceSum D v k r U E‖ ≤ _
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add
    (actual_deleted_signed_polynomial_cauchy hH hFE s hΔ W hW D hv6 k r U ⌊R⌋₊)
    (actual_deleted_signed_family_truncation_error hH hFE s hprim hΔ W hW D hv6 k r U
      hL hV hVL))

#print axioms actual_signed_deletion_weight_norm_le
#print axioms actual_deleted_signed_polynomial_cauchy
#print axioms actual_deleted_signed_family_truncation_error
#print axioms actual_deleted_signed_family_truncation_cauchy

end EllipticFirstMoment
