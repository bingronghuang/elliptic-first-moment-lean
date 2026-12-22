import EllipticFirstMoment.ActualTwistedCovarianceSum
import EllipticFirstMoment.WeightedFiberCauchy

set_option autoImplicit false

/-!
# Cauchy's inequality for the actual signed deleted dual

For fixed v,k,r the actual twist sum is precisely the covariance object
obtained after root correction. The original root number and actual
Euler-deletion coefficient stay inside the model sum until their norms
are bounded. The coefficient majorant is independent of the model.

The result retains the true weighted mass of the chosen model subset
and its squared covariance sum. No family-size or covariance estimate
is assumed here. Development source awaiting root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

noncomputable def actualDeletedCovarianceSum (D : Finset ℕ) (v k r : ℕ)
    (U : ℝ) (E : ShortModel) : ℂ :=
  ∑ d ∈ D, deletedTwistCovarianceWeight v k r d * (jacobiSym E.discriminant d : ℂ) *
    actualSmoothedPolynomial E (fun n => (jacobiSym (n : ℤ) d : ℂ))
      ((ellipticFEConductor E.curve : ℝ) * (d : ℝ) ^ 2 * k / U)

theorem actual_good_twist_dual_sum_eq_deleted_covariance
    (hcond : EllipticArithmeticConductorInput)
    (hTw : EllipticPrimeQuadraticTwistInput)
    (E : ShortModel) (hE : E.Primitive) (hΔneg : E.discriminant < 0)
    (D : Finset ℕ) (hD : ∀ d ∈ D, d.Prime) (hD24 : ∀ d ∈ D, d % 24 = 1)
    (v r : ℕ) (hr : conductorSquarefreePart E = r) (U : ℝ) :
    (∑ d ∈ D.filter (fun d => v.Coprime d ∧ ¬ (d : ℤ) ∣ E.discriminant),
      actualTwistedDeletedDual E d v U) =
      ellipticFERootNumber E.curve *
        ∑ k ∈ (EulerDeletion.radical v ^ 2).divisors,
          ((ActualDeletedDualBound.modelDeletionCoeff E v k / Real.sqrt k : ℝ) : ℂ) *
            actualDeletedCovarianceSum D v k r U E := by
  exact actual_good_twist_dual_sum_eq_covariance hcond hTw E hE hΔneg D hD hD24 v r hr U

theorem actual_root_number_norm (hFE : EllipticFunctionalEquationInput)
    (E : ShortModel) (hΔ : E.discriminant ≠ 0) : ‖ellipticFERootNumber E.curve‖ = 1 := by
  have hs := ellipticFEConductor_spec (hFE E.curve (E.curve_isElliptic hΔ))
  rcases hs.sign with h | h <;> simp only [h, norm_one, norm_neg]

/-- The majorant is taken only after the complex model sum is formed.
This preserves the original root-number phase in the left side. -/
theorem actual_deleted_signed_family_cauchy_sq
    (hH : PrimeCubicHasseInput) (hFE : EllipticFunctionalEquationInput)
    (s : Finset ShortModel) (hΔ : ∀ E ∈ s, E.discriminant ≠ 0)
    (W : ShortModel → ℝ) (hW : ∀ E ∈ s, 0 ≤ W E)
    (D : Finset ℕ) {v : ℕ} (hv6 : v.Coprime 6) (k r : ℕ) (U : ℝ) :
    ‖∑ E ∈ s, ((W E : ℂ) * ellipticFERootNumber E.curve *
        ((ActualDeletedDualBound.modelDeletionCoeff E v k / Real.sqrt k : ℝ) : ℂ)) *
        actualDeletedCovarianceSum D v k r U E‖ ^ 2 ≤
      (EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) k / Real.sqrt k) ^ 2 *
        (∑ E ∈ s, W E) *
        ∑ E ∈ s, W E * ‖actualDeletedCovarianceSum D v k r U E‖ ^ 2 := by
  let M : ℝ := EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) k / Real.sqrt k
  have hM : 0 ≤ M := div_nonneg
    (ActualDeletedDualBound.deletionMajorant_nonneg v k) (Real.sqrt_nonneg _)
  have hb (E : ShortModel) (hE : E ∈ s) :
      ‖(W E : ℂ) * ellipticFERootNumber E.curve *
        ((ActualDeletedDualBound.modelDeletionCoeff E v k / Real.sqrt k : ℝ) : ℂ)‖ ≤
        M * W E := by
    rw [norm_mul, norm_mul, actual_root_number_norm hFE E (hΔ E hE), mul_one]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW E hE),
      abs_div, abs_of_nonneg (Real.sqrt_nonneg (k : ℝ))]
    exact (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (ActualDeletedDualBound.modelDeletionCoeff_abs_le hH E hv6 k)
        (Real.sqrt_nonneg (k : ℝ))) (hW E hE)).trans_eq (mul_comm _ _)
  have h := norm_sum_sq_le_weight_sum_mul_sq_sum s (fun E => M * W E)
    (fun E => (W E : ℂ) * ellipticFERootNumber E.curve *
      ((ActualDeletedDualBound.modelDeletionCoeff E v k / Real.sqrt k : ℝ) : ℂ))
    (actualDeletedCovarianceSum D v k r U)
    (fun E hE => mul_nonneg hM (hW E hE)) hb
  calc
    _ ≤ (∑ E ∈ s, M * W E) *
        ∑ E ∈ s, (M * W E) * ‖actualDeletedCovarianceSum D v k r U E‖ ^ 2 := h
    _ = _ := by
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      dsimp only [M]
      ring

theorem actual_deleted_signed_family_cauchy
    (hH : PrimeCubicHasseInput) (hFE : EllipticFunctionalEquationInput)
    (s : Finset ShortModel) (hΔ : ∀ E ∈ s, E.discriminant ≠ 0)
    (W : ShortModel → ℝ) (hW : ∀ E ∈ s, 0 ≤ W E)
    (D : Finset ℕ) {v : ℕ} (hv6 : v.Coprime 6) (k r : ℕ) (U : ℝ) :
    ‖∑ E ∈ s, ((W E : ℂ) * ellipticFERootNumber E.curve *
        ((ActualDeletedDualBound.modelDeletionCoeff E v k / Real.sqrt k : ℝ) : ℂ)) *
        actualDeletedCovarianceSum D v k r U E‖ ≤
      (EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) k / Real.sqrt k) *
        Real.sqrt (∑ E ∈ s, W E) *
        Real.sqrt (∑ E ∈ s, W E * ‖actualDeletedCovarianceSum D v k r U E‖ ^ 2) := by
  have hM : 0 ≤ EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) k / Real.sqrt k :=
    div_nonneg (ActualDeletedDualBound.deletionMajorant_nonneg v k) (Real.sqrt_nonneg _)
  have hmass : 0 ≤ ∑ E ∈ s, W E := Finset.sum_nonneg hW
  have hmoment : 0 ≤ ∑ E ∈ s, W E * ‖actualDeletedCovarianceSum D v k r U E‖ ^ 2 :=
    Finset.sum_nonneg (fun E hE => mul_nonneg (hW E hE) (sq_nonneg _))
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt hmass, Real.sq_sqrt hmoment]
  exact actual_deleted_signed_family_cauchy_sq hH hFE s hΔ W hW D hv6 k r U

#print axioms actualDeletedCovarianceSum
#print axioms actual_good_twist_dual_sum_eq_deleted_covariance
#print axioms actual_root_number_norm
#print axioms actual_deleted_signed_family_cauchy_sq
#print axioms actual_deleted_signed_family_cauchy

end EllipticFirstMoment
