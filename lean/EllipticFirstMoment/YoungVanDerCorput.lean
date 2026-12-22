import EllipticFirstMoment.YoungSecondDerivative

set_option autoImplicit false

/-!
# The second-derivative estimate with a complex amplitude

The primitive of the actual oscillator is bounded on every subinterval by
the proved second-derivative theorem. Actual Abel integration by parts then
gives the complex-amplitude bound with constant eight. The amplitude bound
M and its derivative L1 norm are explicit; no van der Corput estimate is an
input.

This source awaits root-controlled compilation and axiom audit.
-/

namespace EllipticFirstMoment.YoungVanDerCorput

open MeasureTheory Set
open scoped Interval

/-- The complex-amplitude second-derivative estimate, derived by Abel integration. -/
theorem second_derivative_amplitude_norm_le {a b lam M : ℝ}
    (hab : a ≤ b) (hlam : 0 < lam)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ 2 φ)
    (hsecond : ∀ x ∈ Icc a b, lam ≤ |deriv (deriv φ) x|)
    (ψ ψ₁ : ℝ → ℂ)
    (hψ : ∀ x ∈ uIcc a b, HasDerivAt ψ (ψ₁ x) x)
    (hψ₁ : ContinuousOn ψ₁ (uIcc a b))
    (hM : ∀ x ∈ Icc a b, ‖ψ x‖ ≤ M) :
    ‖∫ x in a..b, oscillator φ x * ψ x‖ ≤
      (8 / Real.sqrt lam) * (M + ∫ x in a..b, ‖ψ₁ x‖) := by
  let P : ℝ → ℂ := fun x => ∫ y in a..x, oscillator φ y
  have hφd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hEc : Continuous (oscillator φ) :=
    continuous_iff_continuousAt.mpr
      (fun x => (oscillator_hasDerivAt (hφd x).hasDerivAt).continuousAt)
  have hP (x : ℝ) : HasDerivAt P (oscillator φ x) x :=
    (hEc.integral_hasStrictDerivAt a x).hasDerivAt
  have hPa : P a = 0 := by simp [P]
  have hPbound (x : ℝ) (hx : x ∈ Icc a b) : ‖P x‖ ≤ 8 / Real.sqrt lam :=
    second_derivative_norm_le hx.1 hlam φ hφ
      (fun y hy => hsecond y ⟨hy.1, hy.2.trans hx.2⟩)
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hψ
    (fun x (_ : x ∈ uIcc a b) => hP x)
    hψ₁.intervalIntegrable (hEc.intervalIntegrable a b)
  have heq : (∫ x in a..b, oscillator φ x * ψ x) =
      ψ b * P b - ∫ x in a..b, ψ₁ x * P x := by
    calc
      _ = ∫ x in a..b, ψ x * oscillator φ x := by
        apply intervalIntegral.integral_congr
        intro x _
        exact mul_comm _ _
      _ = _ := by simpa only [hPa, mul_zero, sub_zero] using hparts
  have hM0 : 0 ≤ M := (norm_nonneg (ψ b)).trans (hM b ⟨hab, le_rfl⟩)
  have hboundary : ‖ψ b * P b‖ ≤ M * (8 / Real.sqrt lam) := by
    rw [norm_mul]
    exact mul_le_mul (hM b ⟨hab, le_rfl⟩) (hPbound b ⟨hab, le_rfl⟩)
      (norm_nonneg _) hM0
  have hremainder : ‖∫ x in a..b, ψ₁ x * P x‖ ≤
      (8 / Real.sqrt lam) * ∫ x in a..b, ‖ψ₁ x‖ := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.norm_integral_le_of_norm_le hab
    · exact Filter.Eventually.of_forall (fun x hx => by
        rw [norm_mul]
        calc
          _ ≤ ‖ψ₁ x‖ * (8 / Real.sqrt lam) :=
            mul_le_mul_of_nonneg_left (hPbound x ⟨hx.1.le, hx.2⟩) (norm_nonneg _)
          _ = _ := mul_comm _ _)
    · exact (continuousOn_const.mul hψ₁.norm).intervalIntegrable
  rw [heq]
  calc
    _ ≤ ‖ψ b * P b‖ + ‖∫ x in a..b, ψ₁ x * P x‖ := norm_sub_le _ _
    _ ≤ M * (8 / Real.sqrt lam) +
        (8 / Real.sqrt lam) * (∫ x in a..b, ‖ψ₁ x‖) := add_le_add hboundary hremainder
    _ = _ := by ring

/-- Literal C² phase and C¹ complex amplitude, with their actual derivatives. -/
theorem second_derivative_amplitude_norm_le_of_contDiff {a b lam M : ℝ}
    (hab : a ≤ b) (hlam : 0 < lam)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ 2 φ)
    (hsecond : ∀ x ∈ Icc a b, lam ≤ |deriv (deriv φ) x|)
    (ψ : ℝ → ℂ) (hψ : ContDiff ℝ 1 ψ)
    (hM : ∀ x ∈ Icc a b, ‖ψ x‖ ≤ M) :
    ‖∫ x in a..b, oscillator φ x * ψ x‖ ≤
      (8 / Real.sqrt lam) * (M + ∫ x in a..b, ‖deriv ψ x‖) := by
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  exact second_derivative_amplitude_norm_le hab hlam φ hφ hsecond ψ (deriv ψ)
    (fun x _ => (hψd x).hasDerivAt) hψ.continuous_deriv_one.continuousOn hM

#print axioms second_derivative_amplitude_norm_le
#print axioms second_derivative_amplitude_norm_le_of_contDiff

end EllipticFirstMoment.YoungVanDerCorput
