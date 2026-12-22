import EllipticFirstMoment.YoungCubicMellinKernel
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Group.Integral

set_option autoImplicit false

/-!
# The actual Mellin kernel in scaled logarithmic coordinates

The exponential Jacobian is included explicitly. These identities use
mathlib's change-of-variables theorem, not an assumed transform formula.
They preserve the original order of the two integrals. The subsequent
shear and Fubini steps require a separate integrability proof.
The identities are unconditional for Bochner integrals, whose value is
zero when not integrable. Absolute convergence for the compact amplitudes
used in the paper is supplied separately; no cancellation estimate is used.
-/

namespace EllipticFirstMoment

open MeasureTheory Set

/-- The exponential Jacobian changes exp(x(s-1)) into exp(xs). -/
theorem positiveMellinFactor_exp_jacobian (x : ℝ) (s : ℂ) :
    (Real.exp x : ℂ) * positiveMellinFactor (Real.exp x) s =
      Complex.exp ((x : ℂ) * s) := by
  rw [positiveMellinFactor, Real.log_exp, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  ring

/-- The one-dimensional logarithmic Mellin substitution, with its Jacobian. -/
theorem mellin_eq_log_integral (f : ℝ → ℂ) (s : ℂ) :
    mellin f s = ∫ x : ℝ, Complex.exp ((x : ℂ) * s) * f (Real.exp x) := by
  calc
    _ = ∫ y : ℝ in Ioi 0, positiveMellinFactor y s * f y := by
      unfold mellin
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      change (y : ℂ) ^ (s - 1) • f y = positiveMellinFactor y s * f y
      rw [positiveMellinFactor_eq_cpow hy, smul_eq_mul]
    _ = ∫ x : ℝ, Real.exp x •
        (positiveMellinFactor (Real.exp x) s * f (Real.exp x)) :=
      (integral_comp_exp (fun y : ℝ => positiveMellinFactor y s * f y)).symm
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by
        change Real.exp x • (positiveMellinFactor (Real.exp x) s * f (Real.exp x)) =
          Complex.exp ((x : ℂ) * s) * f (Real.exp x)
        rw [Complex.real_smul, ← mul_assoc, positiveMellinFactor_exp_jacobian])

/-- Translate the logarithmic variable by log U. All positive scales U,
including U<1, are included. -/
theorem mellin_eq_scaled_log_integral (f : ℝ → ℂ) (s : ℂ)
    {U : ℝ} (hU : 0 < U) :
    mellin f s = ∫ x : ℝ,
      Complex.exp (((Real.log U + x : ℝ) : ℂ) * s) * f (U * Real.exp x) := by
  rw [mellin_eq_log_integral]
  calc
    _ = ∫ x : ℝ, Complex.exp (((Real.log U + x : ℝ) : ℂ) * s) *
        f (Real.exp (Real.log U + x)) :=
      (integral_add_left_eq_self
        (fun x : ℝ => Complex.exp ((x : ℂ) * s) * f (Real.exp x)) (Real.log U)).symm
    _ = _ := by simp only [Real.exp_add, Real.exp_log hU]

/-- The real cubic phase after the two positive scaling substitutions. -/
theorem young_cubic_scaled_log_phase (U V q ρ σ : ℝ) :
    2 * Real.pi * ((U * Real.exp ρ) ^ 3 / ((V * Real.exp σ) * q)) =
      (2 * Real.pi * U ^ 3 / (V * q)) * Real.exp (3 * ρ - σ) := by
  have h3 : Real.exp (3 * ρ) = Real.exp ρ ^ 3 := by
    simpa only [Nat.cast_ofNat] using Real.exp_nat_mul ρ 3
  rw [Real.exp_sub, h3]
  simp only [mul_pow, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Exact scaled logarithmic coordinates for the original iterated kernel.
There is no missing U,V Jacobian and no Fourier inversion constant. -/
theorem youngCubicMellinKernel_eq_scaled_log_integral
    (F : ℝ × ℝ → ℂ) {U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    (q : ℚ) (s₁ s₂ : ℂ) :
    youngCubicMellinKernel F U V q s₁ s₂ =
      ∫ ρ : ℝ, ∫ σ : ℝ,
        Complex.exp
          ((((Real.log U + ρ : ℝ) : ℂ) * s₁) +
            (((Real.log V + σ : ℝ) : ℂ) * s₂)) *
          Complex.exp
            ((((2 * Real.pi * U ^ 3 / (V * (q : ℝ))) *
              Real.exp (3 * ρ - σ) : ℝ) : ℂ) * Complex.I) *
          F (Real.exp ρ, Real.exp σ) := by
  rw [youngCubicMellinKernel_eq_mellin,
    mellin_eq_scaled_log_integral _ _ hU]
  apply integral_congr_ae
  filter_upwards [] with ρ
  rw [mellin_eq_scaled_log_integral _ _ hV, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with σ
  rw [mul_div_cancel_left₀ _ hU.ne', mul_div_cancel_left₀ _ hV.ne',
    young_cubic_scaled_log_phase]
  rw [Complex.exp_add]
  ring

/-- On the central lines the two scale factors are exactly sqrt(U)sqrt(V),
and the remaining scale factor is a unit-modulus complex exponential. -/
theorem young_central_log_factors {U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    (ρ σ t₁ t₂ phase : ℝ) :
    Complex.exp
        ((((Real.log U + ρ : ℝ) : ℂ) * ((1 / 2 : ℂ) + (t₁ : ℂ) * Complex.I)) +
          (((Real.log V + σ : ℝ) : ℂ) * ((1 / 2 : ℂ) + (t₂ : ℂ) * Complex.I))) *
        Complex.exp ((phase : ℂ) * Complex.I) =
      ((Real.sqrt U * Real.sqrt V : ℝ) : ℂ) *
        Complex.exp (((t₁ * Real.log U + t₂ * Real.log V : ℝ) : ℂ) * Complex.I) *
        (Real.exp ((ρ + σ) / 2) : ℂ) *
        Complex.exp (((phase + t₁ * ρ + t₂ * σ : ℝ) : ℂ) * Complex.I) := by
  have hsU : (Real.sqrt U : ℂ) = Complex.exp ((Real.log U : ℂ) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hU, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hsV : (Real.sqrt V : ℂ) = Complex.exp ((Real.log V : ℂ) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hV, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [Complex.ofReal_mul, hsU, hsV, Complex.ofReal_exp]
  simp only [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The exact two-variable logarithmic kernel on the central lines.
This retains the original iterated order; no Fubini step is hidden. -/
theorem youngCubicMellinKernel_central_log_integral
    (F : ℝ × ℝ → ℂ) {U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    (q : ℚ) (t₁ t₂ : ℝ) :
    youngCubicMellinKernel F U V q
        ((1 / 2 : ℂ) + (t₁ : ℂ) * Complex.I)
        ((1 / 2 : ℂ) + (t₂ : ℂ) * Complex.I) =
      (((Real.sqrt U * Real.sqrt V : ℝ) : ℂ) *
        Complex.exp (((t₁ * Real.log U + t₂ * Real.log V : ℝ) : ℂ) * Complex.I)) *
        (∫ ρ : ℝ, ∫ σ : ℝ, (Real.exp ((ρ + σ) / 2) : ℂ) *
          Complex.exp
            (((((2 * Real.pi * U ^ 3 / (V * (q : ℝ))) *
              Real.exp (3 * ρ - σ)) + t₁ * ρ + t₂ * σ : ℝ) : ℂ) * Complex.I) *
          F (Real.exp ρ, Real.exp σ)) := by
  rw [youngCubicMellinKernel_eq_scaled_log_integral F hU hV]
  simp_rw [young_central_log_factors hU hV]
  calc
    _ = ∫ ρ : ℝ, ∫ σ : ℝ,
        (((Real.sqrt U * Real.sqrt V : ℝ) : ℂ) *
          Complex.exp (((t₁ * Real.log U + t₂ * Real.log V : ℝ) : ℂ) * Complex.I)) *
          ((Real.exp ((ρ + σ) / 2) : ℂ) *
            Complex.exp
              (((((2 * Real.pi * U ^ 3 / (V * (q : ℝ))) *
                Real.exp (3 * ρ - σ)) + t₁ * ρ + t₂ * σ : ℝ) : ℂ) * Complex.I) *
            F (Real.exp ρ, Real.exp σ)) := by
      apply integral_congr_ae
      filter_upwards [] with ρ
      apply integral_congr_ae
      filter_upwards [] with σ
      ring
    _ = _ := by simp only [integral_const_mul]

theorem young_central_log_scale_norm (U V t₁ t₂ : ℝ) :
    ‖(((Real.sqrt U * Real.sqrt V : ℝ) : ℂ) *
        Complex.exp (((t₁ * Real.log U + t₂ * Real.log V : ℝ) : ℂ) * Complex.I))‖ =
      Real.sqrt U * Real.sqrt V := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg U) (Real.sqrt_nonneg V))]

#print axioms positiveMellinFactor_exp_jacobian
#print axioms mellin_eq_log_integral
#print axioms mellin_eq_scaled_log_integral
#print axioms young_cubic_scaled_log_phase
#print axioms youngCubicMellinKernel_eq_scaled_log_integral
#print axioms young_central_log_factors
#print axioms youngCubicMellinKernel_central_log_integral
#print axioms young_central_log_scale_norm

end EllipticFirstMoment
