import EllipticFirstMoment.YoungLogShear
import EllipticFirstMoment.YoungLogOscillation
import EllipticFirstMoment.YoungTransverseAmplitude

set_option autoImplicit false

/-!
# The compact central-line cubic Mellin estimate

The exact kernel is reduced to the actual transverse integral and the proved
one-dimensional logarithmic oscillation estimate. The phase ratio includes
both signs of q and every positive scale. Derivative bounds and constants
are chosen before the amplitude and all frequencies.

Development source: not certified until its complete dependency chain builds.
-/

namespace EllipticFirstMoment

open MeasureTheory Set
open scoped Interval ContDiff

/-- Split the actual sheared phase into the longitudinal and transverse phases. -/
theorem young_sheared_exponential_split (α t₁ t₂ a b : ℝ) :
    Complex.exp
      (((α * Real.exp (3 * a) + t₁ * a + (t₁ / 3 + t₂) * b : ℝ) : ℂ) *
        Complex.I) =
      youngLogExponential α t₁ a * YoungTransverse.oscillator (t₁ / 3 + t₂) b := by
  unfold youngLogExponential youngLogPhase YoungTransverse.oscillator
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Pull out the longitudinal phase; the transverse amplitude is the actual
integral defined in `YoungTransverseAmplitude`. -/
theorem young_sheared_inner_integral (F : ℝ × ℝ → ℂ) (α t₁ t₂ a : ℝ) :
    (∫ b : ℝ, Complex.exp
      (((α * Real.exp (3 * a) + t₁ * a + (t₁ / 3 + t₂) * b : ℝ) : ℂ) *
        Complex.I) * YoungLog.amplitude F (a, b)) =
      youngLogExponential α t₁ a * YoungTransverse.amplitudeIntegral F (t₁ / 3 + t₂) a := by
  simp_rw [young_sheared_exponential_split, mul_assoc]
  exact integral_const_mul _ _

/-- The fixed gap in the horizontal support removes every omitted endpoint. -/
theorem young_longitudinal_integral_eq_interval {L : ℝ} (hL : 1 < L)
    {F : ℝ × ℝ → ℂ} (hsupport : SupportedInPositiveBox L F) (α t τ : ℝ) :
    (∫ a : ℝ, youngLogExponential α t a * YoungTransverse.amplitudeIntegral F τ a) =
      ∫ a in -YoungTransverse.horizontalRadius L..YoungTransverse.horizontalRadius L,
        youngLogExponential α t a * YoungTransverse.amplitudeIntegral F τ a := by
  symm
  apply intervalIntegral.integral_eq_integral_of_support_subset
  intro a ha
  have hn : YoungTransverse.amplitudeIntegral F τ a ≠ 0 := by
    intro hzero
    exact ha (by simp only [hzero, mul_zero])
  have hbox : a ∈ Icc (-(4 * Real.log L / 3)) (4 * Real.log L / 3) := by
    by_contra h
    apply hn
    rw [← YoungTransverse.amplitudeIntegralDerivative_zero F τ]
    exact YoungTransverse.amplitudeIntegralDerivative_eq_zero_off_left hL hsupport τ 0 h
  constructor <;> dsimp [YoungTransverse.horizontalRadius] <;> linarith [hbox.1, hbox.2]

/-- The actual kernel, including its scale phase, is an interval integral of
the precise amplitude to which the oscillation estimate applies. -/
theorem youngCubicMellinKernel_eq_transverse_interval
    {L : ℝ} (hL : 1 < L) {F : ℝ × ℝ → ℂ} (hF : Continuous F)
    (hsupport : SupportedInPositiveBox L F)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (q : ℚ) (t₁ t₂ : ℝ) :
    youngCubicMellinKernel F U V q
      ((1 / 2 : ℂ) + (t₁ : ℂ) * Complex.I)
      ((1 / 2 : ℂ) + (t₂ : ℂ) * Complex.I) =
      (((Real.sqrt U * Real.sqrt V : ℝ) : ℂ) *
        Complex.exp (((t₁ * Real.log U + t₂ * Real.log V : ℝ) : ℂ) * Complex.I)) *
      (∫ a in -YoungTransverse.horizontalRadius L..YoungTransverse.horizontalRadius L,
        youngLogExponential (2 * Real.pi * U ^ 3 / (V * (q : ℝ))) t₁ a *
          YoungTransverse.amplitudeIntegral F (t₁ / 3 + t₂) a) := by
  rw [youngCubicMellinKernel_central_sheared_integral hL hF hsupport hU hV]
  simp_rw [young_sheared_inner_integral]
  rw [young_longitudinal_integral_eq_interval hL hsupport]

/-- Absolute value of the signed cubic phase, with its exact 2 pi factor. -/
theorem young_cubic_phase_abs {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (q : ℚ) :
    |2 * Real.pi * U ^ 3 / (V * (q : ℝ))| =
      2 * Real.pi * (U ^ 3 / (V * |(q : ℝ)|)) := by
  rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi * U ^ 3),
    abs_mul, abs_of_pos hV]
  ring

/-- A fixed numerical constant absorbs 2 pi uniformly in 0<eta<=1. -/
theorem young_cubic_phase_profile {U V η : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hη : 0 < η) (hη₁ : η ≤ 1) (q : ℚ) :
    (1 + |2 * Real.pi * U ^ 3 / (V * (q : ℝ))|) ^ (1 / 2 + η) ≤
      (1 + 2 * Real.pi) ^ 2 *
        (1 + U ^ 3 / (V * |(q : ℝ)|)) ^ (1 / 2 + η) := by
  rw [young_cubic_phase_abs hU hV]
  let R := U ^ 3 / (V * |(q : ℝ)|)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hp : 0 ≤ (1 / 2 : ℝ) + η := by linarith
  have hK : 1 ≤ 1 + 2 * Real.pi := by linarith [Real.pi_pos]
  have hK0 : 0 ≤ 1 + 2 * Real.pi := le_trans zero_le_one hK
  calc
    (1 + 2 * Real.pi * R) ^ (1 / 2 + η) ≤
        ((1 + 2 * Real.pi) * (1 + R)) ^ (1 / 2 + η) :=
      Real.rpow_le_rpow (by positivity) (by nlinarith [Real.pi_pos]) hp
    _ = (1 + 2 * Real.pi) ^ (1 / 2 + η) * (1 + R) ^ (1 / 2 + η) :=
      Real.mul_rpow hK0 (by positivity)
    _ ≤ (1 + 2 * Real.pi) ^ 2 * (1 + R) ^ (1 / 2 + η) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
      simpa only [Real.rpow_two] using
        Real.rpow_le_rpow_of_exponent_le hK (show (1 / 2 : ℝ) + η ≤ 2 by linarith)

/-- The finite-order central-line estimate. It is uniform in eta in (0,1];
only four derivatives of the normalized amplitude enter its constant. -/
theorem youngCubicMellinKernel_compact_bound (L : ℝ) (hL : 1 < L) :
    ∃ C : ℝ, 0 < C ∧
      ∀ F : ℝ × ℝ → ℂ, ContDiff ℝ ∞ F → SupportedInPositiveBox L F →
      ∀ M : ℝ, 0 ≤ M →
        (∀ n : ℕ, n ≤ 4 → ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ n F z‖ ≤ M) →
      ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∀ U V : ℝ, 0 < U → 0 < V → ∀ q : ℚ, q ≠ 0 → ∀ t₁ t₂ : ℝ,
        ‖youngCubicMellinKernel F U V q
          ((1 / 2 : ℂ) + (t₁ : ℂ) * Complex.I)
          ((1 / 2 : ℂ) + (t₂ : ℂ) * Complex.I)‖ ≤
          C * M * Real.sqrt U * Real.sqrt V *
            (1 + U ^ 3 / (V * |(q : ℝ)|)) ^ (1 / 2 + η) *
              (1 + |t₁|) ^ (-1 - η) * (1 + |t₁ / 3 + t₂|) ^ (-2 : ℝ) := by
  obtain ⟨C_T, hC_T, hTransverse⟩ := YoungTransverse.amplitudeIntegral_oscillation_data L hL
  obtain ⟨C_A, hC_A, hOscillation⟩ := YoungLogOscillation.exists_log_oscillation_bound
    (YoungTransverse.horizontalRadius L) (YoungTransverse.horizontalRadius_pos hL)
  refine ⟨C_A * C_T * (1 + 2 * Real.pi) ^ 2, by positivity, ?_⟩
  intro F hF hsupport M hM hderiv η hη hη₁ U V hU hV q _hq t₁ t₂
  let τ := t₁ / 3 + t₂
  let α := 2 * Real.pi * U ^ 3 / (V * (q : ℝ))
  let f := YoungTransverse.amplitudeIntegral F τ
  let B := C_T * M / (1 + |τ|) ^ 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨hf, _hsf, hleft, hright, hleft', hright', hb⟩ :=
    hTransverse F hF hsupport M hM hderiv τ
  have hI : ‖∫ a in -YoungTransverse.horizontalRadius L..YoungTransverse.horizontalRadius L,
      youngLogExponential α t₁ a * f a‖ ≤
        C_A * B * (1 + |α|) ^ (1 / 2 + η) * (1 + |t₁|) ^ (-1 - η) :=
    hOscillation α t₁ η B hη hη₁ hB f hf
      (fun a _ => (hb a).1) (fun a _ => (hb a).2.1) (fun a _ => (hb a).2.2)
      hleft hright hleft' hright'
  have hprofile := young_cubic_phase_profile hU hV hη hη₁ q
  have hphasebound : ‖∫ a in -YoungTransverse.horizontalRadius L..YoungTransverse.horizontalRadius L,
      youngLogExponential α t₁ a * f a‖ ≤
        C_A * B * ((1 + 2 * Real.pi) ^ 2 *
          (1 + U ^ 3 / (V * |(q : ℝ)|)) ^ (1 / 2 + η)) *
            (1 + |t₁|) ^ (-1 - η) := by
    apply hI.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hprofile (mul_nonneg hC_A.le hB)) (by positivity)
  have htransversePower : (1 + |τ|) ^ (-2 : ℝ) = 1 / (1 + |τ|) ^ (2 : ℕ) := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num,
      Real.rpow_neg (by positivity : 0 ≤ 1 + |τ|), Real.rpow_two]
    simp only [one_div]
  rw [youngCubicMellinKernel_eq_transverse_interval hL hF.continuous hsupport hU hV,
    norm_mul, young_central_log_scale_norm]
  calc
    _ ≤ (Real.sqrt U * Real.sqrt V) *
        (C_A * B * ((1 + 2 * Real.pi) ^ 2 *
          (1 + U ^ 3 / (V * |(q : ℝ)|)) ^ (1 / 2 + η)) *
            (1 + |t₁|) ^ (-1 - η)) :=
      mul_le_mul_of_nonneg_left hphasebound (by positivity)
    _ = _ := by
      change _ = (C_A * C_T * (1 + 2 * Real.pi) ^ 2) * M * Real.sqrt U * Real.sqrt V *
        (1 + U ^ 3 / (V * |(q : ℝ)|)) ^ (1 / 2 + η) *
          (1 + |t₁|) ^ (-1 - η) * (1 + |τ|) ^ (-2 : ℝ)
      rw [htransversePower]
      dsimp only [B]
      ring

/-- The formerly explicit compact-kernel proposition is discharged by the
independent integral proof above. This is not an arithmetic moment theorem. -/
theorem youngCubicMellinKernelInput_proved : YoungCubicMellinKernelInput := by
  intro η L hη hη₁ hL
  obtain ⟨C, hC, hbound⟩ := youngCubicMellinKernel_compact_bound L hL
  refine ⟨4, C, hC, ?_⟩
  intro F hF hsupport M hM hderiv U V hU hV q hq t₁ t₂
  exact hbound F hF hsupport M hM hderiv η hη hη₁ U V hU hV q hq t₁ t₂

#print axioms young_sheared_exponential_split
#print axioms young_sheared_inner_integral
#print axioms young_longitudinal_integral_eq_interval
#print axioms youngCubicMellinKernel_eq_transverse_interval
#print axioms young_cubic_phase_abs
#print axioms young_cubic_phase_profile
#print axioms youngCubicMellinKernel_compact_bound
#print axioms youngCubicMellinKernelInput_proved

end EllipticFirstMoment
