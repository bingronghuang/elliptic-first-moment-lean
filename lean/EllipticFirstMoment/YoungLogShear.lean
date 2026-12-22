import EllipticFirstMoment.YoungLogTransform
import EllipticFirstMoment.YoungLogAmplitude
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false

/-!
# The actual logarithmic shear in the central-line Mellin kernel

Continuity and support in a fixed positive box imply compact support and
absolute integrability for both logarithmic integrands. The shear identity
then uses Fubini, translation of the first variable, and Fubini again.
The transformed phase is alpha exp(3a) + t1 a + (t1/3+t2)b, and the
transformed amplitude is exactly `YoungLog.amplitude`.

No integrability or change-of-variables identity is assumed as an input.
This file proves no oscillatory integral estimate.
-/

namespace EllipticFirstMoment

open MeasureTheory Set

namespace YoungLog

noncomputable def logSupportBox (L : ℝ) : Set (ℝ × ℝ) :=
  Icc (-Real.log L) (Real.log L) ×ˢ Icc (-Real.log L) (Real.log L)

/-- The central-line integrand before the shear, with the scale factors removed. -/
noncomputable def logIntegrand (F : ℝ × ℝ → ℂ) (α t₁ t₂ : ℝ)
    (z : ℝ × ℝ) : ℂ :=
  (Real.exp ((z.1 + z.2) / 2) : ℂ) *
    Complex.exp
      (((α * Real.exp (3 * z.1 - z.2) + t₁ * z.1 + t₂ * z.2 : ℝ) : ℂ) *
        Complex.I) *
    F (Real.exp z.1, Real.exp z.2)

/-- The exact sheared integrand, using the amplitude whose derivative bounds
are established in `YoungLogAmplitude`. -/
noncomputable def shearedIntegrand (F : ℝ × ℝ → ℂ) (α t₁ t₂ : ℝ)
    (z : ℝ × ℝ) : ℂ :=
  Complex.exp
      (((α * Real.exp (3 * z.1) + t₁ * z.1 + (t₁ / 3 + t₂) * z.2 : ℝ) : ℂ) *
        Complex.I) *
    amplitude F z

theorem logSupportBox_isCompact (L : ℝ) : IsCompact (logSupportBox L) :=
  isCompact_Icc.prod isCompact_Icc

theorem logIntegrand_continuous {F : ℝ × ℝ → ℂ} (hF : Continuous F)
    (α t₁ t₂ : ℝ) : Continuous (logIntegrand F α t₁ t₂) := by
  unfold logIntegrand
  fun_prop

theorem shearedIntegrand_continuous {F : ℝ × ℝ → ℂ} (hF : Continuous F)
    (α t₁ t₂ : ℝ) : Continuous (shearedIntegrand F α t₁ t₂) := by
  have hamp : Continuous (amplitude F) :=
    multiplier_contDiff.continuous.mul (hF.comp coordinateMap_contDiff.continuous)
  unfold shearedIntegrand
  fun_prop

theorem logIntegrand_support_subset {L : ℝ} (hL : 1 < L)
    {F : ℝ × ℝ → ℂ} (hsupport : SupportedInPositiveBox L F)
    (α t₁ t₂ : ℝ) :
    Function.support (logIntegrand F α t₁ t₂) ⊆ logSupportBox L := by
  intro z hz
  have hFz : F (Real.exp z.1, Real.exp z.2) ≠ 0 := by
    intro hzero
    exact hz (by simp only [logIntegrand, hzero, mul_zero])
  have hbox := hsupport hFz
  have hLpos : 0 < L := zero_lt_one.trans hL
  have hlog (x : ℝ) (hx : Real.exp x ∈ Icc L⁻¹ L) :
      x ∈ Icc (-Real.log L) (Real.log L) := by
    constructor
    · have h := Real.log_le_log (inv_pos.mpr hLpos) hx.1
      simpa only [Real.log_inv, Real.log_exp] using h
    · have h := Real.log_le_log (Real.exp_pos x) hx.2
      simpa only [Real.log_exp] using h
  exact ⟨hlog z.1 hbox.1, hlog z.2 hbox.2⟩

theorem shearedIntegrand_support_subset {L : ℝ} (hL : 1 < L)
    {F : ℝ × ℝ → ℂ} (hsupport : SupportedInPositiveBox L F)
    (α t₁ t₂ : ℝ) :
    Function.support (shearedIntegrand F α t₁ t₂) ⊆ supportBox L := by
  intro z hz
  apply amplitude_support_subset hL hsupport
  intro hzero
  exact hz (by simp only [shearedIntegrand, hzero, mul_zero])

theorem logIntegrand_hasCompactSupport {L : ℝ} (hL : 1 < L)
    {F : ℝ × ℝ → ℂ} (hsupport : SupportedInPositiveBox L F)
    (α t₁ t₂ : ℝ) : HasCompactSupport (logIntegrand F α t₁ t₂) := by
  refine HasCompactSupport.intro (logSupportBox_isCompact L) ?_
  intro z hz
  by_contra h
  exact hz (logIntegrand_support_subset hL hsupport α t₁ t₂ h)

theorem shearedIntegrand_hasCompactSupport {L : ℝ} (hL : 1 < L)
    {F : ℝ × ℝ → ℂ} (hsupport : SupportedInPositiveBox L F)
    (α t₁ t₂ : ℝ) : HasCompactSupport (shearedIntegrand F α t₁ t₂) := by
  refine HasCompactSupport.intro (supportBox_isCompact L) ?_
  intro z hz
  by_contra h
  exact hz (shearedIntegrand_support_subset hL hsupport α t₁ t₂ h)

/-- Absolute integrability is derived from the actual compact support. -/
theorem logIntegrand_integrable {L : ℝ} (hL : 1 < L)
    {F : ℝ × ℝ → ℂ} (hF : Continuous F) (hsupport : SupportedInPositiveBox L F)
    (α t₁ t₂ : ℝ) :
    Integrable (logIntegrand F α t₁ t₂) (volume.prod volume) :=
  (logIntegrand_continuous hF α t₁ t₂).integrable_of_hasCompactSupport
    (logIntegrand_hasCompactSupport hL hsupport α t₁ t₂)

theorem shearedIntegrand_integrable {L : ℝ} (hL : 1 < L)
    {F : ℝ × ℝ → ℂ} (hF : Continuous F) (hsupport : SupportedInPositiveBox L F)
    (α t₁ t₂ : ℝ) :
    Integrable (shearedIntegrand F α t₁ t₂) (volume.prod volume) :=
  (shearedIntegrand_continuous hF α t₁ t₂).integrable_of_hasCompactSupport
    (shearedIntegrand_hasCompactSupport hL hsupport α t₁ t₂)

theorem logIntegrand_norm_integrable {L : ℝ} (hL : 1 < L)
    {F : ℝ × ℝ → ℂ} (hF : Continuous F) (hsupport : SupportedInPositiveBox L F)
    (α t₁ t₂ : ℝ) :
    Integrable (fun z => ‖logIntegrand F α t₁ t₂ z‖) (volume.prod volume) :=
  (logIntegrand_integrable hL hF hsupport α t₁ t₂).norm

theorem shearedIntegrand_norm_integrable {L : ℝ} (hL : 1 < L)
    {F : ℝ × ℝ → ℂ} (hF : Continuous F) (hsupport : SupportedInPositiveBox L F)
    (α t₁ t₂ : ℝ) :
    Integrable (fun z => ‖shearedIntegrand F α t₁ t₂ z‖) (volume.prod volume) :=
  (shearedIntegrand_integrable hL hF hsupport α t₁ t₂).norm

/-- The shear has determinant one; here the exact phase and amplitude are
checked pointwise before any integral is transformed. -/
theorem logIntegrand_shear (F : ℝ × ℝ → ℂ) (α t₁ t₂ a b : ℝ) :
    logIntegrand F α t₁ t₂ (a + b / 3, b) =
      shearedIntegrand F α t₁ t₂ (a, b) := by
  have hweight : ((a + b / 3) + b) / 2 = a / 2 + 2 * b / 3 := by ring
  have hcubic : 3 * (a + b / 3) - b = 3 * a := by ring
  have hphase : α * Real.exp (3 * (a + b / 3) - b) + t₁ * (a + b / 3) + t₂ * b =
      α * Real.exp (3 * a) + t₁ * a + (t₁ / 3 + t₂) * b := by
    rw [hcubic]
    ring
  dsimp only [logIntegrand, shearedIntegrand, amplitude, multiplier, coordinateMap]
  rw [hweight, hphase]
  ring

/-- Two justified applications of Fubini, with a one-dimensional translation
between them. Neither a shear formula nor integrability is a hypothesis. -/
theorem integral_log_eq_integral_sheared {L : ℝ} (hL : 1 < L)
    {F : ℝ × ℝ → ℂ} (hF : Continuous F) (hsupport : SupportedInPositiveBox L F)
    (α t₁ t₂ : ℝ) :
    (∫ ρ : ℝ, ∫ σ : ℝ, logIntegrand F α t₁ t₂ (ρ, σ)) =
      ∫ a : ℝ, ∫ b : ℝ, shearedIntegrand F α t₁ t₂ (a, b) := by
  have hlog := logIntegrand_integrable hL hF hsupport α t₁ t₂
  have hsheared := shearedIntegrand_integrable hL hF hsupport α t₁ t₂
  calc
    _ = ∫ b : ℝ, ∫ ρ : ℝ, logIntegrand F α t₁ t₂ (ρ, b) :=
      integral_integral_swap hlog
    _ = ∫ b : ℝ, ∫ a : ℝ, logIntegrand F α t₁ t₂ (a + b / 3, b) := by
      apply integral_congr_ae
      filter_upwards [] with b
      simpa only [add_comm] using
        (integral_add_left_eq_self
          (fun ρ : ℝ => logIntegrand F α t₁ t₂ (ρ, b)) (b / 3)).symm
    _ = ∫ b : ℝ, ∫ a : ℝ, shearedIntegrand F α t₁ t₂ (a, b) := by
      apply integral_congr_ae
      filter_upwards [] with b
      apply integral_congr_ae
      filter_upwards [] with a
      exact logIntegrand_shear F α t₁ t₂ a b
    _ = _ := (integral_integral_swap
      (f := fun a b : ℝ => shearedIntegrand F α t₁ t₂ (a, b)) hsheared).symm

#print axioms logSupportBox
#print axioms logIntegrand
#print axioms shearedIntegrand
#print axioms logSupportBox_isCompact
#print axioms logIntegrand_continuous
#print axioms shearedIntegrand_continuous
#print axioms logIntegrand_support_subset
#print axioms shearedIntegrand_support_subset
#print axioms logIntegrand_hasCompactSupport
#print axioms shearedIntegrand_hasCompactSupport
#print axioms logIntegrand_integrable
#print axioms shearedIntegrand_integrable
#print axioms logIntegrand_norm_integrable
#print axioms shearedIntegrand_norm_integrable
#print axioms logIntegrand_shear
#print axioms integral_log_eq_integral_sheared

end YoungLog

/-- The original central-line Mellin kernel after the actual logarithmic shear.
All scale factors and the frequency t1/3+t2 are retained. -/
theorem youngCubicMellinKernel_central_sheared_integral
    {L : ℝ} (hL : 1 < L) {F : ℝ × ℝ → ℂ} (hF : Continuous F)
    (hsupport : SupportedInPositiveBox L F)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (q : ℚ) (t₁ t₂ : ℝ) :
    youngCubicMellinKernel F U V q
        ((1 / 2 : ℂ) + (t₁ : ℂ) * Complex.I)
        ((1 / 2 : ℂ) + (t₂ : ℂ) * Complex.I) =
      (((Real.sqrt U * Real.sqrt V : ℝ) : ℂ) *
        Complex.exp (((t₁ * Real.log U + t₂ * Real.log V : ℝ) : ℂ) * Complex.I)) *
        (∫ a : ℝ, ∫ b : ℝ,
          Complex.exp
            (((((2 * Real.pi * U ^ 3 / (V * (q : ℝ))) * Real.exp (3 * a)) +
              t₁ * a + (t₁ / 3 + t₂) * b : ℝ) : ℂ) * Complex.I) *
            YoungLog.amplitude F (a, b)) := by
  rw [youngCubicMellinKernel_central_log_integral F hU hV]
  exact congrArg
    (fun z : ℂ =>
      (((Real.sqrt U * Real.sqrt V : ℝ) : ℂ) *
        Complex.exp (((t₁ * Real.log U + t₂ * Real.log V : ℝ) : ℂ) * Complex.I)) * z)
    (YoungLog.integral_log_eq_integral_sheared hL hF hsupport
      (2 * Real.pi * U ^ 3 / (V * (q : ℝ))) t₁ t₂)

#print axioms youngCubicMellinKernel_central_sheared_integral

end EllipticFirstMoment
