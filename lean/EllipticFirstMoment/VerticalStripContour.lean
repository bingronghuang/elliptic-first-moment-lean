import EllipticFirstMoment.RawMellinVerticalBound
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false
set_option maxHeartbeats 800000

/-!
# A proved contour-shift criterion on a fixed vertical strip

The horizontal sides are estimated by their lengths times a common
decaying bound. The vertical sides converge by actual integrability.
The resulting equality follows by taking limits in Cauchy's rectangle
identity. No contour-shift equality is assumed.

New file, awaiting root-controlled compilation.
-/

namespace EllipticFirstMoment

open MeasureTheory Set Filter
open scoped Topology

theorem transverseWeight_tendsto_zero :
    Tendsto RawMellin.transverseWeight atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => 1 + |t|) atTop atTop :=
    tendsto_atTop_mono (fun t => by
      change t ≤ 1 + |t|
      exact (le_abs_self t).trans (le_add_of_nonneg_left (by norm_num))) tendsto_id
  have hweight : RawMellin.transverseWeight =
      (fun t : ℝ => (1 + |t|) ^ (-2 : ℝ)) := by
    funext t
    simp only [RawMellin.transverseWeight,
      Real.rpow_neg (show 0 ≤ 1 + |t| by positivity), Real.rpow_two]
  rw [hweight]
  simpa only [Function.comp_def] using
    (_root_.tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp ht

theorem vertical_integrable_of_transverse_bound {f : ℂ → ℂ}
    (hf : Continuous f) {σ C : ℝ}
    (hb : ∀ t : ℝ, ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      C * RawMellin.transverseWeight t) :
    Integrable (fun t : ℝ => f ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  apply (RawMellin.transverseWeight_integrable_and_bound.1.const_mul C).mono'
  · exact (hf.comp (by fun_prop)).aestronglyMeasurable
  · exact Eventually.of_forall hb

theorem horizontal_integral_norm_le_of_strip_bound {f : ℂ → ℂ}
    {a b C : ℝ} (hab : a ≤ b)
    (hb : ∀ σ ∈ Icc a b, ∀ t : ℝ,
      ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * RawMellin.transverseWeight t)
    (t : ℝ) :
    ‖∫ σ : ℝ in a..b, f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      C * RawMellin.transverseWeight t * |b - a| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro σ hσ
  rw [uIoc_of_le hab] at hσ
  exact hb σ ⟨hσ.1.le, hσ.2⟩ t

theorem horizontal_integral_tendsto_zero_of_strip_bound {f : ℂ → ℂ}
    {a b C : ℝ} (hab : a ≤ b)
    (hb : ∀ σ ∈ Icc a b, ∀ t : ℝ,
      ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * RawMellin.transverseWeight t) :
    Tendsto (fun t : ℝ => ∫ σ : ℝ in a..b,
      f ((σ : ℂ) + (t : ℂ) * Complex.I)) atTop (𝓝 0) := by
  apply squeeze_zero_norm (horizontal_integral_norm_le_of_strip_bound hab hb)
  simpa only [mul_zero, zero_mul] using
    (transverseWeight_tendsto_zero.const_mul C).mul_const |b - a|

theorem horizontal_integral_neg_tendsto_zero_of_strip_bound {f : ℂ → ℂ}
    {a b C : ℝ} (hab : a ≤ b)
    (hb : ∀ σ ∈ Icc a b, ∀ t : ℝ,
      ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * RawMellin.transverseWeight t) :
    Tendsto (fun t : ℝ => ∫ σ : ℝ in a..b,
      f ((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
  have hnorm (t : ℝ) :
      ‖∫ σ : ℝ in a..b, f ((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)‖ ≤
        C * RawMellin.transverseWeight t * |b - a| := by
    simpa only [RawMellin.transverseWeight, abs_neg] using
      horizontal_integral_norm_le_of_strip_bound hab hb (-t)
  apply squeeze_zero_norm hnorm
  simpa only [mul_zero, zero_mul] using
    (transverseWeight_tendsto_zero.const_mul C).mul_const |b - a|

theorem vertical_integral_eq_of_strip_bound {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {a b C : ℝ} (hab : a ≤ b)
    (hb : ∀ σ ∈ Icc a b, ∀ t : ℝ,
      ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * RawMellin.transverseWeight t) :
    (∫ t : ℝ, f ((a : ℂ) + (t : ℂ) * Complex.I)) =
      ∫ t : ℝ, f ((b : ℂ) + (t : ℂ) * Complex.I) := by
  have hinta := vertical_integrable_of_transverse_bound hf.continuous (hb a ⟨le_rfl, hab⟩)
  have hintb := vertical_integrable_of_transverse_bound hf.continuous (hb b ⟨hab, le_rfl⟩)
  have hla := intervalIntegral_tendsto_integral hinta tendsto_neg_atTop_atBot tendsto_id
  have hlb := intervalIntegral_tendsto_integral hintb tendsto_neg_atTop_atBot tendsto_id
  have hht := horizontal_integral_tendsto_zero_of_strip_bound hab hb
  have hhb := horizontal_integral_neg_tendsto_zero_of_strip_bound hab hb
  let B : ℝ → ℂ := fun T =>
    (∫ σ : ℝ in a..b, f ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
      (∫ σ : ℝ in a..b, f ((σ : ℂ) + (T : ℂ) * Complex.I)) +
      Complex.I * (∫ t : ℝ in -T..T, f ((b : ℂ) + (t : ℂ) * Complex.I)) -
      Complex.I * (∫ t : ℝ in -T..T, f ((a : ℂ) + (t : ℂ) * Complex.I))
  have hB (T : ℝ) : B T = 0 := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
      f ((a : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
      ((b : ℂ) + (T : ℂ) * Complex.I) ∅ countable_empty
      hf.continuous.continuousOn (fun z hz => hf z)
    simpa only [B, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one,
      zero_add, smul_eq_mul] using h
  have hlim : Tendsto B atTop
      (𝓝 (Complex.I * (∫ t : ℝ, f ((b : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I * (∫ t : ℝ, f ((a : ℂ) + (t : ℂ) * Complex.I)))) := by
    simpa [B] using
      ((hhb.sub hht).add (hlb.const_mul Complex.I)).sub (hla.const_mul Complex.I)
  have hz : Tendsto B atTop (𝓝 0) := by
    exact (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (𝓝 0)).congr'
      (Eventually.of_forall (fun T => (hB T).symm))
  have heq := sub_eq_zero.mp (tendsto_nhds_unique hlim hz)
  exact (mul_left_cancel₀ Complex.I_ne_zero heq).symm

#print axioms transverseWeight_tendsto_zero
#print axioms vertical_integrable_of_transverse_bound
#print axioms horizontal_integral_norm_le_of_strip_bound
#print axioms horizontal_integral_tendsto_zero_of_strip_bound
#print axioms horizontal_integral_neg_tendsto_zero_of_strip_bound
#print axioms vertical_integral_eq_of_strip_bound

end EllipticFirstMoment
