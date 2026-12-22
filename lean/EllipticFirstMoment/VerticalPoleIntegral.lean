import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Symmetric vertical integrals of a simple pole

The pole term is not assumed absolutely integrable on an infinite vertical
line. Its finite symmetric integral is evaluated through the actual real
and imaginary parts. The two limits on opposite sides of the pole give
the factor 2π in the dt normalization. Multiplication by I converts this
to the usual complex contour normalization 2πi.

These are ingredients for the principal-character contour, not an
assertion of the long first moment or of its residue estimate.
Development source awaiting serial compilation and axiom audit.
-/

namespace EllipticFirstMoment

open MeasureTheory Filter
open scoped Topology

theorem vertical_pole_inverse_decomposition (c t : ℝ) :
    ((c : ℂ) + (t : ℂ) * Complex.I)⁻¹ =
      ((c / (c ^ 2 + t ^ 2) : ℝ) : ℂ) -
        ((t / (c ^ 2 + t ^ 2) : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;>
    simp only [Complex.inv_re, Complex.inv_im, Complex.normSq_add_mul_I,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, one_mul,
      add_zero, zero_add, sub_zero, zero_sub, neg_div]

/-- The finite symmetric integral is valid for every real truncation T.
No infinite-line integrability hypothesis is used. -/
theorem vertical_pole_inverse_truncated {c : ℝ} (hc : c ≠ 0) (T : ℝ) :
    (∫ t : ℝ in -T..T, ((c : ℂ) + (t : ℂ) * Complex.I)⁻¹) =
      ((2 * Real.arctan (T / c) : ℝ) : ℂ) := by
  have hden (t : ℝ) : c ^ 2 + t ^ 2 ≠ 0 := by
    have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
    nlinarith [sq_nonneg t]
  have hcont : Continuous (fun t : ℝ => c ^ 2 + t ^ 2) :=
    (continuous_const : Continuous (fun _ : ℝ => c ^ 2)).add (continuous_id.pow 2)
  have hr : Continuous (fun t : ℝ => c / (c ^ 2 + t ^ 2)) :=
    (continuous_const : Continuous (fun _ : ℝ => c)).div hcont hden
  have hi : Continuous (fun t : ℝ => t / (c ^ 2 + t ^ 2)) :=
    continuous_id.div hcont hden
  have hrC : Continuous (fun t : ℝ => ((c / (c ^ 2 + t ^ 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp hr
  have hiC : Continuous (fun t : ℝ =>
      ((t / (c ^ 2 + t ^ 2) : ℝ) : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp hi).mul continuous_const
  simp_rw [vertical_pole_inverse_decomposition]
  rw [intervalIntegral.integral_sub (hrC.intervalIntegrable (-T) T)
    (hiC.intervalIntegrable (-T) T), intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    integral_div_sq_add_sq, integral_id_div_sq_add_sq hc]
  simp [neg_sq, neg_div, Real.arctan_neg, two_mul]

theorem vertical_pole_inverse_tendsto_of_pos {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℝ =>
      ∫ t : ℝ in -T..T, ((c : ℂ) + (t : ℂ) * Complex.I)⁻¹)
      atTop (𝓝 (Real.pi : ℂ)) := by
  have harg : Tendsto (fun T : ℝ => T / c) atTop atTop :=
    tendsto_id.atTop_div_const hc
  have hat : Tendsto (fun T : ℝ => Real.arctan (T / c))
      atTop (𝓝 (Real.pi / 2)) :=
    (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp harg
  have hcast := (Complex.continuous_ofReal.tendsto (2 * (Real.pi / 2))).comp
    (hat.const_mul 2)
  have hlim : ((2 * (Real.pi / 2) : ℝ) : ℂ) = (Real.pi : ℂ) := by
    push_cast
    ring
  simpa only [vertical_pole_inverse_truncated hc.ne', hlim, Function.comp_def] using hcast

theorem vertical_pole_inverse_tendsto_of_neg {c : ℝ} (hc : c < 0) :
    Tendsto (fun T : ℝ =>
      ∫ t : ℝ in -T..T, ((c : ℂ) + (t : ℂ) * Complex.I)⁻¹)
      atTop (𝓝 (-(Real.pi : ℂ))) := by
  have harg : Tendsto (fun T : ℝ => T / c) atTop atBot :=
    tendsto_id.atTop_div_const_of_neg hc
  have hat : Tendsto (fun T : ℝ => Real.arctan (T / c))
      atTop (𝓝 (-(Real.pi / 2))) :=
    (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp harg
  have hcast := (Complex.continuous_ofReal.tendsto (2 * (-(Real.pi / 2)))).comp
    (hat.const_mul 2)
  have hlim : ((2 * (-(Real.pi / 2)) : ℝ) : ℂ) = -(Real.pi : ℂ) := by
    push_cast
    ring
  simpa only [vertical_pole_inverse_truncated hc.ne, hlim, Function.comp_def] using hcast

/-- On the right of s=1 the pole contributes +πr to the symmetric dt
integral. This is a limit of finite integrals, not a Bochner integral. -/
theorem vertical_simple_pole_tendsto_right {a : ℝ} (ha : 1 < a) (r : ℂ) :
    Tendsto (fun T : ℝ => ∫ t : ℝ in -T..T,
      r / ((a : ℂ) + (t : ℂ) * Complex.I - 1))
      atTop (𝓝 (r * (Real.pi : ℂ))) := by
  have heq (t : ℝ) : (a : ℂ) + (t : ℂ) * Complex.I - 1 =
      ((a - 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by push_cast; ring
  simpa only [heq, div_eq_mul_inv, intervalIntegral.integral_const_mul] using
    (vertical_pole_inverse_tendsto_of_pos (sub_pos.mpr ha)).const_mul r

/-- On the left of s=1 the same symmetric dt integral contributes −πr. -/
theorem vertical_simple_pole_tendsto_left {a : ℝ} (ha : a < 1) (r : ℂ) :
    Tendsto (fun T : ℝ => ∫ t : ℝ in -T..T,
      r / ((a : ℂ) + (t : ℂ) * Complex.I - 1))
      atTop (𝓝 (-(r * (Real.pi : ℂ)))) := by
  have heq (t : ℝ) : (a : ℂ) + (t : ℂ) * Complex.I - 1 =
      ((a - 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by push_cast; ring
  simpa only [heq, div_eq_mul_inv, intervalIntegral.integral_const_mul, mul_neg] using
    (vertical_pole_inverse_tendsto_of_neg (sub_neg.mpr ha)).const_mul r

/-- The difference of the right and left pole integrals has the exact
2πr limit. The rectangle argument will use this limit before discarding
the horizontal edges of the original Mellin integrand. -/
theorem vertical_simple_pole_difference_tendsto {a b : ℝ}
    (ha : a < 1) (hb : 1 < b) (r : ℂ) :
    Tendsto (fun T : ℝ =>
      (∫ t : ℝ in -T..T, r / ((b : ℂ) + (t : ℂ) * Complex.I - 1)) -
        (∫ t : ℝ in -T..T, r / ((a : ℂ) + (t : ℂ) * Complex.I - 1)))
      atTop (𝓝 (2 * (Real.pi : ℂ) * r)) := by
  convert (vertical_simple_pole_tendsto_right hb r).sub
    (vertical_simple_pole_tendsto_left ha r) using 1 <;> ring

#print axioms vertical_pole_inverse_decomposition
#print axioms vertical_pole_inverse_truncated
#print axioms vertical_pole_inverse_tendsto_of_pos
#print axioms vertical_pole_inverse_tendsto_of_neg
#print axioms vertical_simple_pole_tendsto_right
#print axioms vertical_simple_pole_tendsto_left
#print axioms vertical_simple_pole_difference_tendsto

end EllipticFirstMoment
