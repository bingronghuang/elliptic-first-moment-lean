import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries
import Mathlib.Logic.Equiv.Fin.Basic
import EllipticFirstMoment.PrimeFourier

/-! Scaling and arithmetic-progression Poisson summation with the paper's
positive finite Fourier character. No Poisson statement is assumed. -/

namespace EllipticFirstMoment

open scoped SchwartzMap FourierTransform BigOperators
open MeasureTheory

theorem schwartz_summable_int (f : 𝓢(ℝ, ℂ)) : Summable (fun n : ℤ => f n) := by
  exact summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2))
    ((f.isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)

noncomputable def scaledSchwartz (f : 𝓢(ℝ, ℂ)) (c : ℝ) (hc : 0 < c) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLM ℂ (g := fun x : ℝ => c * x) (by fun_prop)
    (by
      refine ⟨1, c⁻¹, ?_⟩
      intro x
      rw [pow_one, norm_mul, Real.norm_eq_abs c, abs_of_pos hc]
      calc
        ‖x‖ = c⁻¹ * (c * ‖x‖) := by field_simp
        _ ≤ c⁻¹ * (1 + c * ‖x‖) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hc.le)) f

@[simp] theorem scaledSchwartz_apply (f : 𝓢(ℝ, ℂ)) (c : ℝ) (hc : 0 < c) (x : ℝ) :
    scaledSchwartz f c hc x = f (c * x) := rfl

theorem fourier_scaledSchwartz (f : 𝓢(ℝ, ℂ)) (c : ℝ) (hc : 0 < c) (h : ℝ) :
    𝓕 (scaledSchwartz f c hc) h = (c⁻¹ : ℂ) * 𝓕 f (h / c) := by
  change 𝓕 (fun x : ℝ => f (c * x)) h = (c⁻¹ : ℂ) * 𝓕 (f : ℝ → ℂ) (h / c)
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  have he (x : ℝ) : -2 * Real.pi * x * h = -2 * Real.pi * (c * x) * (h / c) := by
    field_simp
  simp_rw [he]
  have hi := Measure.integral_comp_mul_left
    (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * (h / c)) * Complex.I) • f v) c
  simpa only [abs_of_pos (inv_pos.mpr hc), Complex.real_smul, smul_eq_mul,
    Complex.ofReal_inv] using hi

theorem circleFourier_eq_standardAddChar (q : ℕ) [NeZero q] (a h : ℤ) :
    fourier h (((a : ℝ) / q : ℝ) : UnitAddCircle) =
      ZMod.stdAddChar ((h * a : ℤ) : ZMod q) := by
  rw [fourier_coe_apply, ZMod.stdAddChar_coe]
  push_cast
  congr 1
  ring

/-- Exact one-dimensional Poisson on an arithmetic progression, including
the A/q measure factor and Ah/q dual frequency. -/
theorem schwartz_poisson_progression (f : 𝓢(ℝ, ℂ)) (A : ℝ) (hA : 0 < A)
    (q : ℕ) [NeZero q] (a : ℤ) :
    (∑' n : ℤ, f (((a : ℝ) + q * n) / A)) =
      ((A / q : ℝ) : ℂ) * ∑' h : ℤ,
        𝓕 f (A * h / q) * ZMod.stdAddChar ((h * a : ℤ) : ZMod q) := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hc : 0 < (q : ℝ) / A := div_pos hq hA
  have h := SchwartzMap.tsum_eq_tsum_fourier (scaledSchwartz f ((q : ℝ) / A) hc)
    ((a : ℝ) / q)
  have harg (n : ℤ) : (q : ℝ) / A * ((a : ℝ) / q + n) =
      ((a : ℝ) + q * n) / A := by field_simp
  simp_rw [scaledSchwartz_apply, harg] at h
  rw [h]
  simp_rw [fourier_scaledSchwartz, circleFourier_eq_standardAddChar]
  have hfreq (j : ℤ) : (j : ℝ) / ((q : ℝ) / A) = A * j / q := by
    rw [div_div_eq_mul_div]; ring
  simp only [hfreq, Complex.ofReal_div, inv_div, mul_assoc]
  rw [tsum_mul_left]

end EllipticFirstMoment
