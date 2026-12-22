import EllipticFirstMoment.WeightedPoisson

/-! The concrete two-dimensional Fourier integral and its diagonal scaling.
The integral uses the paper's negative exponential convention. -/

namespace EllipticFirstMoment

open scoped SchwartzMap FourierTransform BigOperators
open MeasureTheory

noncomputable def realFourierKernel (x s : ℝ) : ℂ :=
  Complex.exp (↑(-2 * Real.pi * x * s) * Complex.I)

noncomputable def fourierTwo (f : ℝ × ℝ → ℂ) (s t : ℝ) : ℂ :=
  ∫ x : ℝ, ∫ y : ℝ, realFourierKernel x s * realFourierKernel y t * f (x, y)

noncomputable def scaledSchwartzTwo (f : 𝓢(ℝ × ℝ, ℂ)) (c d : ℝ)
    (hc : 0 < c) (hd : 0 < d) : 𝓢(ℝ × ℝ, ℂ) :=
  SchwartzMap.compCLM ℂ (g := fun x : ℝ × ℝ => (c * x.1, d * x.2))
    (by
      exact ((c • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (d • ContinuousLinearMap.snd ℝ ℝ ℝ)).hasTemperateGrowth) (by
      refine ⟨1, c⁻¹ + d⁻¹, ?_⟩
      intro x
      rw [pow_one]
      have hx := norm_fst_le (c * x.1, d * x.2)
      have hy := norm_snd_le (c * x.1, d * x.2)
      simp only [norm_mul, Real.norm_eq_abs c, Real.norm_eq_abs d,
        abs_of_pos hc, abs_of_pos hd] at hx hy
      have hx' := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hc.le)
      have hy' := mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hd.le)
      rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hx'
      rw [← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul] at hy'
      have hci : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
      have hdi : 0 ≤ d⁻¹ := inv_nonneg.mpr hd.le
      have hn : 0 ≤ ‖(c * x.1, d * x.2)‖ := norm_nonneg _
      rw [Prod.norm_def]
      apply max_le
      · exact hx'.trans (by nlinarith [mul_nonneg hdi hn])
      · exact hy'.trans (by nlinarith [mul_nonneg hci hn])) f

@[simp] theorem scaledSchwartzTwo_apply (f : 𝓢(ℝ × ℝ, ℂ)) (c d : ℝ)
    (hc : 0 < c) (hd : 0 < d) (x y : ℝ) :
    scaledSchwartzTwo f c d hc hd (x, y) = f (c * x, d * y) := rfl

theorem realFourierKernel_scale (x s c : ℝ) (hc : c ≠ 0) :
    realFourierKernel x s = realFourierKernel (c * x) (s / c) := by
  unfold realFourierKernel
  congr 2
  field_simp

theorem fourierTwo_scaledSchwartz (f : 𝓢(ℝ × ℝ, ℂ)) (c d : ℝ)
    (hc : 0 < c) (hd : 0 < d) (s t : ℝ) :
    fourierTwo (scaledSchwartzTwo f c d hc hd) s t =
      ((c⁻¹ * d⁻¹ : ℝ) : ℂ) * fourierTwo f (s / c) (t / d) := by
  unfold fourierTwo
  simp only [scaledSchwartzTwo_apply]
  simp_rw [realFourierKernel_scale (c := c) (s := s) _ hc.ne',
    realFourierKernel_scale (c := d) (s := t) _ hd.ne']
  have hi (x : ℝ) := Measure.integral_comp_mul_left
    (fun y : ℝ => realFourierKernel (c * x) (s / c) *
      realFourierKernel y (t / d) * f (c * x, y)) d
  simp only [abs_of_pos (inv_pos.mpr hd), Complex.real_smul] at hi
  simp_rw [hi]
  rw [integral_const_mul]
  have hj := Measure.integral_comp_mul_left
    (fun x : ℝ => ∫ y : ℝ, realFourierKernel x (s / c) *
      realFourierKernel y (t / d) * f (x, y)) c
  rw [hj]
  simp only [abs_of_pos (inv_pos.mpr hc), Complex.real_smul, Complex.ofReal_mul]
  ring

end EllipticFirstMoment
