import EllipticFirstMoment.GammaVerticalIntegral

/-! Finite exponential sums expressed by an absolutely integrable common
Mellin line. This is the finite-sum analytic step in cov:mellin-smoothing;
the arithmetic scales and coefficients still need to be instantiated.
Draft pending compilation; not part of the certified root. -/

namespace EllipticFirstMoment

open MeasureTheory

theorem Gamma_power_vertical_integrable {σ x : ℝ}
    (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (hx : 0 < x) :
    Integrable (fun t : ℝ =>
      (x : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
        Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  have hc : Continuous (fun t : ℝ =>
      (x : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))) :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg.const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  apply ((Gamma_verticalIntegrable hσ hσ₁).norm.const_mul (x ^ (-σ))).mono'
    (hc.mul (Gamma_critical_vertical_continuous hσ)).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  change ‖(x : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
    Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      x ^ (-σ) * ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

theorem finite_exponential_mellin {ι : Type*} (s : Finset ι)
    (a : ι → ℂ) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 < x i)
    {σ : ℝ} (hσ : 0 < σ) (hσ₁ : σ ≤ 1) :
    (∑ i ∈ s, a i * (Real.exp (-x i) : ℂ)) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ,
        Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I) *
          ∑ i ∈ s, a i * (x i : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  let K : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ)
  let F (i : ι) (t : ℝ) : ℂ :=
    a i * ((x i : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
      Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I))
  have hF (i : ι) (hi : i ∈ s) : Integrable (F i) :=
    (Gamma_power_vertical_integrable hσ hσ₁ (hx i hi)).const_mul (a i)
  have he (i : ι) (hi : i ∈ s) : a i * (Real.exp (-x i) : ℂ) =
      K * ∫ t : ℝ, F i t := by
    rw [exponential_eq_mellinInv_Gamma hσ hσ₁ (hx i hi)]
    unfold mellinInv
    change a i * (K * ∫ t : ℝ,
      (x i : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
        Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)) = _
    dsimp only [F]
    rw [integral_const_mul]
    ring
  calc
    _ = ∑ i ∈ s, K * ∫ t : ℝ, F i t := Finset.sum_congr rfl he
    _ = K * ∫ t : ℝ, ∑ i ∈ s, F i t := by
      rw [← Finset.mul_sum, integral_finsetSum s hF]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      dsimp only
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [F]
      ring

#print axioms Gamma_power_vertical_integrable
#print axioms finite_exponential_mellin

end EllipticFirstMoment
