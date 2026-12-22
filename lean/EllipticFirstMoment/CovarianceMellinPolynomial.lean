import EllipticFirstMoment.CovarianceMellinSmoothing
import EllipticFirstMoment.GammaWeightedCauchy

/-! The actual finite polynomial on the covariance Mellin line.
Continuity and a frequency-independent coefficient mass are proved here.
The resulting smoothing inequality leaves the unsmoothed squared polynomial
visible; it contains no assumed covariance estimate. Draft pending build. -/

namespace EllipticFirstMoment

open MeasureTheory

noncomputable def twistMellinPolynomial (D S : Finset ℕ)
    (a : ℕ → ℕ → ℂ) (σ t : ℝ) : ℂ :=
  ∑ d ∈ D, (d : ℂ) ^ (2 * ((σ : ℂ) + (t : ℂ) * Complex.I)) *
    ∑ n ∈ S, a d n * (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))

noncomputable def twistMellinCoefficientMass (D S : Finset ℕ)
    (a : ℕ → ℕ → ℂ) (σ : ℝ) : ℝ :=
  ∑ d ∈ D, (d : ℝ) ^ (2 * σ) * ∑ n ∈ S, ‖a d n‖ * (n : ℝ) ^ (-σ)

theorem twistMellinPolynomial_continuous (D S : Finset ℕ)
    (hD : ∀ d ∈ D, 0 < d) (hS : ∀ n ∈ S, 0 < n)
    (a : ℕ → ℕ → ℂ) (σ : ℝ) :
    Continuous (twistMellinPolynomial D S a σ) := by
  have hline : Continuous (fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  unfold twistMellinPolynomial
  apply continuous_finsetSum
  intro d hd
  apply Continuous.mul
  · exact (continuous_const.mul hline).const_cpow
      (Or.inl (Nat.cast_ne_zero.mpr (hD d hd).ne'))
  · apply continuous_finsetSum
    intro n hn
    exact continuous_const.mul (hline.neg.const_cpow
      (Or.inl (Nat.cast_ne_zero.mpr (hS n hn).ne')))

theorem twistMellinPolynomial_norm_le (D S : Finset ℕ)
    (hD : ∀ d ∈ D, 0 < d) (hS : ∀ n ∈ S, 0 < n)
    (a : ℕ → ℕ → ℂ) (σ t : ℝ) :
    ‖twistMellinPolynomial D S a σ t‖ ≤ twistMellinCoefficientMass D S a σ := by
  unfold twistMellinPolynomial twistMellinCoefficientMass
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro d hd
  rw [norm_mul]
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr (hD d hd)
  have hdNorm : ‖(d : ℂ) ^ (2 * ((σ : ℂ) + (t : ℂ) * Complex.I))‖ =
      (d : ℝ) ^ (2 * σ) := by
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos hdR
      (2 * ((σ : ℂ) + (t : ℂ) * Complex.I))
  rw [hdNorm]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg d) _)
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro n hn
  rw [norm_mul]
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (hS n hn)
  have hnNorm : ‖(n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))‖ =
      (n : ℝ) ^ (-σ) := by
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos hnR
      (-((σ : ℂ) + (t : ℂ) * Complex.I))
  rw [hnNorm]

theorem Gamma_twistMellin_integrable (D S : Finset ℕ)
    (hD : ∀ d ∈ D, 0 < d) (hS : ∀ n ∈ S, 0 < n)
    (a : ℕ → ℕ → ℂ) {σ : ℝ} (hσ : 0 < σ) (hσ₁ : σ ≤ 1) :
    Integrable (fun t : ℝ =>
      Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I) *
        twistMellinPolynomial D S a σ t) := by
  have hP := twistMellinPolynomial_continuous D S hD hS a σ
  have hbound := twistMellinPolynomial_norm_le D S hD hS a σ
  apply (Gamma_weighted_norm_integrable hσ hσ₁ hP hbound).mono'
    ((Gamma_critical_vertical_continuous hσ).mul hP).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  change ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I) *
    twistMellinPolynomial D S a σ t‖ ≤
      ‖twistMellinPolynomial D S a σ t‖ *
        ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖
  rw [norm_mul, mul_comm]

/-- The exact Cauchy inequality for the finite smoothed double sum.
The conductor scale contributes only `V^(2σ)`; its imaginary power has
disappeared. This holds for each actual model before enlarging the family. -/
theorem finite_twist_smoothing_sq_le (D S : Finset ℕ)
    (hD : ∀ d ∈ D, 0 < d) (hS : ∀ n ∈ S, 0 < n)
    (a : ℕ → ℕ → ℂ) {V σ : ℝ}
    (hV : 0 < V) (hσ : 0 < σ) (hσ₁ : σ ≤ 1) :
    ‖∑ d ∈ D, ∑ n ∈ S, a d n *
      (Real.exp (-((n : ℝ) / (V * (d : ℝ) ^ 2))) : ℂ)‖ ^ 2 ≤
      (1 / (2 * Real.pi)) ^ 2 * (3 * Real.pi / σ) * V ^ (2 * σ) *
        ∫ t : ℝ, ‖twistMellinPolynomial D S a σ t‖ ^ 2 *
          ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
  let P := twistMellinPolynomial D S a σ
  let Q (t : ℝ) := (V : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) * P t
  have hP : Continuous P := twistMellinPolynomial_continuous D S hD hS a σ
  have hQ : Continuous Q :=
    ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hV.ne'))).mul hP
  have hbound (t : ℝ) : ‖Q t‖ ≤ V ^ σ * twistMellinCoefficientMass D S a σ := by
    dsimp only [Q]
    rw [covariance_mellin_scale_norm hV]
    exact mul_le_mul_of_nonneg_left (twistMellinPolynomial_norm_le D S hD hS a σ t)
      (Real.rpow_nonneg hV.le _)
  have hc := Gamma_integral_norm_sq_le hσ hσ₁ hQ hbound
  have hpow : (V ^ σ) ^ (2 : ℕ) = V ^ (2 * σ) := by
    rw [← Real.rpow_mul_natCast hV.le]
    congr 1
    norm_num
    ring
  have hqnorm (t : ℝ) : ‖Q t‖ ^ 2 = V ^ (2 * σ) * ‖P t‖ ^ 2 := by
    dsimp only [Q]
    rw [covariance_mellin_scale_norm hV, mul_pow, hpow]
  simp_rw [hqnorm] at hc
  have he (t : ℝ) : V ^ (2 * σ) * ‖P t‖ ^ 2 *
      ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ =
      V ^ (2 * σ) * (‖P t‖ ^ 2 *
        ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖) := by ring
  simp_rw [he] at hc
  rw [integral_const_mul] at hc
  rw [finite_twist_exponential_mellin D S hD hS a hV hσ hσ₁]
  have hi : (∫ t : ℝ, Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I) *
      (V : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) *
        twistMellinPolynomial D S a σ t) =
      ∫ t : ℝ, Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I) * Q t := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun t => by dsimp [Q, P]; ring)
  change ‖((1 / (2 * Real.pi) : ℝ) : ℂ) *
    (∫ t : ℝ, Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I) *
      (V : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) *
        twistMellinPolynomial D S a σ t)‖ ^ 2 ≤ _
  rw [hi, norm_mul, Complex.norm_of_nonneg (by positivity), mul_pow]
  convert mul_le_mul_of_nonneg_left hc (sq_nonneg (1 / (2 * Real.pi))) using 1 <;> ring

#print axioms twistMellinPolynomial_continuous
#print axioms twistMellinPolynomial_norm_le
#print axioms Gamma_twistMellin_integrable
#print axioms finite_twist_smoothing_sq_le

end EllipticFirstMoment
