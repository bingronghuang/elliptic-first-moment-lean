import EllipticFirstMoment.CovarianceMellinPolynomial

/-! The varying-scale finite-family step in covariance smoothing.
The larger family appears only inside the nonnegative polynomial moment.
No estimate for that moment is assumed. This is still a development draft;
the actual elliptic coefficient identification is a separate obligation. -/

namespace EllipticFirstMoment

open MeasureTheory

/-- Finite smoothing with a model-dependent scale, followed by enlargement
of the nonnegative squared-polynomial sum. All integral interchanges are
justified by the actual finite polynomial's coefficient mass. -/
theorem finite_twist_family_smoothing_le {ι : Type*}
    (s t : Finset ι) (hst : s ⊆ t) (D S : Finset ℕ)
    (hD : ∀ d ∈ D, 0 < d) (hS : ∀ n ∈ S, 0 < n)
    (a : ι → ℕ → ℕ → ℂ) (W V : ι → ℝ)
    (hW : ∀ i ∈ t, 0 ≤ W i) {Vmax σ : ℝ}
    (hV : ∀ i ∈ s, 0 < V i) (hVmax : 0 < Vmax)
    (hscale : ∀ i ∈ s, V i ≤ Vmax) (hσ : 0 < σ) (hσ₁ : σ ≤ 1) :
    (∑ i ∈ s, W i * ‖∑ d ∈ D, ∑ n ∈ S, a i d n *
      (Real.exp (-((n : ℝ) / (V i * (d : ℝ) ^ 2))) : ℂ)‖ ^ 2) ≤
      (1 / (2 * Real.pi)) ^ 2 * (3 * Real.pi / σ) * Vmax ^ (2 * σ) *
        ∫ u : ℝ, ‖Complex.Gamma ((σ : ℂ) + (u : ℂ) * Complex.I)‖ *
          ∑ i ∈ t, W i * ‖twistMellinPolynomial D S (a i) σ u‖ ^ 2 := by
  classical
  let G (u : ℝ) := ‖Complex.Gamma ((σ : ℂ) + (u : ℂ) * Complex.I)‖
  let P (i : ι) := twistMellinPolynomial D S (a i) σ
  let K := (1 / (2 * Real.pi)) ^ 2 * (3 * Real.pi / σ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hInt (i : ι) : Integrable (fun u : ℝ => ‖P i u‖ ^ 2 * G u) :=
    Gamma_weighted_sq_integrable hσ hσ₁
      (twistMellinPolynomial_continuous D S hD hS (a i) σ)
      (twistMellinPolynomial_norm_le D S hD hS (a i) σ)
  have hnonneg (i : ι) : 0 ≤ ∫ u : ℝ, ‖P i u‖ ^ 2 * G u :=
    integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (norm_nonneg _))
  have hsumInt (r : Finset ι) :
      (∑ i ∈ r, W i * ∫ u : ℝ, ‖P i u‖ ^ 2 * G u) =
        ∫ u : ℝ, G u * ∑ i ∈ r, W i * ‖P i u‖ ^ 2 := by
    calc
      _ = ∫ u : ℝ, ∑ i ∈ r, W i * (‖P i u‖ ^ 2 * G u) := by
        rw [integral_finsetSum r (fun i _ => (hInt i).const_mul (W i))]
        simp_rw [integral_const_mul]
      _ = _ := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro u
        dsimp only
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
  calc
    _ ≤ ∑ i ∈ s, W i * (K * Vmax ^ (2 * σ) *
        ∫ u : ℝ, ‖P i u‖ ^ 2 * G u) := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (hW i (hst hi))
      calc
        _ ≤ K * (V i) ^ (2 * σ) * ∫ u : ℝ, ‖P i u‖ ^ 2 * G u :=
          finite_twist_smoothing_sq_le D S hD hS (a i) (hV i hi) hσ hσ₁
        _ ≤ K * Vmax ^ (2 * σ) * ∫ u : ℝ, ‖P i u‖ ^ 2 * G u :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (hV i hi).le (hscale i hi) (by positivity)) hK)
            (hnonneg i)
    _ = (K * Vmax ^ (2 * σ)) *
        ∑ i ∈ s, W i * ∫ u : ℝ, ‖P i u‖ ^ 2 * G u := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ ≤ (K * Vmax ^ (2 * σ)) *
        ∑ i ∈ t, W i * ∫ u : ℝ, ‖P i u‖ ^ 2 * G u :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hst
          (fun i hi _ => mul_nonneg (hW i hi) (hnonneg i)))
        (mul_nonneg hK (Real.rpow_nonneg hVmax.le _))
    _ = _ := by rw [hsumInt]

/-- A polynomial upper bound on a positive scale becomes a constant on
the reciprocal logarithmic Mellin line. The bound keeps the polynomial
exponent explicit and does not depend on the individual model. -/
theorem rpow_reciprocal_log_le {Y V B : ℝ}
    (hY : 1 < Y) (hV : 0 < V) (hscale : V ≤ Y ^ B) :
    V ^ (1 / Real.log Y) ≤ Real.exp B := by
  have hY₀ : 0 < Y := zero_lt_one.trans hY
  have hlog : 0 < Real.log Y := Real.log_pos hY
  calc
    _ ≤ (Y ^ B) ^ (1 / Real.log Y) :=
      Real.rpow_le_rpow hV.le hscale (div_pos zero_lt_one hlog).le
    _ = Real.exp B := by
      rw [← Real.rpow_mul hY₀.le, Real.rpow_def_of_pos hY₀]
      congr 1
      field_simp [hlog.ne'] <;> ring

#print axioms finite_twist_family_smoothing_le
#print axioms rpow_reciprocal_log_le

end EllipticFirstMoment
