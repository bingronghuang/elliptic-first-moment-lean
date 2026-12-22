import EllipticFirstMoment.LogCovarianceFamily
import EllipticFirstMoment.PolynomialSubsetMoment

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! The manuscript's logarithmic short second moment, with arbitrary
common complex coefficients. It is the twist-one specialization of the
proved logarithmic covariance main term and the proved completion error.
No short-moment or covariance estimate is an input. -/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem covariancePolynomial_singleton_one (N : ℕ) (α : ℕ → ℂ) (a b : ℤ) :
    covariancePolynomial {1} N α (fun _ => 1) a b = formalWeightedPolynomial a b N α := by
  simp [covariancePolynomial, formalWeightedPolynomial]

theorem covariancePolynomialAverage_singleton_one
    (w : 𝓢(ℝ × ℝ, ℂ)) (A B : ℝ) (N : ℕ) (α : ℕ → ℂ) :
    covariancePolynomialAverage w A B {1} N α (fun _ => 1) =
      formalPolynomialSquareAverage w A B N α := by
  simp only [covariancePolynomialAverage, covariancePolynomial_singleton_one,
    formalPolynomialSquareAverage]

theorem formalPolynomialSquareAverage_height_logarithmic
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y → ∀ N : ℕ, 2 ≤ N →
      ∀ α : ℕ → ℂ, (∀ n ∈ Finset.Icc 1 N, ‖α n‖ ≤ 1) →
      ‖formalPolynomialSquareAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) N α‖ ≤
        C * (Real.log N + (Y * N) ^ η * CovarianceFamily.heightShape Y N) := by
  obtain ⟨C, hC, hb⟩ :=
    covariancePolynomialAverage_height_logarithmic poisson hMS hH hMertens w hη
  refine ⟨C, hC, ?_⟩
  intro Y hY N hN α hα
  have h := hb Y hY 1 N (by norm_num) hN {1} (by simp)
    (by intro d hd; have hd1 : d = 1 := Finset.mem_singleton.mp hd; subst d; norm_num)
    α (fun _ => 1) hα (by simp)
  simpa only [covariancePolynomialAverage_singleton_one, Nat.cast_one,
    one_mul, mul_one, one_pow] using h

/-- The floor is the exact common cutoff in both factors. The log term
does not carry a small power of either height or length. -/
theorem formalPolynomialSquareAverage_real_height_logarithmic
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y M : ℝ, 2 ≤ Y → 2 ≤ M →
      ∀ α : ℕ → ℂ, (∀ n ∈ Finset.Icc 1 ⌊M⌋₊, ‖α n‖ ≤ 1) →
      ‖formalPolynomialSquareAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) ⌊M⌋₊ α‖ ≤
        C * (Real.log (2 * M) + (Y * M) ^ η * CovarianceFamily.heightShape Y M) := by
  obtain ⟨C, hC, hb⟩ :=
    formalPolynomialSquareAverage_height_logarithmic poisson hMS hH hMertens w hη
  refine ⟨C, hC, ?_⟩
  intro Y M hY hM α hα
  have hY0 : 0 ≤ Y := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hN : 2 ≤ ⌊M⌋₊ := Nat.le_floor hM
  have hN0 : (0 : ℝ) < ⌊M⌋₊ := by exact_mod_cast (show 0 < ⌊M⌋₊ by omega)
  have hNM : (⌊M⌋₊ : ℝ) ≤ M := Nat.floor_le hM0
  have hlog : Real.log (⌊M⌋₊ : ℝ) ≤ Real.log (2 * M) :=
    Real.log_le_log hN0 (by linarith)
  have hpow : (Y * (⌊M⌋₊ : ℝ)) ^ η ≤ (Y * M) ^ η :=
    Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hNM hY0) hη.le
  have hshape := CovarianceFamily.heightShape_mono hY0 (Nat.cast_nonneg ⌊M⌋₊) hNM
  have herr := mul_le_mul hpow hshape
    (CovarianceFamily.heightShape_nonneg hY0 (Nat.cast_nonneg ⌊M⌋₊))
    (Real.rpow_nonneg (mul_nonneg hY0 hM0) η)
  exact (hb Y hY ⌊M⌋₊ hN α hα).trans
    (mul_le_mul_of_nonneg_left (add_le_add hlog herr) hC.le)

/-- The unnormalized short second moment on the full integer model
lattice, including the exact box volume Y^(5/6). -/
theorem formal_short_second_logarithmic
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y M : ℝ, 2 ≤ Y → 2 ≤ M →
      ∀ α : ℕ → ℂ, (∀ n ∈ Finset.Icc 1 ⌊M⌋₊, ‖α n‖ ≤ 1) →
      ‖∑' v : ℤ × ℤ, w ((v.1 : ℝ) / Y ^ (1 / 3 : ℝ), (v.2 : ℝ) / Real.sqrt Y) *
        ((‖formalWeightedPolynomial v.1 v.2 ⌊M⌋₊ α‖ ^ 2 : ℝ) : ℂ)‖ ≤
        C * Y ^ (5 / 6 : ℝ) *
          (Real.log (2 * M) + (Y * M) ^ η *
            (M * Y ^ (-(1 / 3 : ℝ)) + M ^ 2 * Y ^ (-(2 / 3 : ℝ)) +
              M ^ 3 * Y ^ (-(7 / 6 : ℝ)))) := by
  obtain ⟨C, hC, hb⟩ :=
    formalPolynomialSquareAverage_real_height_logarithmic poisson hMS hH hMertens w hη
  refine ⟨C, hC, ?_⟩
  intro Y M hY hM α hα
  have hY0 : 0 < Y := by linarith
  have hAB : Y ^ (1 / 3 : ℝ) * Real.sqrt Y = Y ^ (5 / 6 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY0]
    congr 1 <;> norm_num
  have h := hb Y M hY hM α hα
  unfold formalPolynomialSquareAverage at h
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, hAB,
    abs_of_pos (Real.rpow_pos_of_pos hY0 _)] at h
  have hraw := (div_le_iff₀ (Real.rpow_pos_of_pos hY0 (5 / 6))).mp h
  exact hraw.trans_eq (by unfold CovarianceFamily.heightShape; ring)

theorem formal_short_second_logarithmic_scaled
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (c d : ℝ) (hc : 0 < c) (hd : 0 < d)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y M : ℝ, 2 ≤ Y → 2 ≤ M →
      ∀ α : ℕ → ℂ, (∀ n ∈ Finset.Icc 1 ⌊M⌋₊, ‖α n‖ ≤ 1) →
      ‖∑' v : ℤ × ℤ,
        w ((v.1 : ℝ) / (Y ^ (1 / 3 : ℝ) / c), (v.2 : ℝ) / (Real.sqrt Y / d)) *
          ((‖formalWeightedPolynomial v.1 v.2 ⌊M⌋₊ α‖ ^ 2 : ℝ) : ℂ)‖ ≤
        C * Y ^ (5 / 6 : ℝ) *
          (Real.log (2 * M) + (Y * M) ^ η * CovarianceFamily.heightShape Y M) := by
  obtain ⟨C, hC, hb⟩ := formal_short_second_logarithmic poisson hMS hH hMertens
    (scaledSchwartzTwo w c d hc hd) hη
  refine ⟨C, hC, ?_⟩
  intro Y M hY hM α hα
  have he (v : ℤ × ℤ) :
      w ((v.1 : ℝ) / (Y ^ (1 / 3 : ℝ) / c), (v.2 : ℝ) / (Real.sqrt Y / d)) =
        scaledSchwartzTwo w c d hc hd
          ((v.1 : ℝ) / Y ^ (1 / 3 : ℝ), (v.2 : ℝ) / Real.sqrt Y) := by
    have hdiv (x y z : ℝ) : x / (y / z) = z * (x / y) := by
      rw [div_div_eq_mul_div]
      ring
    simp only [scaledSchwartzTwo_apply, hdiv]
  simp_rw [he]
  exact hb Y M hY hM α hα

#print axioms covariancePolynomial_singleton_one
#print axioms covariancePolynomialAverage_singleton_one
#print axioms formalPolynomialSquareAverage_height_logarithmic
#print axioms formalPolynomialSquareAverage_real_height_logarithmic
#print axioms formal_short_second_logarithmic
#print axioms formal_short_second_logarithmic_scaled

end EllipticFirstMoment
