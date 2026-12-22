import EllipticFirstMoment.CovarianceFamilyCompletion
import EllipticFirstMoment.PolynomialRealCutoff

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
# The actual hybrid covariance estimate

This module substitutes the height scales into the proved full covariance
average, distributes the arbitrary small exponent, and treats both real
cutoffs and the actual n^(-it) phase. All coefficients remain common to
the models and twists. The final norm estimate permits any complex
Schwartz weight and therefore includes the nonnegative compact smooth
weights used in cov:hybrid. Development source awaiting compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

namespace CovarianceFamily

noncomputable def heightShape (Y M : ℝ) : ℝ :=
  M * Y ^ (-(1 / 3 : ℝ)) + M ^ 2 * Y ^ (-(2 / 3 : ℝ)) + M ^ 3 * Y ^ (-(7 / 6 : ℝ))

theorem heightShape_nonneg {Y M : ℝ} (hY : 0 ≤ Y) (hM : 0 ≤ M) :
    0 ≤ heightShape Y M := by unfold heightShape; positivity

theorem heightShape_mono {Y N M : ℝ} (hY : 0 ≤ Y) (hN : 0 ≤ N) (hNM : N ≤ M) :
    heightShape Y N ≤ heightShape Y M := by
  unfold heightShape
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right hNM (Real.rpow_nonneg hY _))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hN hNM 2) (Real.rpow_nonneg hY _)))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hN hNM 3) (Real.rpow_nonneg hY _))

theorem errorShape_at_height_le {Y : ℝ} (hY : 1 ≤ Y) (N : ℕ) :
    errorShape (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) N ≤ 4 * heightShape Y N := by
  have hY0 := zero_lt_one.trans_le hY
  have hAB : Y ^ (1 / 3 : ℝ) * Real.sqrt Y = Y ^ (5 / 6 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY0]
    congr 1 <;> norm_num
  have hNpow : ((N : ℝ) ^ 2) ^ (3 / 2 : ℝ) = (N : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg N)]
    norm_num
  have hhalf : Y ^ (-(1 / 2 : ℝ)) ≤ Y ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  have h56 : Y ^ (-(5 / 6 : ℝ)) ≤ Y ^ (-(2 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  unfold errorShape
  rw [PolynomialHeight.momentTerms_at_height hY0, hAB, hNpow,
    Real.sqrt_sq_eq_abs, abs_of_nonneg (Nat.cast_nonneg N)]
  simp only [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hY0.le]
  unfold heightShape
  nlinarith [mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg N),
    mul_le_mul_of_nonneg_left h56 (sq_nonneg (N : ℝ)),
    mul_nonneg (sq_nonneg (N : ℝ)) (Real.rpow_nonneg hY0.le (-(2 / 3 : ℝ))),
    mul_nonneg (pow_nonneg (Nat.cast_nonneg N) 3) (Real.rpow_nonneg hY0.le (-(7 / 6 : ℝ)))]

theorem height_small_power_le {Y Q N δ κ : ℝ}
    (hY : 1 ≤ Y) (hQ : 1 ≤ Q) (hN : 1 ≤ N) (hδ : 0 ≤ δ) (hδκ : 4 * δ ≤ κ) :
    (Q ^ 2 * N ^ 2 * Y ^ (1 / 3 : ℝ) * Real.sqrt Y) ^ (δ + δ) ≤
      (Y * Q * N) ^ κ := by
  have hY0 := zero_lt_one.trans_le hY
  have hs := PolynomialHeight.canonical_scales hY
  have hbase : Q ^ 2 * N ^ 2 * Y ^ (1 / 3 : ℝ) * Real.sqrt Y ≤ (Y * Q * N) ^ 2 := by
    calc
      _ = Q ^ 2 * N ^ 2 * (Y ^ (1 / 3 : ℝ) * Real.sqrt Y) := by ring
      _ ≤ Q ^ 2 * N ^ 2 * Y := mul_le_mul_of_nonneg_left hs.2.2 (by positivity)
      _ ≤ Q ^ 2 * N ^ 2 * Y ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith : Y ≤ Y ^ 2) (by positivity)
      _ = _ := by ring
  have hbig : 1 ≤ Y * Q * N :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hY hQ) hN
  calc
    _ ≤ ((Y * Q * N) ^ 2) ^ (δ + δ) :=
      Real.rpow_le_rpow (by positivity) hbase (by linarith)
    _ = (Y * Q * N) ^ (4 * δ) := by
      rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ Y * Q * N)]
      congr 1 <;> norm_num <;> ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hbig hδκ

end CovarianceFamily

theorem covariancePolynomial_congr_coefficients (D : Finset ℕ) (N : ℕ)
    (β γ b : ℕ → ℂ) (hβγ : ∀ n ∈ Finset.Icc 1 N, β n = γ n) (a c : ℤ) :
    covariancePolynomial D N β b a c = covariancePolynomial D N γ b a c := by
  unfold covariancePolynomial
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro n hn
  rw [hβγ n hn]

theorem covariancePolynomialAverage_congr_coefficients (w : 𝓢(ℝ × ℝ, ℂ))
    (A B : ℝ) (D : Finset ℕ) (N : ℕ) (β γ b : ℕ → ℂ)
    (hβγ : ∀ n ∈ Finset.Icc 1 N, β n = γ n) :
    covariancePolynomialAverage w A B D N β b = covariancePolynomialAverage w A B D N γ b := by
  unfold covariancePolynomialAverage
  apply congrArg (fun z : ℂ => z / ((A * B : ℝ) : ℂ))
  apply tsum_congr
  intro v
  rw [covariancePolynomial_congr_coefficients D N β γ b hβγ]

/-- The arbitrary small power in the paper, uniformly in both bounded
coefficient families. Only indices in the actual polynomial are bounded. -/
theorem covariancePolynomialAverage_height_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ)) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y → ∀ Q N : ℕ, 0 < Q → 2 ≤ N →
      ∀ D : Finset ℕ, D ⊆ Finset.Icc 1 Q → (∀ d ∈ D, Squarefree d ∧ d.Coprime 6) →
      ∀ β b : ℕ → ℂ, (∀ n ∈ Finset.Icc 1 N, ‖β n‖ ≤ 1) → (∀ d ∈ D, ‖b d‖ ≤ 1) →
      ‖covariancePolynomialAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) D N β b‖ ≤
        C * (Y * Q * N) ^ κ * ((Q : ℝ) + (Q : ℝ) ^ 8 * CovarianceFamily.heightShape Y N) := by
  let δ : ℝ := min (κ / 8) (1 / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδhalf : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδκ : 4 * δ ≤ κ := by have := min_le_left (κ / 8) (1 / 4); dsimp only [δ]; linarith
  obtain ⟨C₀, hC₀, hb⟩ := covariancePolynomialAverage_scale_bound poisson hMS hH w hδ hδ hδhalf
  refine ⟨4 * C₀, by positivity, ?_⟩
  intro Y hY Q N hQ hN D hDQ hD β b hβ hbcoef
  let γ : ℕ → ℂ := fun n => if n ∈ Finset.Icc 1 N then β n else 0
  have hγ : ∀ n, ‖γ n‖ ≤ 1 := by
    intro n
    by_cases hn : n ∈ Finset.Icc 1 N
    · simpa only [γ, if_pos hn] using hβ n hn
    · simp only [γ, if_neg hn, norm_zero, zero_le_one]
  have he : covariancePolynomialAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) D N β b =
      covariancePolynomialAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) D N γ b :=
    covariancePolynomialAverage_congr_coefficients w _ _ D N β γ b
      (fun n hn => by simp only [γ, if_pos hn])
  have hY1 : 1 ≤ Y := by linarith
  have hs := PolynomialHeight.canonical_scales hY1
  have hpow := CovarianceFamily.height_small_power_le hY1
    (by exact_mod_cast hQ : (1 : ℝ) ≤ Q) (by exact_mod_cast (show 1 ≤ N by omega) : (1 : ℝ) ≤ N)
    hδ.le hδκ
  have hshape := CovarianceFamily.errorShape_at_height_le hY1 N
  have hshape' : (Q : ℝ) + (Q : ℝ) ^ 8 *
      CovarianceFamily.errorShape (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) N ≤
      4 * ((Q : ℝ) + (Q : ℝ) ^ 8 * CovarianceFamily.heightShape Y N) := by
    nlinarith [mul_le_mul_of_nonneg_left hshape (pow_nonneg (Nat.cast_nonneg Q) 8),
      (show (0 : ℝ) ≤ Q from Nat.cast_nonneg Q)]
  rw [he]
  calc
    _ ≤ C₀ * ((Q : ℝ) ^ 2 * (N : ℝ) ^ 2 * Y ^ (1 / 3 : ℝ) * Real.sqrt Y) ^ (δ + δ) *
        ((Q : ℝ) + (Q : ℝ) ^ 8 * CovarianceFamily.errorShape (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) N) :=
      hb _ _ hs.1 hs.2.1 Q N hQ hN D hDQ hD γ b hγ hbcoef
    _ ≤ (C₀ * (Y * Q * N) ^ κ) *
        (4 * ((Q : ℝ) + (Q : ℝ) ^ 8 * CovarianceFamily.heightShape Y N)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpow hC₀.le) hshape'
        (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity)
          (CovarianceFamily.errorShape_nonneg (by positivity) (by positivity) (Nat.cast_nonneg _))))
        (by positivity)
    _ = _ := by ring

/-- Both cutoffs are real and the original t-phase is retained. The
twist support may be any squarefree subset up to 2D prime to 6, which
includes the manuscript's more restrictive D<d<=2D, d=1 mod 24. -/
theorem covariancePolynomialAverage_real_hybrid_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ)) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y M D : ℝ, 2 ≤ Y → 2 ≤ M → 2 ≤ D →
      ∀ 𝒟 : Finset ℕ, (∀ d ∈ 𝒟, 0 < d ∧ (d : ℝ) ≤ 2 * D ∧ Squarefree d ∧ d.Coprime 6) →
      ∀ α b : ℕ → ℂ, (∀ n ∈ Finset.Icc 1 ⌊M⌋₊, ‖α n‖ ≤ 1) →
      (∀ d ∈ 𝒟, ‖b d‖ ≤ 1) → ∀ t : ℝ,
      ‖covariancePolynomialAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y)
          𝒟 ⌊M⌋₊ (covariancePhaseCoefficient α t) b‖ ≤
        C * (Y * D * M) ^ κ * (D + D ^ 8 * CovarianceFamily.heightShape Y M) := by
  obtain ⟨C₀, hC₀, hb⟩ := covariancePolynomialAverage_height_bound poisson hMS hH w hκ
  refine ⟨C₀ * (2 : ℝ) ^ κ * 256, by positivity, ?_⟩
  intro Y M D hY hM hD 𝒟 h𝒟 α b hα hbcoef t
  have hY0 : 0 < Y := by linarith
  have hM0 : 0 < M := by linarith
  have hD0 : 0 < D := by linarith
  have hN : 2 ≤ ⌊M⌋₊ := Nat.le_floor hM
  have hQ : 0 < ⌊2 * D⌋₊ := by
    have hQ2 : 2 ≤ ⌊2 * D⌋₊ := Nat.le_floor (by linarith : (2 : ℝ) ≤ 2 * D)
    omega
  have hNM : (⌊M⌋₊ : ℝ) ≤ M := Nat.floor_le hM0.le
  have hQD : (⌊2 * D⌋₊ : ℝ) ≤ 2 * D := Nat.floor_le (by positivity)
  have h𝒟Q : 𝒟 ⊆ Finset.Icc 1 ⌊2 * D⌋₊ := by
    intro d hd
    exact Finset.mem_Icc.mpr ⟨(h𝒟 d hd).1, Nat.le_floor (h𝒟 d hd).2.1⟩
  have hphase : ∀ n ∈ Finset.Icc 1 ⌊M⌋₊, ‖covariancePhaseCoefficient α t n‖ ≤ 1 :=
    fun n hn => covariancePhaseCoefficient_norm_le t (Finset.mem_Icc.mp hn).1 (hα n hn)
  have hbound := hb Y hY ⌊2 * D⌋₊ ⌊M⌋₊ hQ hN 𝒟 h𝒟Q
    (fun d hd => (h𝒟 d hd).2.2) (covariancePhaseCoefficient α t) b hphase hbcoef
  have hpow : (Y * (⌊2 * D⌋₊ : ℝ) * (⌊M⌋₊ : ℝ)) ^ κ ≤
      (2 : ℝ) ^ κ * (Y * D * M) ^ κ := by
    calc
      _ ≤ (2 * (Y * D * M)) ^ κ := by
        apply Real.rpow_le_rpow (by positivity) _ hκ.le
        calc
          _ ≤ (Y * (2 * D)) * M :=
            mul_le_mul (mul_le_mul_of_nonneg_left hQD hY0.le) hNM (Nat.cast_nonneg _) (by positivity)
          _ = _ := by ring
      _ = _ := Real.mul_rpow (by norm_num) (by positivity)
  have hshape : (⌊2 * D⌋₊ : ℝ) + (⌊2 * D⌋₊ : ℝ) ^ 8 *
      CovarianceFamily.heightShape Y ⌊M⌋₊ ≤
      256 * (D + D ^ 8 * CovarianceFamily.heightShape Y M) := by
    have hs := CovarianceFamily.heightShape_mono hY0.le (Nat.cast_nonneg _) hNM
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg ⌊2 * D⌋₊) hQD 8
    calc
      _ ≤ 2 * D + (2 * D) ^ 8 * CovarianceFamily.heightShape Y M :=
        add_le_add hQD (mul_le_mul hp hs
          (CovarianceFamily.heightShape_nonneg hY0.le (Nat.cast_nonneg _)) (by positivity))
      _ ≤ _ := by nlinarith
  calc
    _ ≤ C₀ * (Y * (⌊2 * D⌋₊ : ℝ) * (⌊M⌋₊ : ℝ)) ^ κ *
        ((⌊2 * D⌋₊ : ℝ) + (⌊2 * D⌋₊ : ℝ) ^ 8 * CovarianceFamily.heightShape Y ⌊M⌋₊) := hbound
    _ ≤ (C₀ * ((2 : ℝ) ^ κ * (Y * D * M) ^ κ)) *
        (256 * (D + D ^ 8 * CovarianceFamily.heightShape Y M)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpow hC₀.le) hshape
        (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity)
          (CovarianceFamily.heightShape_nonneg hY0.le (Nat.cast_nonneg _)))) (by positivity)
    _ = _ := by ring

/-- The unnormalized original covariance sum with the exact Y^(5/6)
factor. Its right side is the three-term error in cov:estimate. -/
theorem covariance_hybrid_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ)) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y M D : ℝ, 2 ≤ Y → 2 ≤ M → 2 ≤ D →
      ∀ 𝒟 : Finset ℕ, (∀ d ∈ 𝒟, 0 < d ∧ (d : ℝ) ≤ 2 * D ∧ Squarefree d ∧ d.Coprime 6) →
      ∀ α b : ℕ → ℂ, (∀ n ∈ Finset.Icc 1 ⌊M⌋₊, ‖α n‖ ≤ 1) →
      (∀ d ∈ 𝒟, ‖b d‖ ≤ 1) → ∀ t : ℝ,
      ‖∑' v : ℤ × ℤ, w ((v.1 : ℝ) / Y ^ (1 / 3 : ℝ), (v.2 : ℝ) / Real.sqrt Y) *
        ((‖covariancePolynomial 𝒟 ⌊M⌋₊ (covariancePhaseCoefficient α t) b v.1 v.2‖ ^ 2 : ℝ) : ℂ)‖ ≤
        C * Y ^ (5 / 6 : ℝ) * (Y * D * M) ^ κ *
          (D + D ^ 8 * (M * Y ^ (-(1 / 3 : ℝ)) + M ^ 2 * Y ^ (-(2 / 3 : ℝ)) +
            M ^ 3 * Y ^ (-(7 / 6 : ℝ)))) := by
  obtain ⟨C, hC, hb⟩ := covariancePolynomialAverage_real_hybrid_bound poisson hMS hH w hκ
  refine ⟨C, hC, ?_⟩
  intro Y M D hY hM hD 𝒟 h𝒟 α b hα hbcoef t
  have hY0 : 0 < Y := by linarith
  have hAB : Y ^ (1 / 3 : ℝ) * Real.sqrt Y = Y ^ (5 / 6 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY0]
    congr 1 <;> norm_num
  have h := hb Y M D hY hM hD 𝒟 h𝒟 α b hα hbcoef t
  unfold covariancePolynomialAverage at h
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, hAB,
    abs_of_pos (Real.rpow_pos_of_pos hY0 _)] at h
  have hraw := (div_le_iff₀ (Real.rpow_pos_of_pos hY0 (5 / 6))).mp h
  exact hraw.trans_eq (by unfold CovarianceFamily.heightShape; ring)

/-- Fixed positive scale factors are absorbed into the fixed Schwartz
weight. The constant is chosen before every height, cutoff and phase. -/
theorem covariance_hybrid_scaled_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (c d : ℝ) (hc : 0 < c) (hd : 0 < d) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y M D : ℝ, 2 ≤ Y → 2 ≤ M → 2 ≤ D →
      ∀ 𝒟 : Finset ℕ, (∀ j ∈ 𝒟, 0 < j ∧ (j : ℝ) ≤ 2 * D ∧ Squarefree j ∧ j.Coprime 6) →
      ∀ α b : ℕ → ℂ, (∀ n ∈ Finset.Icc 1 ⌊M⌋₊, ‖α n‖ ≤ 1) →
      (∀ j ∈ 𝒟, ‖b j‖ ≤ 1) → ∀ t : ℝ,
      ‖∑' v : ℤ × ℤ,
        w ((v.1 : ℝ) / (Y ^ (1 / 3 : ℝ) / c), (v.2 : ℝ) / (Real.sqrt Y / d)) *
          ((‖covariancePolynomial 𝒟 ⌊M⌋₊ (covariancePhaseCoefficient α t) b v.1 v.2‖ ^ 2 : ℝ) : ℂ)‖ ≤
        C * Y ^ (5 / 6 : ℝ) * (Y * D * M) ^ κ *
          (D + D ^ 8 * (M * Y ^ (-(1 / 3 : ℝ)) + M ^ 2 * Y ^ (-(2 / 3 : ℝ)) +
            M ^ 3 * Y ^ (-(7 / 6 : ℝ)))) := by
  obtain ⟨C, hC, hb⟩ := covariance_hybrid_bound poisson hMS hH
    (scaledSchwartzTwo w c d hc hd) hκ
  refine ⟨C, hC, ?_⟩
  intro Y M D hY hM hD 𝒟 h𝒟 α b hα hbcoef t
  have he (v : ℤ × ℤ) :
      w ((v.1 : ℝ) / (Y ^ (1 / 3 : ℝ) / c), (v.2 : ℝ) / (Real.sqrt Y / d)) =
      scaledSchwartzTwo w c d hc hd ((v.1 : ℝ) / Y ^ (1 / 3 : ℝ), (v.2 : ℝ) / Real.sqrt Y) := by
    have hdiv (x y z : ℝ) : x / (y / z) = z * (x / y) := by
      rw [div_div_eq_mul_div]
      ring
    simp only [scaledSchwartzTwo_apply, hdiv]
  simp_rw [he]
  exact hb Y M D hY hM hD 𝒟 h𝒟 α b hα hbcoef t

#print axioms CovarianceFamily.heightShape
#print axioms CovarianceFamily.heightShape_nonneg
#print axioms CovarianceFamily.heightShape_mono
#print axioms CovarianceFamily.errorShape_at_height_le
#print axioms CovarianceFamily.height_small_power_le
#print axioms covariancePolynomial_congr_coefficients
#print axioms covariancePolynomialAverage_congr_coefficients
#print axioms covariancePolynomialAverage_height_bound
#print axioms covariancePolynomialAverage_real_hybrid_bound
#print axioms covariance_hybrid_bound
#print axioms covariance_hybrid_scaled_bound

end EllipticFirstMoment
