import EllipticFirstMoment.LogPrimeCovarianceMain
import EllipticFirstMoment.LogCovarianceCompletionError

set_option autoImplicit false
set_option maxHeartbeats 300000

/-! The prime-twist logarithmic covariance estimate, with its actual
cardinality main term, real cutoffs and the original complex phases.
All completion estimates are proved upstream in this local project. -/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem prime_covariancePolynomialAverage_real_logarithmic
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y M D : ℝ, 2 ≤ Y → 2 ≤ M → 2 ≤ D →
      ∀ F : Finset ℕ,
      (∀ p ∈ F, p.Prime ∧ p.Coprime 6 ∧ D < (p : ℝ) ∧ (p : ℝ) ≤ 2 * D) →
      ∀ β b : ℕ → ℂ, (∀ n ∈ Finset.Icc 1 ⌊M⌋₊, ‖β n‖ ≤ 1) →
      (∀ p ∈ F, ‖b p‖ ≤ 1) →
      ‖covariancePolynomialAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) F ⌊M⌋₊ β b‖ ≤
        C * ((F.card : ℝ) * Real.log (2 * M) +
          (Y * D * M) ^ κ * D ^ 8 * CovarianceFamily.heightShape Y M) := by
  let δ : ℝ := κ / 8
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδκ : 4 * δ ≤ κ := by dsimp only [δ]; linarith
  obtain ⟨C₀, hC₀, herr⟩ := covariancePolynomialAverage_completion_error poisson hMS hH w hδ hδ
  obtain ⟨C₁, hC₁, hmean⟩ := prime_covarianceCompletePolynomial_logarithmic hH hMertens
  let CE : ℝ := 1024 * C₀ * (2 : ℝ) ^ κ
  let CM : ℝ := ‖fourierTwo w 0 0‖ * C₁
  have hCE : 0 < CE := by dsimp only [CE]; positivity
  have hCM : 0 ≤ CM := mul_nonneg (norm_nonneg _) hC₁.le
  refine ⟨CE + CM, by positivity, ?_⟩
  intro Y M D hY hM hD F hF β b hβ hb
  let Q : ℕ := ⌊2 * D⌋₊
  let N : ℕ := ⌊M⌋₊
  let γ : ℕ → ℂ := fun n => if n ∈ Finset.Icc 1 N then β n else 0
  have hY0 : 0 < Y := by linarith
  have hM0 : 0 < M := by linarith
  have hD0 : 0 < D := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hN : 2 ≤ N := Nat.le_floor hM
  have hQ : 0 < Q := by
    have hQ2 : 2 ≤ Q := Nat.le_floor (by linarith : (2 : ℝ) ≤ 2 * D)
    omega
  have hNM : (N : ℝ) ≤ M := Nat.floor_le hM0.le
  have hQD : (Q : ℝ) ≤ 2 * D := Nat.floor_le (by positivity)
  have hFQ : F ⊆ Finset.Icc 1 Q := by
    intro p hp
    exact Finset.mem_Icc.mpr ⟨(hF p hp).1.one_le, Nat.le_floor (hF p hp).2.2.2⟩
  have hγ : ∀ n, ‖γ n‖ ≤ 1 := by
    intro n
    by_cases hn : n ∈ Finset.Icc 1 N
    · simpa only [γ, if_pos hn] using hβ n hn
    · simp only [γ, if_neg hn, norm_zero, zero_le_one]
  have he : covariancePolynomialAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) F N β b =
      covariancePolynomialAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) F N γ b :=
    covariancePolynomialAverage_congr_coefficients w _ _ F N β γ b
      (fun n hn => by simp only [γ, if_pos hn])
  have hs := PolynomialHeight.canonical_scales hY1
  have herror₀ := herr _ _ hs.1 hs.2.1 Q N hQ hN F hFQ
    (fun p hp => ⟨(hF p hp).1.squarefree, (hF p hp).2.1⟩) γ b hγ hb
  have hpow₀ := CovarianceFamily.height_small_power_le hY1
    (by exact_mod_cast hQ : (1 : ℝ) ≤ Q)
    (by exact_mod_cast (show 1 ≤ N by omega) : (1 : ℝ) ≤ N) hδ.le hδκ
  have hpow : (Y * Q * N) ^ κ ≤ (2 : ℝ) ^ κ * (Y * D * M) ^ κ := by
    calc
      _ ≤ (2 * (Y * D * M)) ^ κ := by
        apply Real.rpow_le_rpow (by positivity) _ hκ.le
        calc
          _ ≤ (Y * (2 * D)) * M :=
            mul_le_mul (mul_le_mul_of_nonneg_left hQD hY0.le) hNM
              (Nat.cast_nonneg _) (by positivity)
          _ = _ := by ring
      _ = _ := Real.mul_rpow (by norm_num) (by positivity)
  have hQ8 : (Q : ℝ) ^ 8 ≤ 256 * D ^ 8 := by
    calc
      _ ≤ (2 * D) ^ 8 := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQD 8
      _ = _ := by ring
  have hshape : CovarianceFamily.errorShape (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) N ≤
      4 * CovarianceFamily.heightShape Y M :=
    (CovarianceFamily.errorShape_at_height_le hY1 N).trans
      (mul_le_mul_of_nonneg_left
        (CovarianceFamily.heightShape_mono hY0.le (Nat.cast_nonneg N) hNM) (by norm_num))
  have herrorFactors :
      ((Q : ℝ) ^ 2 * (N : ℝ) ^ 2 * Y ^ (1 / 3 : ℝ) * Real.sqrt Y) ^ (δ + δ) *
          (Q : ℝ) ^ 8 * CovarianceFamily.errorShape (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) N ≤
        ((2 : ℝ) ^ κ * (Y * D * M) ^ κ) * (256 * D ^ 8) *
          (4 * CovarianceFamily.heightShape Y M) :=
    mul_le_mul (mul_le_mul (hpow₀.trans hpow) hQ8 (by positivity) (by positivity)) hshape
      (CovarianceFamily.errorShape_nonneg (by positivity) (by positivity) (Nat.cast_nonneg _))
      (by positivity)
  have herror :
      ‖covariancePolynomialAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) F N γ b -
        fourierTwo w 0 0 * covarianceCompletePolynomial F N γ b‖ ≤
          CE * ((Y * D * M) ^ κ * D ^ 8 * CovarianceFamily.heightShape Y M) := by
    apply herror₀.trans
    calc
      _ = C₀ *
          (((Q : ℝ) ^ 2 * (N : ℝ) ^ 2 * Y ^ (1 / 3 : ℝ) * Real.sqrt Y) ^ (δ + δ) *
            (Q : ℝ) ^ 8 * CovarianceFamily.errorShape (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) N) := by ring
      _ ≤ C₀ * (((2 : ℝ) ^ κ * (Y * D * M) ^ κ) * (256 * D ^ 8) *
          (4 * CovarianceFamily.heightShape Y M)) :=
        mul_le_mul_of_nonneg_left herrorFactors hC₀.le
      _ = _ := by dsimp only [CE]; ring
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : Real.log (N : ℝ) ≤ Real.log (2 * M) :=
    Real.log_le_log hN0 (by linarith)
  have hmain : ‖fourierTwo w 0 0 * covarianceCompletePolynomial F N γ b‖ ≤
      CM * ((F.card : ℝ) * Real.log (2 * M)) := by
    rw [norm_mul]
    calc
      _ ≤ ‖fourierTwo w 0 0‖ * (C₁ * (F.card : ℝ) * Real.log N) :=
        mul_le_mul_of_nonneg_left
          (hmean D hD N hN F hF γ b (fun n hn => hγ n) hb) (norm_nonneg _)
      _ ≤ ‖fourierTwo w 0 0‖ * (C₁ * (F.card : ℝ) * Real.log (2 * M)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hlog (mul_nonneg hC₁.le (Nat.cast_nonneg _)))
          (norm_nonneg _)
      _ = _ := by dsimp only [CM]; ring
  have hL0 : 0 ≤ (F.card : ℝ) * Real.log (2 * M) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))
  have hE0 : 0 ≤ (Y * D * M) ^ κ * D ^ 8 * CovarianceFamily.heightShape Y M :=
    mul_nonneg (by positivity) (CovarianceFamily.heightShape_nonneg hY0.le hM0.le)
  change ‖covariancePolynomialAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) F N β b‖ ≤ _
  rw [he]
  calc
    _ = ‖(covariancePolynomialAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) F N γ b -
        fourierTwo w 0 0 * covarianceCompletePolynomial F N γ b) +
          fourierTwo w 0 0 * covarianceCompletePolynomial F N γ b‖ := by rw [sub_add_cancel]
    _ ≤ CE * ((Y * D * M) ^ κ * D ^ 8 * CovarianceFamily.heightShape Y M) +
        CM * ((F.card : ℝ) * Real.log (2 * M)) :=
      (norm_add_le _ _).trans (add_le_add herror hmain)
    _ ≤ _ := by
      apply sub_nonneg.mp
      convert add_nonneg (mul_nonneg hCE.le hL0) (mul_nonneg hCM hE0) using 1 <;> ring

/-- The original n^(-it) phase and exact unnormalized box volume.
This has K log(2M) as the main term, where K is F.card. -/
theorem prime_covariance_hybrid_logarithmic
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y M D : ℝ, 2 ≤ Y → 2 ≤ M → 2 ≤ D →
      ∀ F : Finset ℕ,
      (∀ p ∈ F, p.Prime ∧ p.Coprime 6 ∧ D < (p : ℝ) ∧ (p : ℝ) ≤ 2 * D) →
      ∀ α b : ℕ → ℂ, (∀ n ∈ Finset.Icc 1 ⌊M⌋₊, ‖α n‖ ≤ 1) →
      (∀ p ∈ F, ‖b p‖ ≤ 1) → ∀ t : ℝ,
      ‖∑' v : ℤ × ℤ, w ((v.1 : ℝ) / Y ^ (1 / 3 : ℝ), (v.2 : ℝ) / Real.sqrt Y) *
        ((‖covariancePolynomial F ⌊M⌋₊ (covariancePhaseCoefficient α t) b v.1 v.2‖ ^ 2 : ℝ) : ℂ)‖ ≤
        C * Y ^ (5 / 6 : ℝ) *
          ((F.card : ℝ) * Real.log (2 * M) +
            (Y * D * M) ^ κ * D ^ 8 * CovarianceFamily.heightShape Y M) := by
  obtain ⟨C, hC, hb⟩ :=
    prime_covariancePolynomialAverage_real_logarithmic poisson hMS hH hMertens w hκ
  refine ⟨C, hC, ?_⟩
  intro Y M D hY hM hD F hF α b hα hbcoef t
  have hphase : ∀ n ∈ Finset.Icc 1 ⌊M⌋₊, ‖covariancePhaseCoefficient α t n‖ ≤ 1 :=
    fun n hn => covariancePhaseCoefficient_norm_le t (Finset.mem_Icc.mp hn).1 (hα n hn)
  have hY0 : 0 < Y := by linarith
  have hAB : Y ^ (1 / 3 : ℝ) * Real.sqrt Y = Y ^ (5 / 6 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY0]
    congr 1 <;> norm_num
  have h := hb Y M D hY hM hD F hF (covariancePhaseCoefficient α t) b hphase hbcoef
  unfold covariancePolynomialAverage at h
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, hAB,
    abs_of_pos (Real.rpow_pos_of_pos hY0 _)] at h
  have hraw := (div_le_iff₀ (Real.rpow_pos_of_pos hY0 (5 / 6))).mp h
  exact hraw.trans_eq (by ring)

#print axioms prime_covariancePolynomialAverage_real_logarithmic
#print axioms prime_covariance_hybrid_logarithmic

end EllipticFirstMoment
