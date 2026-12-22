import EllipticFirstMoment.LogCovarianceComplete
import EllipticFirstMoment.CovarianceHybrid

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! The complete logarithmic main term is kept separate from the
small-power completion error. The actual common complex coefficients
and both original index cutoffs are unchanged. -/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem covariancePolynomialAverage_scale_logarithmic
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (w : 𝓢(ℝ × ℝ, ℂ))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (hηhalf : η < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ A B : ℝ, 1 ≤ A → 1 ≤ B →
      ∀ Q N : ℕ, 0 < Q → 2 ≤ N → ∀ D : Finset ℕ, D ⊆ Finset.Icc 1 Q →
      (∀ d ∈ D, Squarefree d ∧ d.Coprime 6) →
      ∀ β b : ℕ → ℂ, (∀ n, ‖β n‖ ≤ 1) → (∀ d ∈ D, ‖b d‖ ≤ 1) →
      ‖covariancePolynomialAverage w A B D N β b‖ ≤
        C * ((Q : ℝ) * Real.log N +
          ((Q : ℝ) ^ 2 * (N : ℝ) ^ 2 * A * B) ^ (ε + η) *
            (Q : ℝ) ^ 8 * CovarianceFamily.errorShape A B N) := by
  obtain ⟨C₀, hC₀, hpair⟩ := covariancePairAverage_error_bound poisson hMS hH w hε hη
  obtain ⟨C₁, hC₁, hmean⟩ := covarianceCompletePolynomial_logarithmic hH hMertens hη hηhalf
  let C₂ := ‖fourierTwo w 0 0‖ * C₁
  have hC₂ : 0 ≤ C₂ := mul_nonneg (norm_nonneg _) hC₁.le
  refine ⟨C₀ + C₂, by positivity, ?_⟩
  intro A B hA hB Q N hQ hN D hDQ hD β b hβ hb
  have hA0 := zero_lt_one.trans_le hA
  have hB0 := zero_lt_one.trans_le hB
  have hN0 : 0 < N := by omega
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  have hdpos : ∀ d ∈ D, 0 < d := fun d hd => (Finset.mem_Icc.mp (hDQ hd)).1
  have hdle : ∀ d ∈ D, (d : ℝ) ≤ Q := by
    intro d hd
    exact_mod_cast (Finset.mem_Icc.mp (hDQ hd)).2
  let T : ℝ := (Q : ℝ) ^ 2 * (N : ℝ) ^ 2 * A * B
  let P : ℝ := T ^ (ε + η)
  let E : ℝ := CovarianceFamily.errorShape A B N
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hE : 0 ≤ E := CovarianceFamily.errorShape_nonneg hA0.le hB0.le (Nat.cast_nonneg N)
  let R (d₁ d₂ : ℕ) : ℂ := covariancePairAverage w A B N d₁ d₂
      (covarianceTwistQuotient d₁ d₂) (d₁.gcd d₂) β b - fourierTwo w 0 0 *
        (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          covarianceComplexPairWeight β b d₁ d₂ m n *
            (covarianceIndexCompleteAverage m n
              (covarianceTwistQuotient d₁ d₂) (d₁.gcd d₂) : ℂ))
  have hR (d₁ : ℕ) (hd₁ : d₁ ∈ D) (d₂ : ℕ) (hd₂ : d₂ ∈ D) :
      ‖R d₁ d₂‖ ≤ C₀ * P * (Q : ℝ) ^ 6 * E := by
    have hsf := covariance_lcm_squarefree (hD d₁ hd₁).1 (hD d₂ hd₂).1
    have h6 := covariance_lcm_coprime_six (hD d₁ hd₁).2 (hD d₂ hd₂).2
    have hqsf := covarianceTwistQuotient_squarefree (hD d₁ hd₁).1 (hD d₂ hd₂).1
    have hgsf := (hD d₁ hd₁).1.squarefree_of_dvd (Nat.gcd_dvd_left d₁ d₂)
    have hq6 := covarianceTwistQuotient_coprime_six (hD d₁ hd₁).2 (hD d₂ hd₂).2
    have hg6 := (hD d₁ hd₁).2.of_dvd_left (Nat.gcd_dvd_left d₁ d₂)
    obtain ⟨hqell, hgell⟩ := covariance_quotient_and_gcd_dvd_lcm (hdpos d₁ hd₁)
    have he := hpair A B hA hB (d₁.lcm d₂) (covarianceTwistQuotient d₁ d₂)
      (d₁.gcd d₂) N d₁ d₂ hsf h6 hqsf hgsf
      (fun p hp => prime_factor_gt_three_of_coprime_six hq6 hp)
      (fun p hp => prime_factor_gt_three_of_coprime_six hg6 hp)
      hqell hgell hN0 β b (hb d₁ hd₁) (hb d₂ hd₂) hβ
    have hell1 : (1 : ℝ) ≤ d₁.lcm d₂ := by
      exact_mod_cast Nat.pos_of_ne_zero hsf.ne_zero
    have hs := CovarianceFamily.pair_error_terms_le hell1 hQ1 hN1 hA hB
      (covariance_lcm_le_real_square (hdpos d₁ hd₁) (hdpos d₂ hd₂) (hdle d₁ hd₁) (hdle d₂ hd₂))
      hε.le hη.le
    simp only [Nat.cast_pow] at he
    apply he.trans
    calc
      _ ≤ C₀ * (P * (Q : ℝ) ^ 6 * E) := mul_le_mul_of_nonneg_left hs hC₀.le
      _ = _ := by ring
  have hcard : (D.card : ℝ) ≤ Q := by
    have hc := Finset.card_le_card hDQ
    have hc' : D.card ≤ Q := by simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hc
    exact_mod_cast hc'
  have herror : ‖∑ d₁ ∈ D, ∑ d₂ ∈ D, R d₁ d₂‖ ≤ C₀ * P * (Q : ℝ) ^ 8 * E := by
    calc
      _ ≤ ∑ d₁ ∈ D, ∑ d₂ ∈ D, ‖R d₁ d₂‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun d₁ _ => norm_sum_le _ _))
      _ ≤ ∑ _d₁ ∈ D, ∑ _d₂ ∈ D, C₀ * P * (Q : ℝ) ^ 6 * E :=
        Finset.sum_le_sum (fun d₁ hd₁ => Finset.sum_le_sum (fun d₂ hd₂ => hR d₁ hd₁ d₂ hd₂))
      _ = (D.card : ℝ) ^ 2 * (C₀ * P * (Q : ℝ) ^ 6 * E) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ (Q : ℝ) ^ 2 * (C₀ * P * (Q : ℝ) ^ 6 * E) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) (by positivity)
      _ = _ := by ring
  have hlog : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hmain : ‖fourierTwo w 0 0 * covarianceCompletePolynomial D N β b‖ ≤
      C₂ * (Q : ℝ) * Real.log N := by
    rw [norm_mul]
    calc
      _ ≤ ‖fourierTwo w 0 0‖ * (C₁ * (Q : ℝ) * Real.log N) :=
        mul_le_mul_of_nonneg_left
          (hmean Q N hN D hDQ hD β b (fun n _ => hβ n) hb) (norm_nonneg _)
      _ = _ := by dsimp only [C₂]; ring
  have he : covariancePolynomialAverage w A B D N β b =
      (∑ d₁ ∈ D, ∑ d₂ ∈ D, R d₁ d₂) + fourierTwo w 0 0 *
        covarianceCompletePolynomial D N β b := by
    rw [covariancePolynomialAverage_eq_pairs hH w A B hA0 hB0 D N hdpos]
    simp only [R, covarianceCompletePolynomial, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    ring
  rw [he]
  calc
    _ ≤ ‖∑ d₁ ∈ D, ∑ d₂ ∈ D, R d₁ d₂‖ +
        ‖fourierTwo w 0 0 * covarianceCompletePolynomial D N β b‖ := norm_add_le _ _
    _ ≤ C₀ * P * (Q : ℝ) ^ 8 * E + C₂ * (Q : ℝ) * Real.log N :=
      add_le_add herror hmain
    _ ≤ (C₀ + C₂) * ((Q : ℝ) * Real.log N + P * (Q : ℝ) ^ 8 * E) := by
      nlinarith [mul_nonneg (mul_nonneg hC₀.le (Nat.cast_nonneg Q)) hlog,
        mul_nonneg (mul_nonneg (mul_nonneg hC₂ hP)
          (pow_nonneg (Nat.cast_nonneg Q) 8)) hE]
    _ = _ := rfl

/-- The height-specialized complete term is Q log N. Only the
three-term completion error carries the arbitrary small power. -/
theorem covariancePolynomialAverage_height_logarithmic
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y → ∀ Q N : ℕ, 0 < Q → 2 ≤ N →
      ∀ D : Finset ℕ, D ⊆ Finset.Icc 1 Q →
      (∀ d ∈ D, Squarefree d ∧ d.Coprime 6) →
      ∀ β b : ℕ → ℂ, (∀ n ∈ Finset.Icc 1 N, ‖β n‖ ≤ 1) →
      (∀ d ∈ D, ‖b d‖ ≤ 1) →
      ‖covariancePolynomialAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) D N β b‖ ≤
        C * ((Q : ℝ) * Real.log N +
          (Y * Q * N) ^ κ * (Q : ℝ) ^ 8 * CovarianceFamily.heightShape Y N) := by
  let δ : ℝ := min (κ / 8) (1 / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδhalf : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδκ : 4 * δ ≤ κ := by
    have := min_le_left (κ / 8) (1 / 4)
    dsimp only [δ]
    linarith
  obtain ⟨C₀, hC₀, hb⟩ :=
    covariancePolynomialAverage_scale_logarithmic poisson hMS hH hMertens w hδ hδ hδhalf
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
    (by exact_mod_cast hQ : (1 : ℝ) ≤ Q)
    (by exact_mod_cast (show 1 ≤ N by omega) : (1 : ℝ) ≤ N) hδ.le hδκ
  have hshape := CovarianceFamily.errorShape_at_height_le hY1 N
  have herror :
      ((Q : ℝ) ^ 2 * (N : ℝ) ^ 2 * Y ^ (1 / 3 : ℝ) * Real.sqrt Y) ^ (δ + δ) *
          (Q : ℝ) ^ 8 * CovarianceFamily.errorShape (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) N ≤
        (Y * Q * N) ^ κ * (Q : ℝ) ^ 8 * (4 * CovarianceFamily.heightShape Y N) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hpow (by positivity)) hshape
      (CovarianceFamily.errorShape_nonneg (by positivity) (by positivity) (Nat.cast_nonneg _))
      (by positivity)
  have hmain0 : 0 ≤ (Q : ℝ) * Real.log (N : ℝ) :=
    mul_nonneg (Nat.cast_nonneg Q)
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))
  rw [he]
  calc
    _ ≤ C₀ * ((Q : ℝ) * Real.log N +
        ((Q : ℝ) ^ 2 * (N : ℝ) ^ 2 * Y ^ (1 / 3 : ℝ) * Real.sqrt Y) ^ (δ + δ) *
          (Q : ℝ) ^ 8 * CovarianceFamily.errorShape (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) N) :=
      hb _ _ hs.1 hs.2.1 Q N hQ hN D hDQ hD γ b hγ hbcoef
    _ ≤ C₀ * ((Q : ℝ) * Real.log N +
        (Y * Q * N) ^ κ * (Q : ℝ) ^ 8 * (4 * CovarianceFamily.heightShape Y N)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl herror) hC₀.le
    _ ≤ (4 * C₀) * ((Q : ℝ) * Real.log N +
        (Y * Q * N) ^ κ * (Q : ℝ) ^ 8 * CovarianceFamily.heightShape Y N) := by
      nlinarith [mul_nonneg hC₀.le hmain0]

#print axioms covariancePolynomialAverage_scale_logarithmic
#print axioms covariancePolynomialAverage_height_logarithmic

end EllipticFirstMoment
