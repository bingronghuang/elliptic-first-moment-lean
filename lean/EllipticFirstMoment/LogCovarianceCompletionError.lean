import EllipticFirstMoment.CovarianceHybrid

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! The actual smooth covariance average minus its complete main term.
This separates the already proved completion error from any chosen
bound for the complete main term. There is no new analytic input. -/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem covariancePolynomialAverage_completion_error
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ A B : ℝ, 1 ≤ A → 1 ≤ B →
      ∀ Q N : ℕ, 0 < Q → 2 ≤ N → ∀ D : Finset ℕ, D ⊆ Finset.Icc 1 Q →
      (∀ d ∈ D, Squarefree d ∧ d.Coprime 6) →
      ∀ β b : ℕ → ℂ, (∀ n, ‖β n‖ ≤ 1) → (∀ d ∈ D, ‖b d‖ ≤ 1) →
      ‖covariancePolynomialAverage w A B D N β b -
        fourierTwo w 0 0 * covarianceCompletePolynomial D N β b‖ ≤
          C * ((Q : ℝ) ^ 2 * (N : ℝ) ^ 2 * A * B) ^ (ε + η) *
            (Q : ℝ) ^ 8 * CovarianceFamily.errorShape A B N := by
  obtain ⟨C₀, hC₀, hpair⟩ := covariancePairAverage_error_bound poisson hMS hH w hε hη
  refine ⟨C₀, hC₀, ?_⟩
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
  have he : covariancePolynomialAverage w A B D N β b =
      (∑ d₁ ∈ D, ∑ d₂ ∈ D, R d₁ d₂) + fourierTwo w 0 0 *
        covarianceCompletePolynomial D N β b := by
    rw [covariancePolynomialAverage_eq_pairs hH w A B hA0 hB0 D N hdpos]
    simp only [R, covarianceCompletePolynomial, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    ring
  rw [he, add_sub_cancel_right]
  exact herror

#print axioms covariancePolynomialAverage_completion_error

end EllipticFirstMoment