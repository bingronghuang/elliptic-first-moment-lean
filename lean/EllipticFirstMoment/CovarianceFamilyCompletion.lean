import EllipticFirstMoment.CovarianceTailHeadSummation
import EllipticFirstMoment.CovarianceTailMeanZero

set_option autoImplicit false
set_option maxHeartbeats 2400000

/-!
# Completion of the original covariance polynomial

All lattice sums below are absolutely summable by the actual coefficient
bound. The original pair average is decomposed into its genuine complete
mean, the powerful completion error, and the nontrivial squarefree tail.
The last two terms are bounded by the proved estimates, without taking
either estimate as a new hypothesis. Source awaiting coordinated build.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem covariancePairTerm_lattice_summable (hH : PrimeCubicHasseInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (m n q g : ℕ) (c : ℂ) :
    Summable (fun v : ℤ × ℤ => w ((v.1 : ℝ) / A, (v.2 : ℝ) / B) *
      (c * (covarianceModelPairFactor v.1 v.2 m n q g : ℂ))) := by
  apply (schwartz_model_product_norm_summable w A B hA hB
    (fun v => c * (covarianceModelPairFactor v.1 v.2 m n q g : ℂ))
    (C := ‖c‖ * ((m.divisors.card : ℝ) * n.divisors.card)) ?_).of_norm
  intro v
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (covarianceModelPairFactor_abs_le hH v.1 v.2 m n q g) (norm_nonneg c)

/-- Finite coefficients are arbitrary; their boundedness is not needed
to justify this exact exchange with the full model lattice. -/
theorem covariance_finite_pair_average_eq_sum (hH : PrimeCubicHasseInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (N q g : ℕ) (γ : ℕ → ℕ → ℂ) :
    (∑' v : ℤ × ℤ, w ((v.1 : ℝ) / A, (v.2 : ℝ) / B) *
      (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        γ m n * (covarianceModelPairFactor v.1 v.2 m n q g : ℂ))) / ((A * B : ℝ) : ℂ) =
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, γ m n *
        ((∑' v : ℤ × ℤ, (covarianceModelPairFactor v.1 v.2 m n q g : ℂ) *
          w ((v.1 : ℝ) / A, (v.2 : ℝ) / B)) / ((A * B : ℝ) : ℂ)) := by
  simp_rw [Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun m _ => summable_sum (fun n _ =>
    covariancePairTerm_lattice_summable hH w A B hA hB m n q g (γ m n))), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Summable.tsum_finsetSum (fun n _ =>
    covariancePairTerm_lattice_summable hH w A B hA hB m n q g (γ m n)), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n hn
  have he (v : ℤ × ℤ) : w ((v.1 : ℝ) / A, (v.2 : ℝ) / B) *
      (γ m n * (covarianceModelPairFactor v.1 v.2 m n q g : ℂ)) =
      γ m n * ((covarianceModelPairFactor v.1 v.2 m n q g : ℂ) *
        w ((v.1 : ℝ) / A, (v.2 : ℝ) / B)) := by ring
  simp_rw [he]
  rw [tsum_mul_left]
  ring

noncomputable def covariancePairAverage (w : 𝓢(ℝ × ℝ, ℂ))
    (A B : ℝ) (N d₁ d₂ q g : ℕ) (β b : ℕ → ℂ) : ℂ :=
  (∑' v : ℤ × ℤ, w ((v.1 : ℝ) / A, (v.2 : ℝ) / B) *
    (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
      covarianceComplexPairWeight β b d₁ d₂ m n *
        (covarianceModelPairFactor v.1 v.2 m n q g : ℂ))) / ((A * B : ℝ) : ℂ)

/-- The complete mean on the non-head branch is proved to vanish.
Consequently no complete mean is accidentally subtracted twice. -/
theorem covariancePairAverage_completion (hH : PrimeCubicHasseInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (N d₁ d₂ q g ell : ℕ) (β b : ℕ → ℂ)
    (hq : Squarefree q) (hg : Squarefree g)
    (hq3 : ∀ p ∈ q.primeFactors, 3 < p) (hg3 : ∀ p ∈ g.primeFactors, 3 < p)
    (hqell : q ∣ ell) (hgell : g ∣ ell) :
    covariancePairAverage w A B N d₁ d₂ q g β b - fourierTwo w 0 0 *
      (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        covarianceComplexPairWeight β b d₁ d₂ m n *
          (covarianceIndexCompleteAverage m n q g : ℂ)) =
      (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        if squarefreePart (m * n) ∣ ell then
          covarianceComplexPairWeight β b d₁ d₂ m n *
            covarianceIndexCompletionError w A B m n q g else 0) +
      (∑' v : ℤ × ℤ, w ((v.1 : ℝ) / A, (v.2 : ℝ) / B) *
        (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          if ¬ squarefreePart (m * n) ∣ ell then
            covarianceComplexPairWeight β b d₁ d₂ m n *
              (covarianceModelPairFactor v.1 v.2 m n q g : ℂ) else 0)) / ((A * B : ℝ) : ℂ) := by
  let W := covarianceComplexPairWeight β b d₁ d₂
  have he (v : ℤ × ℤ) (m n : ℕ) :
      (if ¬ squarefreePart (m * n) ∣ ell then
        W m n * (covarianceModelPairFactor v.1 v.2 m n q g : ℂ) else 0) =
      (if ¬ squarefreePart (m * n) ∣ ell then W m n else 0) *
        (covarianceModelPairFactor v.1 v.2 m n q g : ℂ) := by split_ifs <;> simp
  change covariancePairAverage w A B N d₁ d₂ q g β b - fourierTwo w 0 0 *
    (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, W m n *
      (covarianceIndexCompleteAverage m n q g : ℂ)) = _
  unfold covariancePairAverage
  dsimp only [W] at he
  simp_rw [he]
  rw [covariance_finite_pair_average_eq_sum hH w A B hA hB,
    covariance_finite_pair_average_eq_sum hH w A B hA hB]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hhead : squarefreePart (m * n) ∣ ell
  · simp only [hhead, not_true_eq_false, if_true, if_false, zero_mul, add_zero,
      covarianceIndexCompletionError]
    dsimp only [W]
    ring
  · have hz := covarianceIndexCompleteAverage_zero_of_not_head
      (by have := (Finset.mem_Icc.mp hm).1; omega : m ≠ 0)
      (by have := (Finset.mem_Icc.mp hn).1; omega : n ≠ 0)
      hq hg hq3 hg3 hqell hgell hhead
    simp only [hhead, not_false_eq_true, if_true, if_false, hz, Complex.ofReal_zero,
      mul_zero, sub_zero, zero_add]

/-- Every actual index and every head has been summed. Constants are
uniform in the scales, cutoffs, twists and bounded complex coefficients. -/
theorem covariancePairAverage_error_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ A B : ℝ, 1 ≤ A → 1 ≤ B →
      ∀ ell q g N d₁ d₂ : ℕ, Squarefree ell → ell.Coprime 6 →
      Squarefree q → Squarefree g → (∀ p ∈ q.primeFactors, 3 < p) →
      (∀ p ∈ g.primeFactors, 3 < p) → q ∣ ell → g ∣ ell → 0 < N →
      ∀ β b : ℕ → ℂ, ‖b d₁‖ ≤ 1 → ‖b d₂‖ ≤ 1 → (∀ n, ‖β n‖ ≤ 1) →
      ‖covariancePairAverage w A B N d₁ d₂ q g β b - fourierTwo w 0 0 *
        (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          covarianceComplexPairWeight β b d₁ d₂ m n *
            (covarianceIndexCompleteAverage m n q g : ℂ))‖ ≤
        C * (((ell : ℝ) * N) ^ η *
          ((ell : ℝ) * N / A + (ell : ℝ) * N / B + (ell : ℝ) ^ 2 * (N : ℝ) ^ 2 / (A * B)) +
          ((ell : ℝ) * ((N ^ 2 : ℕ) : ℝ) * A * B) ^ ε *
            (ell : ℝ) ^ (3 + η) * ((N ^ 2 : ℕ) : ℝ) ^ η *
            PolynomialFullHead.momentTerms A B (N ^ 2 : ℕ)) := by
  obtain ⟨C₀, hC₀, hhead⟩ := covariance_powerful_completion_error poisson hH w hη
  obtain ⟨S, C₁, hC₁, htail⟩ := covariance_nontrivial_tail_average_bound poisson hMS hH hε hη
  let W : ℝ := (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  have hW : 0 ≤ W := apply_nonneg _ _
  refine ⟨C₀ + C₁ * W, by positivity, ?_⟩
  intro A B hA hB ell q g N d₁ d₂ hellsf hell6 hq hg hq3 hg3 hqell hgell hN β b hb₁ hb₂ hβ
  have hA0 := zero_lt_one.trans_le hA
  have hB0 := zero_lt_one.trans_le hB
  have hell := Nat.pos_of_ne_zero hellsf.ne_zero
  have hh := hhead ell N q g d₁ d₂ hell hN hq hg hq3 hg3 hqell hgell
    A B hA0 hB0 β b hb₁ hb₂ (fun n _ => hβ n)
  have ht := htail w A B hA hB ell q g N d₁ d₂ hellsf hell6 hq hg hq3 hg3
    hqell hgell hN β b hb₁ hb₂ hβ
  rw [covariancePairAverage_completion hH w A B hA0 hB0 N d₁ d₂ q g ell β b
    hq hg hq3 hg3 hqell hgell]
  apply (norm_add_le _ _).trans
  apply (add_le_add hh ht).trans
  have hHterm : 0 ≤ ((ell : ℝ) * N) ^ η *
      ((ell : ℝ) * N / A + (ell : ℝ) * N / B + (ell : ℝ) ^ 2 * (N : ℝ) ^ 2 / (A * B)) := by positivity
  have hTterm : 0 ≤ ((ell : ℝ) * ((N ^ 2 : ℕ) : ℝ) * A * B) ^ ε *
      (ell : ℝ) ^ (3 + η) * ((N ^ 2 : ℕ) : ℝ) ^ η *
      PolynomialFullHead.momentTerms A B (N ^ 2 : ℕ) := by
    unfold PolynomialFullHead.momentTerms
    positivity
  change C₀ * _ * _ + C₁ * W * _ * _ * _ * _ ≤ _
  nlinarith [mul_nonneg hC₀.le hTterm, mul_nonneg (mul_nonneg hC₁.le hW) hHterm]

noncomputable def covariancePolynomialAverage (w : 𝓢(ℝ × ℝ, ℂ))
    (A B : ℝ) (D : Finset ℕ) (N : ℕ) (β b : ℕ → ℂ) : ℂ :=
  (∑' v : ℤ × ℤ, w ((v.1 : ℝ) / A, (v.2 : ℝ) / B) *
    ((‖covariancePolynomial D N β b v.1 v.2‖ ^ 2 : ℝ) : ℂ)) / ((A * B : ℝ) : ℂ)

theorem covariancePolynomialAverage_eq_pairs (hH : PrimeCubicHasseInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (D : Finset ℕ) (N : ℕ) (hD : ∀ d ∈ D, 0 < d) (β b : ℕ → ℂ) :
    covariancePolynomialAverage w A B D N β b =
      ∑ d₁ ∈ D, ∑ d₂ ∈ D, covariancePairAverage w A B N d₁ d₂
        (covarianceTwistQuotient d₁ d₂) (d₁.gcd d₂) β b := by
  have hs (d₁ d₂ : ℕ) : Summable (fun v : ℤ × ℤ =>
      w ((v.1 : ℝ) / A, (v.2 : ℝ) / B) *
        (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          covarianceComplexPairWeight β b d₁ d₂ m n *
            (covarianceModelPairFactor v.1 v.2 m n
              (covarianceTwistQuotient d₁ d₂) (d₁.gcd d₂) : ℂ))) := by
    simp_rw [Finset.mul_sum]
    exact summable_sum (fun m _ => summable_sum (fun n _ =>
      covariancePairTerm_lattice_summable hH w A B hA hB m n
        (covarianceTwistQuotient d₁ d₂) (d₁.gcd d₂)
        (covarianceComplexPairWeight β b d₁ d₂ m n)))
  unfold covariancePolynomialAverage
  simp_rw [covariancePolynomial_norm_sq_expansion D N hD]
  have he (v : ℤ × ℤ) :
      w ((v.1 : ℝ) / A, (v.2 : ℝ) / B) *
        (∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          covarianceComplexPairWeight β b d₁ d₂ m n *
            (covarianceModelPairFactor v.1 v.2 m n
              (covarianceTwistQuotient d₁ d₂) (d₁.gcd d₂) : ℂ)) =
      ∑ d₁ ∈ D, ∑ d₂ ∈ D,
        w ((v.1 : ℝ) / A, (v.2 : ℝ) / B) *
          (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            covarianceComplexPairWeight β b d₁ d₂ m n *
              (covarianceModelPairFactor v.1 v.2 m n
                (covarianceTwistQuotient d₁ d₂) (d₁.gcd d₂) : ℂ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d₁ hd₁
    rw [Finset.mul_sum]
  simp_rw [he]
  rw [Summable.tsum_finsetSum (fun d₁ _ => summable_sum (fun d₂ _ => hs d₁ d₂)), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d₁ hd₁
  rw [Summable.tsum_finsetSum (fun d₂ _ => hs d₁ d₂), Finset.sum_div]
  rfl

namespace CovarianceFamily

noncomputable def errorShape (A B N : ℝ) : ℝ :=
  N / A + N / B + N ^ 2 / (A * B) + PolynomialFullHead.momentTerms A B (N ^ 2)

theorem errorShape_nonneg {A B N : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hN : 0 ≤ N) :
    0 ≤ errorShape A B N := by
  unfold errorShape PolynomialFullHead.momentTerms
  positivity

/-- The small powers are kept in a single explicit positive parameter.
The period contributes at most Q^6 before the two twists are summed. -/
theorem pair_error_terms_le {ell Q N A B ε η : ℝ}
    (hell : 1 ≤ ell) (hQ : 1 ≤ Q) (hN : 1 ≤ N) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hellQ : ell ≤ Q ^ 2) (hε : 0 ≤ ε) (hη : 0 ≤ η) :
    (ell * N) ^ η * (ell * N / A + ell * N / B + ell ^ 2 * N ^ 2 / (A * B)) +
      (ell * N ^ 2 * A * B) ^ ε * ell ^ (3 + η) * (N ^ 2) ^ η *
        PolynomialFullHead.momentTerms A B (N ^ 2) ≤
      (Q ^ 2 * N ^ 2 * A * B) ^ (ε + η) * Q ^ 6 * errorShape A B N := by
  let T := Q ^ 2 * N ^ 2 * A * B
  have hell0 := zero_lt_one.trans_le hell
  have hQ0 := zero_lt_one.trans_le hQ
  have hN0 := zero_lt_one.trans_le hN
  have hA0 := zero_lt_one.trans_le hA
  have hB0 := zero_lt_one.trans_le hB
  have hQ2 : 1 ≤ Q ^ 2 := one_le_pow₀ hQ
  have hN2 : 1 ≤ N ^ 2 := one_le_pow₀ hN
  have hT : 1 ≤ T := by
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hQ2 hN2) hA) hB
  have hLN2 : ell * N ^ 2 ≤ T := by
    calc
      _ ≤ Q ^ 2 * N ^ 2 := mul_le_mul_of_nonneg_right hellQ (sq_nonneg N)
      _ ≤ Q ^ 2 * N ^ 2 * A := le_mul_of_one_le_right (by positivity) hA
      _ ≤ T := le_mul_of_one_le_right (by positivity) hB
  have hLN : ell * N ≤ T := by
    apply le_trans _ hLN2
    apply mul_le_mul_of_nonneg_left _ hell0.le
    nlinarith
  have hNQ : N ≤ T := by
    apply le_trans _ hLN
    simpa only [mul_comm] using (le_mul_of_one_le_right hN0.le hell)
  have hphead : (ell * N) ^ η ≤ T ^ (ε + η) :=
    (Real.rpow_le_rpow (by positivity) hLN hη).trans
      (Real.rpow_le_rpow_of_exponent_le hT (by linarith))
  have hEll6 : ell ≤ Q ^ 6 := hellQ.trans (pow_le_pow_right₀ hQ (by norm_num : 2 ≤ 6))
  have hEll26 : ell ^ 2 ≤ Q ^ 6 := by
    calc
      _ ≤ (Q ^ 2) ^ 2 := pow_le_pow_left₀ hell0.le hellQ 2
      _ = Q ^ 4 := by ring
      _ ≤ Q ^ 6 := pow_le_pow_right₀ hQ (by norm_num)
  have hEll36 : ell ^ 3 ≤ Q ^ 6 := by
    calc
      _ ≤ (Q ^ 2) ^ 3 := pow_le_pow_left₀ hell0.le hellQ 3
      _ = Q ^ 6 := by ring
  have hhead : (ell * N) ^ η *
      (ell * N / A + ell * N / B + ell ^ 2 * N ^ 2 / (A * B)) ≤
      T ^ (ε + η) * Q ^ 6 * (N / A + N / B + N ^ 2 / (A * B)) := by
    have hh : ell * N / A + ell * N / B + ell ^ 2 * N ^ 2 / (A * B) ≤
        Q ^ 6 * N / A + Q ^ 6 * N / B + Q ^ 6 * N ^ 2 / (A * B) := by
      exact add_le_add (add_le_add
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hEll6 hN0.le) hA0.le)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hEll6 hN0.le) hB0.le))
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hEll26 (sq_nonneg N)) (by positivity))
    calc
      _ ≤ T ^ (ε + η) * (Q ^ 6 * N / A + Q ^ 6 * N / B + Q ^ 6 * N ^ 2 / (A * B)) :=
        mul_le_mul hphead hh (by positivity) (by positivity)
      _ = _ := by ring
  have hptail : (ell * N ^ 2 * A * B) ^ ε * ell ^ (3 + η) * (N ^ 2) ^ η ≤
      T ^ (ε + η) * Q ^ 6 := by
    have hbase : ell * N ^ 2 * A * B ≤ T :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hellQ (sq_nonneg N)) hA0.le) hB0.le
    calc
      _ = ((ell * N ^ 2 * A * B) ^ ε * (ell * N ^ 2) ^ η) * ell ^ 3 := by
        rw [Real.rpow_add hell0, Real.mul_rpow hell0.le (sq_nonneg N),
          show ell ^ (3 : ℝ) = ell ^ (3 : ℕ) from Real.rpow_natCast ell 3]
        ring
      _ ≤ (T ^ ε * T ^ η) * Q ^ 6 :=
        mul_le_mul (mul_le_mul
          (Real.rpow_le_rpow (by positivity) hbase hε)
          (Real.rpow_le_rpow (by positivity) hLN2 hη) (by positivity) (by positivity))
          hEll36 (by positivity) (by positivity)
      _ = _ := by rw [Real.rpow_add (zero_lt_one.trans_le hT)]
  have hm : 0 ≤ PolynomialFullHead.momentTerms A B (N ^ 2) := by
    unfold PolynomialFullHead.momentTerms
    positivity
  calc
    _ ≤ T ^ (ε + η) * Q ^ 6 * (N / A + N / B + N ^ 2 / (A * B)) +
        (T ^ (ε + η) * Q ^ 6) * PolynomialFullHead.momentTerms A B (N ^ 2) :=
      add_le_add hhead (mul_le_mul_of_nonneg_right hptail hm)
    _ = _ := by dsimp only [T, errorShape]; ring

end CovarianceFamily

theorem covariance_lcm_squarefree {d₁ d₂ : ℕ}
    (h₁ : Squarefree d₁) (h₂ : Squarefree d₂) : Squarefree (d₁.lcm d₂) := by
  apply Nat.squarefree_of_factorization_le_one (Nat.lcm_ne_zero h₁.ne_zero h₂.ne_zero)
  intro p
  rw [Nat.factorization_lcm h₁.ne_zero h₂.ne_zero]
  change max (d₁.factorization p) (d₂.factorization p) ≤ 1
  exact max_le (h₁.natFactorization_le_one p) (h₂.natFactorization_le_one p)

theorem covariance_lcm_coprime_six {d₁ d₂ : ℕ}
    (h₁ : d₁.Coprime 6) (h₂ : d₂.Coprime 6) : (d₁.lcm d₂).Coprime 6 :=
  (h₁.mul_left h₂).of_dvd_left (Nat.lcm_dvd_mul d₁ d₂)

theorem covariance_quotient_and_gcd_dvd_lcm {d₁ d₂ : ℕ} (h₁ : 0 < d₁) :
    covarianceTwistQuotient d₁ d₂ ∣ d₁.lcm d₂ ∧ d₁.gcd d₂ ∣ d₁.lcm d₂ := by
  constructor
  · rw [covarianceTwistQuotient_eq]
    exact (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left d₂ h₁)).mul_dvd_of_dvd_of_dvd
      ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d₁ d₂)).trans (Nat.dvd_lcm_left d₁ d₂))
      ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_right d₁ d₂)).trans (Nat.dvd_lcm_right d₁ d₂))
  · exact (Nat.gcd_dvd_left d₁ d₂).trans (Nat.dvd_lcm_left d₁ d₂)

theorem covariance_lcm_le_real_square {d₁ d₂ : ℕ} (h₁ : 0 < d₁) (h₂ : 0 < d₂)
    {Q : ℝ} (hd₁ : (d₁ : ℝ) ≤ Q) (hd₂ : (d₂ : ℝ) ≤ Q) : (d₁.lcm d₂ : ℝ) ≤ Q ^ 2 := by
  have hprod : d₁.lcm d₂ ≤ d₁ * d₂ :=
    Nat.le_of_dvd (mul_pos h₁ h₂) (Nat.lcm_dvd_mul d₁ d₂)
  have hcast : (d₁.lcm d₂ : ℝ) ≤ (d₁ : ℝ) * (d₂ : ℝ) := by exact_mod_cast hprod
  have hQ : 0 ≤ Q := (Nat.cast_nonneg d₁).trans hd₁
  exact hcast.trans (by simpa only [pow_two] using mul_le_mul hd₁ hd₂ (Nat.cast_nonneg d₂) hQ)

/-- The original covariance square, with every pair of twists summed.
The complete contribution is linear in Q and the error is Q^8. -/
theorem covariancePolynomialAverage_scale_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (hηhalf : η < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ A B : ℝ, 1 ≤ A → 1 ≤ B →
      ∀ Q N : ℕ, 0 < Q → 2 ≤ N → ∀ D : Finset ℕ, D ⊆ Finset.Icc 1 Q →
      (∀ d ∈ D, Squarefree d ∧ d.Coprime 6) →
      ∀ β b : ℕ → ℂ, (∀ n, ‖β n‖ ≤ 1) → (∀ d ∈ D, ‖b d‖ ≤ 1) →
      ‖covariancePolynomialAverage w A B D N β b‖ ≤
        C * ((Q : ℝ) ^ 2 * (N : ℝ) ^ 2 * A * B) ^ (ε + η) *
          ((Q : ℝ) + (Q : ℝ) ^ 8 * CovarianceFamily.errorShape A B N) := by
  obtain ⟨C₀, hC₀, hpair⟩ := covariancePairAverage_error_bound poisson hMS hH w hε hη
  obtain ⟨C₁, hC₁, hmean⟩ := covarianceCompletePolynomial_uniform hH hη hηhalf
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
  have hT1 : 1 ≤ T := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hQ1) (one_le_pow₀ hN1)) hA) hB
  have hNT : (N : ℝ) ≤ T := by
    calc
      _ ≤ (N : ℝ) ^ 2 := by nlinarith
      _ ≤ (Q : ℝ) ^ 2 * (N : ℝ) ^ 2 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hQ1)
      _ ≤ (Q : ℝ) ^ 2 * (N : ℝ) ^ 2 * A := le_mul_of_one_le_right (by positivity) hA
      _ ≤ T := le_mul_of_one_le_right (by positivity) hB
  have hNP : (N : ℝ) ^ η ≤ P :=
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hNT hη.le).trans
      (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith))
  have hmain : ‖fourierTwo w 0 0 * covarianceCompletePolynomial D N β b‖ ≤ C₂ * P * Q := by
    rw [norm_mul]
    calc
      _ ≤ ‖fourierTwo w 0 0‖ * (C₁ * (Q : ℝ) * (N : ℝ) ^ η) :=
        mul_le_mul_of_nonneg_left (hmean Q N hN D hDQ hD β b (fun n _ => hβ n) hb) (norm_nonneg _)
      _ = C₂ * (Q : ℝ) * (N : ℝ) ^ η := by dsimp only [C₂]; ring
      _ ≤ C₂ * (Q : ℝ) * P := mul_le_mul_of_nonneg_left hNP (by positivity)
      _ = _ := by ring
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
    _ ≤ C₀ * P * (Q : ℝ) ^ 8 * E + C₂ * P * Q := add_le_add herror hmain
    _ ≤ (C₀ + C₂) * P * ((Q : ℝ) + (Q : ℝ) ^ 8 * E) := by
      nlinarith [mul_nonneg (mul_nonneg hC₀.le hP) (Nat.cast_nonneg Q),
        mul_nonneg (mul_nonneg (mul_nonneg hC₂ hP) (pow_nonneg (Nat.cast_nonneg Q) 8)) hE]
    _ = _ := rfl

#print axioms covariancePairTerm_lattice_summable
#print axioms covariance_finite_pair_average_eq_sum
#print axioms covariancePairAverage
#print axioms covariancePairAverage_completion
#print axioms covariancePairAverage_error_bound
#print axioms covariancePolynomialAverage
#print axioms covariancePolynomialAverage_eq_pairs
#print axioms CovarianceFamily.errorShape
#print axioms CovarianceFamily.errorShape_nonneg
#print axioms CovarianceFamily.pair_error_terms_le
#print axioms covariance_lcm_squarefree
#print axioms covariance_lcm_coprime_six
#print axioms covariance_quotient_and_gcd_dvd_lcm
#print axioms covariance_lcm_le_real_square
#print axioms covariancePolynomialAverage_scale_bound

end EllipticFirstMoment
