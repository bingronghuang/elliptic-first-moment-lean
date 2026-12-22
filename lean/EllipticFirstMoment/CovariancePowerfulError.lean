import EllipticFirstMoment.CovarianceHeadMean
import EllipticFirstMoment.CovariancePowerfulMass

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Summing the actual powerful covariance completion error

The complex coefficient and conjugate coefficient are kept in the
original finite square. The exact index complete mean is subtracted
before taking norms. The proved small-period completion and the full
double-index mass then give the three completion errors, uniformly in
both scales, twists, and bounded coefficient families.

This is the branch squarefreePart(m*n) dividing ell. The remaining
squarefree branch and the final twist-family sum are separate steps.
Only ordinary two-dimensional Poisson and Hasse remain as upstream
parameters. Source awaiting root-controlled compilation and axiom audit.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem covarianceHeadPeriod_le_radical {ell : ℕ} (hell : 0 < ell) (s : ℕ) :
    covarianceHeadPeriod ell s ≤
      covarianceSmallModulus * (ell * ∏ p ∈ s.primeFactors, p) := by
  apply Nat.mul_le_mul_left
  apply Nat.le_of_dvd
  · exact mul_pos hell (Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos))
  · exact Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)

/-- The actual normalized completion error, with its actual index mean. -/
noncomputable def covarianceIndexCompletionError (w : 𝓢(ℝ × ℝ, ℂ))
    (A B : ℝ) (m n q g : ℕ) : ℂ :=
  (∑' z : ℤ × ℤ, (covarianceModelPairFactor z.1 z.2 m n q g : ℂ) *
    w ((z.1 : ℝ) / A, (z.2 : ℝ) / B)) / ((A * B : ℝ) : ℂ) -
      fourierTwo w 0 0 * (covarianceIndexCompleteAverage m n q g : ℂ)

theorem covarianceComplexPairWeight_norm_le_sqrt {β b : ℕ → ℂ} {d₁ d₂ m n : ℕ}
    (hb₁ : ‖b d₁‖ ≤ 1) (hb₂ : ‖b d₂‖ ≤ 1)
    (hβm : ‖β m‖ ≤ 1) (hβn : ‖β n‖ ≤ 1) :
    ‖covarianceComplexPairWeight β b d₁ d₂ m n‖ ≤ 1 / Real.sqrt (m * n : ℕ) := by
  apply (covarianceComplexPairWeight_norm_le hb₁ hb₂ hβm hβn).trans
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  simpa only [abs_mul, one_mul] using mul_le_mul
    (jacobiSym_real_abs_le_one (m : ℤ) d₁) (jacobiSym_real_abs_le_one (n : ℤ) d₂)
    (abs_nonneg _) zero_le_one

/-- Each original weighted term is bounded by the u=1 and u=2 masses.
The common coefficients have not been replaced inside the error. -/
theorem covariance_weighted_head_error_le_mass (poisson : StandardPoissonTwo)
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    {β b : ℕ → ℂ} {d₁ d₂ m n q g ell : ℕ}
    (hb₁ : ‖b d₁‖ ≤ 1) (hb₂ : ‖b d₂‖ ≤ 1)
    (hβm : ‖β m‖ ≤ 1) (hβn : ‖β n‖ ≤ 1)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hell : 0 < ell) (hm : m ≠ 0) (hn : n ≠ 0) (hq : Squarefree q) (hg : Squarefree g)
    (hq3 : ∀ p ∈ q.primeFactors, 3 < p) (hg3 : ∀ p ∈ g.primeFactors, 3 < p)
    (hqell : q ∣ ell) (hgell : g ∣ ell)
    (hhead : squarefreePart (m * n) ∣ ell) :
    ‖covarianceComplexPairWeight β b d₁ d₂ m n *
      covarianceIndexCompletionError w A B m n q g‖ ≤
      (16 * ((Finset.Iic (4, 0)).sup
        (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) (fourierTwoSchwartzCLM w)) *
        ((2 * covarianceSmallModulus * ell / A + 2 * covarianceSmallModulus * ell / B) *
            ((m.divisors.card : ℝ) * (n.divisors.card : ℝ) * covariancePowerfulIndexWeight 1 (m * n)) +
          (4 * (covarianceSmallModulus : ℝ) ^ 2 * (ell : ℝ) ^ 2 / (A * B)) *
            ((m.divisors.card : ℝ) * (n.divisors.card : ℝ) * covariancePowerfulIndexWeight 2 (m * n))) := by
  let M : ℝ := 16 * ((Finset.Iic (4, 0)).sup
    (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) (fourierTwoSchwartzCLM w)
  let c := covarianceHeadPeriod ell (powerfulPart (m * n))
  let R : ℝ := ((∏ p ∈ (powerfulPart (m * n)).primeFactors, p : ℕ) : ℝ)
  let T : ℝ := (m.divisors.card : ℝ) * (n.divisors.card : ℝ)
  have hM : 0 ≤ M := mul_nonneg (by norm_num) (apply_nonneg _ _)
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hR : 0 ≤ R := Nat.cast_nonneg _
  have hc : (c : ℝ) ≤ (covarianceSmallModulus : ℝ) * (ell : ℝ) * R := by
    have h : c ≤ covarianceSmallModulus * ell *
        ∏ p ∈ (powerfulPart (m * n)).primeFactors, p := by
      simpa only [mul_assoc] using covarianceHeadPeriod_le_radical hell (powerfulPart (m * n))
    dsimp only [R]
    exact_mod_cast h
  have hc2 : (c : ℝ) ^ 2 ≤ ((covarianceSmallModulus : ℝ) * (ell : ℝ) * R) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg c) hc 2
  have hshape : 2 * (c : ℝ) / A + 2 * (c : ℝ) / B + 4 * (c : ℝ) ^ 2 / (A * B) ≤
      2 * ((covarianceSmallModulus : ℝ) * ell * R) / A +
        2 * ((covarianceSmallModulus : ℝ) * ell * R) / B +
        4 * ((covarianceSmallModulus : ℝ) * ell * R) ^ 2 / (A * B) := by
    exact add_le_add (add_le_add
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) hA.le)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) hB.le))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc2 (by norm_num)) (mul_pos hA hB).le)
  have herror : ‖covarianceIndexCompletionError w A B m n q g‖ ≤
      M * T * (2 * (c : ℝ) / A + 2 * (c : ℝ) / B + 4 * (c : ℝ) ^ 2 / (A * B)) :=
    covariance_head_index_completion_error poisson hH w hA hB hell hm hn hq hg hq3 hg3
      hqell hgell hhead
  rw [norm_mul]
  calc
    _ ≤ (1 / Real.sqrt (m * n : ℕ)) *
        (M * T * (2 * (c : ℝ) / A + 2 * (c : ℝ) / B + 4 * (c : ℝ) ^ 2 / (A * B))) :=
      mul_le_mul (covarianceComplexPairWeight_norm_le_sqrt hb₁ hb₂ hβm hβn) herror
        (norm_nonneg _) (by positivity)
    _ ≤ (1 / Real.sqrt (m * n : ℕ)) *
        (M * T * (2 * ((covarianceSmallModulus : ℝ) * ell * R) / A +
          2 * ((covarianceSmallModulus : ℝ) * ell * R) / B +
          4 * ((covarianceSmallModulus : ℝ) * ell * R) ^ 2 / (A * B))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hshape (mul_nonneg hM hT)) (by positivity)
    _ = _ := by
      simp only [covariancePowerfulIndexWeight, Real.rpow_one, Real.rpow_two]
      dsimp only [M, T, R]
      ring

/-- The complete powerful-branch error in the original two-index square.
The constant precedes both scales, all indices and all bounded coefficients. -/
theorem covariance_powerful_completion_error (poisson : StandardPoissonTwo)
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ)) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ ell N q g d₁ d₂ : ℕ, 0 < ell → 0 < N →
      Squarefree q → Squarefree g → (∀ p ∈ q.primeFactors, 3 < p) →
      (∀ p ∈ g.primeFactors, 3 < p) → q ∣ ell → g ∣ ell →
      ∀ A B : ℝ, 0 < A → 0 < B → ∀ β b : ℕ → ℂ,
      ‖b d₁‖ ≤ 1 → ‖b d₂‖ ≤ 1 → (∀ n ∈ Finset.Icc 1 N, ‖β n‖ ≤ 1) →
      ‖∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        if squarefreePart (m * n) ∣ ell then
          covarianceComplexPairWeight β b d₁ d₂ m n *
            covarianceIndexCompletionError w A B m n q g else 0‖ ≤
        C * ((ell : ℝ) * N) ^ η *
          ((ell : ℝ) * N / A + (ell : ℝ) * N / B + (ell : ℝ) ^ 2 * (N : ℝ) ^ 2 / (A * B)) := by
  obtain ⟨C₁, hC₁, hmass₁⟩ := covariance_head_pair_mass_bound (u := 1) (by norm_num) hη
  obtain ⟨C₂, hC₂, hmass₂⟩ := covariance_head_pair_mass_bound (u := 2) (by norm_num) hη
  let M : ℝ := 16 * ((Finset.Iic (4, 0)).sup
    (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) (fourierTwoSchwartzCLM w)
  let K₁ : ℝ := M * 2 * covarianceSmallModulus * C₁
  let K₂ : ℝ := M * 4 * (covarianceSmallModulus : ℝ) ^ 2 * C₂
  have hM : 0 ≤ M := mul_nonneg (by norm_num) (apply_nonneg _ _)
  have hK₁ : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp only [K₂]; positivity
  refine ⟨K₁ + K₂ + 1, by positivity, ?_⟩
  intro ell N q g d₁ d₂ hell hN hq hg hq3 hg3 hqell hgell A B hA hB β b hb₁ hb₂ hβ
  let F : ℝ → ℕ → ℕ → ℝ := fun u m n =>
    if squarefreePart (m * n) ∣ ell then
      (m.divisors.card : ℝ) * (n.divisors.card : ℝ) * covariancePowerfulIndexWeight u (m * n) else 0
  let a : ℝ := 2 * covarianceSmallModulus * ell / A + 2 * covarianceSmallModulus * ell / B
  let c : ℝ := 4 * (covarianceSmallModulus : ℝ) ^ 2 * (ell : ℝ) ^ 2 / (A * B)
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hpoint (m : ℕ) (hm : m ∈ Finset.Icc 1 N) (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      ‖if squarefreePart (m * n) ∣ ell then
        covarianceComplexPairWeight β b d₁ d₂ m n * covarianceIndexCompletionError w A B m n q g
        else 0‖ ≤ M * (a * F 1 m n + c * F 2 m n) := by
    by_cases hhead : squarefreePart (m * n) ∣ ell
    · simp only [F, if_pos hhead]
      exact covariance_weighted_head_error_le_mass poisson hH w hb₁ hb₂ (hβ m hm) (hβ n hn)
        hA hB hell (by have := (Finset.mem_Icc.mp hm).1; omega)
        (by have := (Finset.mem_Icc.mp hn).1; omega) hq hg hq3 hg3 hqell hgell hhead
    · simp only [F, if_neg hhead, norm_zero, mul_zero, add_zero, le_refl]
  have hpow₁ : (ell : ℝ) ^ η * (N : ℝ) ^ (1 + η) =
      ((ell : ℝ) * N) ^ η * (N : ℝ) := by
    rw [Real.mul_rpow (Nat.cast_nonneg ell) (Nat.cast_nonneg N),
      Real.rpow_add (Nat.cast_pos.mpr hN), Real.rpow_one]
    ring
  have hpow₂ : (ell : ℝ) ^ η * (N : ℝ) ^ (2 + η) =
      ((ell : ℝ) * N) ^ η * (N : ℝ) ^ 2 := by
    rw [Real.mul_rpow (Nat.cast_nonneg ell) (Nat.cast_nonneg N),
      Real.rpow_add (Nat.cast_pos.mpr hN), Real.rpow_two]
    ring
  calc
    _ ≤ ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        ‖if squarefreePart (m * n) ∣ ell then
          covarianceComplexPairWeight β b d₁ d₂ m n * covarianceIndexCompletionError w A B m n q g
          else 0‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum (fun m _ => norm_sum_le _ _))
    _ ≤ ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, M * (a * F 1 m n + c * F 2 m n) :=
      Finset.sum_le_sum (fun m hm => Finset.sum_le_sum (fun n hn => hpoint m hm n hn))
    _ = M * (a * (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, F 1 m n) +
        c * (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, F 2 m n)) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ M * (a * (C₁ * (ell : ℝ) ^ η * (N : ℝ) ^ (1 + η)) +
        c * (C₂ * (ell : ℝ) ^ η * (N : ℝ) ^ (2 + η))) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (hmass₁ ell N hell hN) ha)
        (mul_le_mul_of_nonneg_left (hmass₂ ell N hell hN) hc)) hM
    _ = ((ell : ℝ) * N) ^ η *
        (K₁ * ((ell : ℝ) * N / A + (ell : ℝ) * N / B) +
          K₂ * ((ell : ℝ) ^ 2 * (N : ℝ) ^ 2 / (A * B))) := by
      rw [mul_assoc C₁, hpow₁, mul_assoc C₂, hpow₂]
      dsimp only [a, c, K₁, K₂]
      ring
    _ ≤ ((ell : ℝ) * N) ^ η *
        ((K₁ + K₂ + 1) * ((ell : ℝ) * N / A + (ell : ℝ) * N / B) +
          (K₁ + K₂ + 1) * ((ell : ℝ) ^ 2 * (N : ℝ) ^ 2 / (A * B))) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

#print axioms covarianceHeadPeriod_le_radical
#print axioms covarianceIndexCompletionError
#print axioms covarianceComplexPairWeight_norm_le_sqrt
#print axioms covariance_weighted_head_error_le_mass
#print axioms covariance_powerful_completion_error

end EllipticFirstMoment
