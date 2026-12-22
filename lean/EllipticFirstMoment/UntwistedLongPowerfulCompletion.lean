import EllipticFirstMoment.LongPowerfulCompletion
import EllipticFirstMoment.UntwistedHeadAverage
import EllipticFirstMoment.FirstMeanCompleteAverage

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-! Complete the actual untwisted small powerful heads. There is no
artificial twisting prime or good reduction indicator. Source awaiting
fresh compilation; no mathematical estimate is assumed. -/

namespace EllipticFirstMoment
open scoped BigOperators Classical SchwartzMap

theorem firstMeanActualAverage_eq_index {h : ℕ} (hh : h ≠ 0) :
    firstMeanActualAverage h = covarianceIndexCompleteAverage h 1 1 1 := by
  rw [firstMeanActualAverage, if_neg hh, ← covariance_first_index_eq_complete]
  apply covariance_actual_complete_average_eq_index_average hh (by decide)
    (by simp) (by simp) (firstMeanPrimeSupport h)
    (firstMeanPrimeSupport_prime h) (firstMeanPrimeSupport_gt_three h)
  · intro p hp hp3
    exact Finset.mem_filter.mpr ⟨hp, hp3⟩
  · simp
  · simp
  · simp

theorem untwistedHeadAverage_eq_sum (hH : PrimeCubicHasseInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (β : ℕ → ℂ) (H : Finset ℕ) :
    untwistedHeadAverage w A B β H =
      ∑ h ∈ H, (β h / (Real.sqrt h : ℂ)) *
        ((∑' z : ℤ × ℤ, (covarianceModelPairFactor z.1 z.2 h 1 1 1 : ℂ) *
          w ((z.1 : ℝ) / A, (z.2 : ℝ) / B)) / ((A * B : ℝ) : ℂ)) := by
  let F : ℕ → ℤ × ℤ → ℂ := fun h z =>
    (covarianceModelPairFactor z.1 z.2 h 1 1 1 : ℂ) *
      w ((z.1 : ℝ) / A, (z.2 : ℝ) / B)
  have hs (h : ℕ) : Summable (F h) := by
    have hp (z : ℤ × ℤ) : ‖(covarianceModelPairFactor z.1 z.2 h 1 1 1 : ℂ)‖ ≤
        (h.divisors.card : ℝ) := by
      simpa only [Complex.norm_real, Real.norm_eq_abs, Nat.divisors_one,
        Finset.card_singleton, Nat.cast_one, mul_one] using
        covarianceModelPairFactor_abs_le hH z.1 z.2 h 1 1 1
    simpa only [F, mul_comm] using
      (schwartz_model_product_norm_summable w A B hA hB _ hp).of_norm
  have he (z : ℤ × ℤ) :
      w ((z.1 : ℝ) / A, (z.2 : ℝ) / B) *
        (∑ h ∈ H, β h *
          (formalCoefficient0 z.1 z.2 h : ℂ) / (Real.sqrt h : ℂ)) =
      ∑ h ∈ H, (β h / (Real.sqrt h : ℂ)) * F h z := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h hh
    dsimp only [F]
    rw [covarianceModelPairFactor_untwisted]
    ring
  unfold untwistedHeadAverage
  simp_rw [he]
  rw [Summable.tsum_finsetSum (fun h _ => (hs h).mul_left _), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro h hh
  rw [tsum_mul_left]
  dsimp only [F]
  ring

/-- The exact error subtracts the actual CRT means of the same heads. -/
theorem untwistedHeadAverage_sub_mean (hH : PrimeCubicHasseInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (β : ℕ → ℂ) (H : Finset ℕ)
    (hheads : ∀ h ∈ H, h ≠ 0) :
    untwistedHeadAverage w A B β H -
      fourierTwo w 0 0 * (∑ h ∈ H,
        β h * (firstMeanActualAverage h : ℂ) / (Real.sqrt h : ℂ)) =
      ∑ h ∈ H, (β h / (Real.sqrt h : ℂ)) *
        covarianceIndexCompletionError w A B h 1 1 1 := by
  rw [untwistedHeadAverage_eq_sum hH w hA hB β H, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro h hh
  rw [firstMeanActualAverage_eq_index (hheads h hh)]
  simp only [Complex.ofReal_mul, Complex.ofReal_intCast, covarianceIndexCompletionError]
  ring

/-- A single actual untwisted head keeps the exact completion period. -/
theorem untwistedHeadCompletionError_le_mass
    (poisson : StandardPoissonTwo) (hH : PrimeCubicHasseInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {h : ℕ} (hh : 0 < h) (hhead : squarefreePart h = 1)
    {b : ℂ} (hb : ‖b‖ ≤ 1) :
    ‖(b / (Real.sqrt h : ℂ)) * covarianceIndexCompletionError w A B h 1 1 1‖ ≤
      (16 * ((Finset.Iic (4, 0)).sup
        (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) (fourierTwoSchwartzCLM w)) *
        ((2 * covarianceSmallModulus / A + 2 * covarianceSmallModulus / B) *
            ((h.divisors.card : ℝ) * covariancePowerfulIndexWeight 1 h) +
          (4 * (covarianceSmallModulus : ℝ) ^ 2 / (A * B)) *
            ((h.divisors.card : ℝ) * covariancePowerfulIndexWeight 2 h)) := by
  have hbound := covariance_weighted_head_error_le_mass poisson hH w
    (β := fun _ => 1) (b := fun _ => 1) (d₁ := 1) (d₂ := 1)
    (m := h) (n := 1) (q := 1) (g := 1) (ell := 1)
    (by simp) (by simp) (by simp) (by simp) hA hB (by decide) hh.ne' (by decide)
    (by simp) (by simp) (by simp) (by simp) (dvd_refl 1) (dvd_refl 1)
    (by simp [hhead])
  simp only [covarianceComplexPairWeight, map_one, one_mul, mul_one,
    jacobiSym.one_right, Int.cast_one, Complex.ofReal_one,
    Complex.ofReal_intCast, Nat.divisors_one, Finset.card_singleton, Nat.cast_one,
    one_pow] at hbound
  calc
    _ = ‖b‖ * ‖(1 / (Real.sqrt h : ℂ)) *
        covarianceIndexCompletionError w A B h 1 1 1‖ := by
      rw [← norm_mul]
      congr 1
      ring
    _ ≤ 1 * _ := mul_le_mul hb hbound (norm_nonneg _) (by positivity)
    _ = _ := one_mul _

theorem untwistedSmallHead_completion_bound
    (poisson : StandardPoissonTwo) (hH : PrimeCubicHasseInput) {η : ℝ} (hη : 0 < η) :
    ∃ U : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ),
      ∀ A B S : ℝ, 0 < A → 0 < B → 0 < S →
      ∀ β : ℕ → ℂ, ∀ H : Finset ℕ,
      (∀ h ∈ H, ‖β h‖ ≤ 1) →
      (∀ h ∈ H, 0 < h ∧ squarefreePart h = 1 ∧ (h : ℝ) ≤ S) →
      ‖untwistedHeadAverage w A B β H -
        fourierTwo w 0 0 * (∑ h ∈ H,
          β h * (firstMeanActualAverage h : ℂ) / (Real.sqrt h : ℂ))‖ ≤
        C * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          (S ^ (1 / 2 + η) / A + S ^ (1 / 2 + η) / B +
            S ^ (1 + η) / (A * B)) := by
  obtain ⟨U, C₀, hC₀, hfourier⟩ := fourierTwo_input_seminorm_bound 4 0
  obtain ⟨C₁, hC₁, hmass₁⟩ := first_head_completion_mass (u := 1) (by norm_num) hη
  obtain ⟨C₂, hC₂, hmass₂⟩ := first_head_completion_mass (u := 2) (by norm_num) hη
  let K₁ : ℝ := 32 * C₀ * covarianceSmallModulus * C₁
  let K₂ : ℝ := 64 * C₀ * (covarianceSmallModulus : ℝ) ^ 2 * C₂
  have hK₁ : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp only [K₂]; positivity
  refine ⟨U, K₁ + K₂ + 1, by positivity, ?_⟩
  intro w A B S hA hB hS β H hβ hheads
  let W : ℝ := (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  let M : ℝ := 16 * ((Finset.Iic (4, 0)).sup
    (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) (fourierTwoSchwartzCLM w)
  let a : ℝ := 2 * covarianceSmallModulus / A + 2 * covarianceSmallModulus / B
  let c : ℝ := 4 * (covarianceSmallModulus : ℝ) ^ 2 / (A * B)
  have hW : 0 ≤ W := apply_nonneg _ _
  have hM : 0 ≤ M := mul_nonneg (by norm_num) (apply_nonneg _ _)
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hMle : M ≤ 16 * C₀ * W := by
    simpa only [M, W, mul_assoc] using
      mul_le_mul_of_nonneg_left (hfourier w) (by norm_num : (0 : ℝ) ≤ 16)
  have hmass₁' : (∑ h ∈ H, (h.divisors.card : ℝ) * covariancePowerfulIndexWeight 1 h) ≤
      C₁ * S ^ (1 / 2 + η) := hmass₁ S hS H hheads
  have hmass₂' : (∑ h ∈ H, (h.divisors.card : ℝ) * covariancePowerfulIndexWeight 2 h) ≤
      C₂ * S ^ (1 + η) := by
    simpa only [show (2 : ℝ) / 2 = 1 by norm_num] using hmass₂ S hS H hheads
  rw [untwistedHeadAverage_sub_mean hH w hA hB β H
    (fun h hh => (hheads h hh).1.ne')]
  calc
    _ ≤ ∑ h ∈ H, ‖(β h / (Real.sqrt h : ℂ)) *
        covarianceIndexCompletionError w A B h 1 1 1‖ := norm_sum_le _ _
    _ ≤ ∑ h ∈ H, M * (a * ((h.divisors.card : ℝ) * covariancePowerfulIndexWeight 1 h) +
        c * ((h.divisors.card : ℝ) * covariancePowerfulIndexWeight 2 h)) :=
      Finset.sum_le_sum (fun h hh => untwistedHeadCompletionError_le_mass
        poisson hH w hA hB (hheads h hh).1 (hheads h hh).2.1 (hβ h hh))
    _ = M * (a * (∑ h ∈ H, (h.divisors.card : ℝ) * covariancePowerfulIndexWeight 1 h) +
        c * (∑ h ∈ H, (h.divisors.card : ℝ) * covariancePowerfulIndexWeight 2 h)) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ M * (a * (C₁ * S ^ (1 / 2 + η)) + c * (C₂ * S ^ (1 + η))) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hmass₁' ha) (mul_le_mul_of_nonneg_left hmass₂' hc)) hM
    _ ≤ (16 * C₀ * W) * (a * (C₁ * S ^ (1 / 2 + η)) + c * (C₂ * S ^ (1 + η))) :=
      mul_le_mul_of_nonneg_right hMle (by positivity)
    _ = W * (K₁ * (S ^ (1 / 2 + η) / A + S ^ (1 / 2 + η) / B) +
        K₂ * (S ^ (1 + η) / (A * B))) := by
      dsimp only [a, c, K₁, K₂]
      ring
    _ ≤ W * ((K₁ + K₂ + 1) *
        (S ^ (1 / 2 + η) / A + S ^ (1 / 2 + η) / B) +
        (K₁ + K₂ + 1) * (S ^ (1 + η) / (A * B))) := by
      apply mul_le_mul_of_nonneg_left _ hW
      exact add_le_add
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    _ = _ := by dsimp only [W]; ring

#print axioms firstMeanActualAverage_eq_index
#print axioms untwistedHeadAverage_eq_sum
#print axioms untwistedHeadAverage_sub_mean
#print axioms untwistedHeadCompletionError_le_mass
#print axioms untwistedSmallHead_completion_bound

end EllipticFirstMoment
