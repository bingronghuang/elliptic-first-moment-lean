import EllipticFirstMoment.CovariancePowerfulError
import EllipticFirstMoment.TwistedFirstMeanCompleteAverage

set_option autoImplicit false

/-!
# Completing the actual small powerful heads in the long mean

The r=1 branch retains the original coefficient, its small-prime mask,
the Jacobi twist and the condition of good reduction at d. The existing
covariance completion at indices (h,1,1,d) is exactly its completion:
the coefficient at index one introduces no second mask. The actual
complete mean is identified before bounding the finite head sum.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

/-- A finite collection of the actual r=1 terms, normalized by AB. -/
noncomputable def primeTwistedHeadAverage (w : 𝓢(ℝ × ℝ, ℂ))
    (A B : ℝ) (d : ℕ) (β : ℕ → ℂ) (H : Finset ℕ) : ℂ :=
  (∑' z : ℤ × ℤ, w ((z.1 : ℝ) / A, (z.2 : ℝ) / B) *
    ∑ h ∈ H, β h * (jacobiSym (h : ℤ) d : ℂ) *
      (if ¬ (d : ℤ) ∣ -16 * (4 * z.1 ^ 3 + 27 * z.2 ^ 2)
        then (formalCoefficient0 z.1 z.2 h : ℂ) else 0) /
          (Real.sqrt h : ℂ)) / ((A * B : ℝ) : ℂ)

theorem covarianceModelPairFactor_first_good {d : ℕ} (hd : d.Prime)
    (a b : ℤ) (h : ℕ) :
    covarianceModelPairFactor a b h 1 1 d =
      if ¬ (d : ℤ) ∣ -16 * (4 * a ^ 3 + 27 * b ^ 2)
        then formalCoefficient0 a b h else 0 := by
  simp only [covarianceModelPairFactor, formalCoefficient0_mul_index_one,
    jacobiSym.one_right, Int.cast_one, one_mul, int_gcd_prime_eq_one_iff_not_dvd hd]
  split_ifs <;> simp

theorem primeTwistedFirstMeanActualAverage_eq_index {d h : ℕ}
    (hd : d.Prime) (hd3 : 3 < d) (hh : h ≠ 0) :
    primeTwistedFirstMeanActualAverage d hd h =
      (jacobiSym (h : ℤ) d : ℝ) * covarianceIndexCompleteAverage h 1 1 d := by
  unfold primeTwistedFirstMeanActualAverage
  congr 1
  apply covariance_actual_complete_average_eq_index_average hh (by decide)
    (by simp) hd.squarefree
    (primeTwistedFirstMeanPrimeSupport d h)
    (primeTwistedFirstMeanPrimeSupport_prime hd h)
    (primeTwistedFirstMeanPrimeSupport_gt_three hd3 h)
  · intro p hp hp3
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hp, hp3⟩)
  · simp
  · simp
  · intro p hp
    have hpd : p = d := (Nat.prime_dvd_prime_iff_eq
      (Nat.prime_of_mem_primeFactors hp) hd).mp (Nat.dvd_of_mem_primeFactors hp)
    subst p
    exact Finset.mem_insert_self _ _

/-- Exact interchange with the finite head sum. Hasse is used only to
prove absolute lattice summability of the original coefficients. -/
theorem primeTwistedHeadAverage_eq_sum (hH : PrimeCubicHasseInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {d : ℕ} (hd : d.Prime) (β : ℕ → ℂ) (H : Finset ℕ) :
    primeTwistedHeadAverage w A B d β H =
      ∑ h ∈ H, (β h * (jacobiSym (h : ℤ) d : ℂ) / (Real.sqrt h : ℂ)) *
        ((∑' z : ℤ × ℤ, (covarianceModelPairFactor z.1 z.2 h 1 1 d : ℂ) *
          w ((z.1 : ℝ) / A, (z.2 : ℝ) / B)) / ((A * B : ℝ) : ℂ)) := by
  let F : ℕ → ℤ × ℤ → ℂ := fun h z =>
    (covarianceModelPairFactor z.1 z.2 h 1 1 d : ℂ) *
      w ((z.1 : ℝ) / A, (z.2 : ℝ) / B)
  have hs (h : ℕ) : Summable (F h) := by
    have hp (z : ℤ × ℤ) : ‖(covarianceModelPairFactor z.1 z.2 h 1 1 d : ℂ)‖ ≤
        (h.divisors.card : ℝ) := by
      simpa only [Complex.norm_real, Real.norm_eq_abs, Nat.divisors_one,
        Finset.card_singleton, Nat.cast_one, mul_one] using
        covarianceModelPairFactor_abs_le hH z.1 z.2 h 1 1 d
    simpa only [F, mul_comm] using
      (schwartz_model_product_norm_summable w A B hA hB _ hp).of_norm
  have he (z : ℤ × ℤ) :
      w ((z.1 : ℝ) / A, (z.2 : ℝ) / B) *
        (∑ h ∈ H, β h * (jacobiSym (h : ℤ) d : ℂ) *
          (if ¬ (d : ℤ) ∣ -16 * (4 * z.1 ^ 3 + 27 * z.2 ^ 2)
            then (formalCoefficient0 z.1 z.2 h : ℂ) else 0) / (Real.sqrt h : ℂ)) =
      ∑ h ∈ H, (β h * (jacobiSym (h : ℤ) d : ℂ) / (Real.sqrt h : ℂ)) * F h z := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h hh
    dsimp only [F]
    rw [covarianceModelPairFactor_first_good hd]
    split_ifs <;> (try rw [Complex.ofReal_zero]) <;> ring
  unfold primeTwistedHeadAverage
  simp_rw [he]
  rw [Summable.tsum_finsetSum (fun h _ => (hs h).mul_left _), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro h hh
  rw [tsum_mul_left]
  dsimp only [F]
  ring

/-- The exact error subtracts the actual CRT means of the same heads. -/
theorem primeTwistedHeadAverage_sub_mean (hH : PrimeCubicHasseInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {d : ℕ} (hd : d.Prime) (hd3 : 3 < d) (β : ℕ → ℂ) (H : Finset ℕ)
    (hheads : ∀ h ∈ H, h ≠ 0) :
    primeTwistedHeadAverage w A B d β H -
      fourierTwo w 0 0 * (∑ h ∈ H,
        β h * (primeTwistedFirstMeanActualAverage d hd h : ℂ) / (Real.sqrt h : ℂ)) =
      ∑ h ∈ H, (β h * (jacobiSym (h : ℤ) d : ℂ) / (Real.sqrt h : ℂ)) *
        covarianceIndexCompletionError w A B h 1 1 d := by
  rw [primeTwistedHeadAverage_eq_sum hH w hA hB hd β H, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro h hh
  rw [primeTwistedFirstMeanActualAverage_eq_index hd hd3 (hheads h hh)]
  simp only [Complex.ofReal_mul, Complex.ofReal_intCast, covarianceIndexCompletionError]
  ring

/-- The mass of the actual completion period over complete heads. -/
theorem first_head_completion_mass {u η : ℝ} (hu : 0 ≤ u) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, 0 < S → ∀ H : Finset ℕ,
      (∀ h ∈ H, 0 < h ∧ squarefreePart h = 1 ∧ (h : ℝ) ≤ S) →
      (∑ h ∈ H, (h.divisors.card : ℝ) * covariancePowerfulIndexWeight u h) ≤
        C * S ^ (u / 2 + η) := by
  obtain ⟨C, hC, hbound⟩ := headWeight_divisor_head_bound 1
    (u := u) (v := 1 / 2) (δ := u / 2 + η) hu (by linarith) (by linarith)
  refine ⟨C, hC, ?_⟩
  intro S hS H hheads
  calc
    _ ≤ ∑ h ∈ H, (h.divisors.card : ℝ) ^ 1 * powerfulWeight u (1 / 2) h := by
      apply Finset.sum_le_sum
      intro h hh
      have heq : smallPrimePart h * powerfulPart h = h := by
        simpa only [(hheads h hh).2.1, mul_one] using
          powerful_index_decomposition (hheads h hh).1
      simpa only [pow_one, heq] using mul_le_mul_of_nonneg_left
        (covariancePowerfulIndexWeight_le_head hu (hheads h hh).1)
        (Nat.cast_nonneg h.divisors.card)
    _ ≤ _ := hbound S hS H hheads

/-- The one-head estimate has the exact character and bounded weight. -/
theorem primeTwistedHeadCompletionError_le_mass
    (poisson : StandardPoissonTwo) (hH : PrimeCubicHasseInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {d h : ℕ} (hd : d.Prime) (hd3 : 3 < d) (hh : 0 < h)
    (hhead : squarefreePart h = 1) {b : ℂ} (hb : ‖b‖ ≤ 1) :
    ‖(b * (jacobiSym (h : ℤ) d : ℂ) / (Real.sqrt h : ℂ)) *
      covarianceIndexCompletionError w A B h 1 1 d‖ ≤
      (16 * ((Finset.Iic (4, 0)).sup
        (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) (fourierTwoSchwartzCLM w)) *
        ((2 * covarianceSmallModulus * d / A + 2 * covarianceSmallModulus * d / B) *
            ((h.divisors.card : ℝ) * covariancePowerfulIndexWeight 1 h) +
          (4 * (covarianceSmallModulus : ℝ) ^ 2 * (d : ℝ) ^ 2 / (A * B)) *
            ((h.divisors.card : ℝ) * covariancePowerfulIndexWeight 2 h)) := by
  have hdprimes : ∀ p ∈ d.primeFactors, 3 < p := by
    intro p hp
    have hpd : p = d := (Nat.prime_dvd_prime_iff_eq
      (Nat.prime_of_mem_primeFactors hp) hd).mp (Nat.dvd_of_mem_primeFactors hp)
    simpa only [hpd] using hd3
  have hbound := covariance_weighted_head_error_le_mass poisson hH w
    (β := fun _ => 1) (b := fun _ => 1) (d₁ := d) (d₂ := 1)
    (m := h) (n := 1) (q := 1) (g := d) (ell := d)
    (by simp) (by simp) (by simp) (by simp) hA hB hd.pos hh.ne' (by decide)
    (by simp) hd.squarefree (by simp) hdprimes (one_dvd d) (dvd_refl d)
    (by simpa only [mul_one, hhead] using one_dvd d)
  simp only [covarianceComplexPairWeight, map_one, one_mul, mul_one,
    jacobiSym.one_right, Int.cast_one, Complex.ofReal_one,
    Complex.ofReal_intCast, Nat.divisors_one, Finset.card_singleton, Nat.cast_one] at hbound
  calc
    _ = ‖b‖ * ‖((jacobiSym (h : ℤ) d : ℂ) / (Real.sqrt h : ℂ)) *
        covarianceIndexCompletionError w A B h 1 1 d‖ := by
      rw [← norm_mul]
      congr 1
      ring
    _ ≤ 1 * _ := mul_le_mul hb hbound (norm_nonneg _) (by positivity)
    _ = _ := one_mul _

/-- Full two-coordinate completion of a finite small-head collection.
The constant and the finite input seminorm family precede the weight,
twisting prime, both scales, the cutoff and all bounded coefficients. -/
theorem primeTwistedSmallHead_completion_bound
    (poisson : StandardPoissonTwo) (hH : PrimeCubicHasseInput) {η : ℝ} (hη : 0 < η) :
    ∃ U : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ d : ℕ, ∀ hd : d.Prime, 3 < d →
      ∀ A B S : ℝ, 0 < A → 0 < B → 0 < S →
      ∀ β : ℕ → ℂ, ∀ H : Finset ℕ,
      (∀ h ∈ H, ‖β h‖ ≤ 1) →
      (∀ h ∈ H, 0 < h ∧ squarefreePart h = 1 ∧ (h : ℝ) ≤ S) →
      ‖primeTwistedHeadAverage w A B d β H -
        fourierTwo w 0 0 * (∑ h ∈ H,
          β h * (primeTwistedFirstMeanActualAverage d hd h : ℂ) / (Real.sqrt h : ℂ))‖ ≤
        C * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          ((d : ℝ) * S ^ (1 / 2 + η) / A + (d : ℝ) * S ^ (1 / 2 + η) / B +
            (d : ℝ) ^ 2 * S ^ (1 + η) / (A * B)) := by
  obtain ⟨U, C₀, hC₀, hfourier⟩ := fourierTwo_input_seminorm_bound 4 0
  obtain ⟨C₁, hC₁, hmass₁⟩ := first_head_completion_mass (u := 1) (by norm_num) hη
  obtain ⟨C₂, hC₂, hmass₂⟩ := first_head_completion_mass (u := 2) (by norm_num) hη
  let K₁ : ℝ := 32 * C₀ * covarianceSmallModulus * C₁
  let K₂ : ℝ := 64 * C₀ * (covarianceSmallModulus : ℝ) ^ 2 * C₂
  have hK₁ : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp only [K₂]; positivity
  refine ⟨U, K₁ + K₂ + 1, by positivity, ?_⟩
  intro w d hd hd3 A B S hA hB hS β H hβ hheads
  let W : ℝ := (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  let M : ℝ := 16 * ((Finset.Iic (4, 0)).sup
    (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) (fourierTwoSchwartzCLM w)
  let a : ℝ := 2 * covarianceSmallModulus * d / A + 2 * covarianceSmallModulus * d / B
  let c : ℝ := 4 * (covarianceSmallModulus : ℝ) ^ 2 * (d : ℝ) ^ 2 / (A * B)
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
  rw [primeTwistedHeadAverage_sub_mean hH w hA hB hd hd3 β H
    (fun h hh => (hheads h hh).1.ne')]
  calc
    _ ≤ ∑ h ∈ H, ‖(β h * (jacobiSym (h : ℤ) d : ℂ) / (Real.sqrt h : ℂ)) *
        covarianceIndexCompletionError w A B h 1 1 d‖ := norm_sum_le _ _
    _ ≤ ∑ h ∈ H, M * (a * ((h.divisors.card : ℝ) * covariancePowerfulIndexWeight 1 h) +
        c * ((h.divisors.card : ℝ) * covariancePowerfulIndexWeight 2 h)) :=
      Finset.sum_le_sum (fun h hh => primeTwistedHeadCompletionError_le_mass
        poisson hH w hA hB hd hd3 (hheads h hh).1 (hheads h hh).2.1 (hβ h hh))
    _ = M * (a * (∑ h ∈ H, (h.divisors.card : ℝ) * covariancePowerfulIndexWeight 1 h) +
        c * (∑ h ∈ H, (h.divisors.card : ℝ) * covariancePowerfulIndexWeight 2 h)) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ M * (a * (C₁ * S ^ (1 / 2 + η)) + c * (C₂ * S ^ (1 + η))) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hmass₁' ha) (mul_le_mul_of_nonneg_left hmass₂' hc)) hM
    _ ≤ (16 * C₀ * W) * (a * (C₁ * S ^ (1 / 2 + η)) + c * (C₂ * S ^ (1 + η))) :=
      mul_le_mul_of_nonneg_right hMle (by positivity)
    _ = W * (K₁ * ((d : ℝ) * S ^ (1 / 2 + η) / A + (d : ℝ) * S ^ (1 / 2 + η) / B) +
        K₂ * ((d : ℝ) ^ 2 * S ^ (1 + η) / (A * B))) := by
      dsimp only [a, c, K₁, K₂]
      ring
    _ ≤ W * ((K₁ + K₂ + 1) *
        ((d : ℝ) * S ^ (1 / 2 + η) / A + (d : ℝ) * S ^ (1 / 2 + η) / B) +
        (K₁ + K₂ + 1) * ((d : ℝ) ^ 2 * S ^ (1 + η) / (A * B))) := by
      apply mul_le_mul_of_nonneg_left _ hW
      exact add_le_add
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    _ = _ := by dsimp only [W]; ring

#print axioms primeTwistedHeadAverage
#print axioms covarianceModelPairFactor_first_good
#print axioms primeTwistedFirstMeanActualAverage_eq_index
#print axioms primeTwistedHeadAverage_eq_sum
#print axioms primeTwistedHeadAverage_sub_mean
#print axioms first_head_completion_mass
#print axioms primeTwistedHeadCompletionError_le_mass
#print axioms primeTwistedSmallHead_completion_bound

end EllipticFirstMoment
