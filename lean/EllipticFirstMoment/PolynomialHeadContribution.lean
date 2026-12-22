import EllipticFirstMoment.HeadPowerfulSeries
import EllipticFirstMoment.PolynomialSquareReindex

set_option autoImplicit false

/-! The actual r = 1 terms in the first polynomial and its complex square.
The constants are uniform in the integer model, coefficient phases and
cutoff. Hasse is the already identified coefficient input; no moment
estimate is assumed. Development draft awaiting compilation. -/

namespace EllipticFirstMoment

open Complex
open scoped BigOperators ComplexConjugate

noncomputable def formalPolynomialHeadContribution (a b : ℤ) (N : ℕ)
    (α : ℕ → ℂ) : ℂ :=
  ∑ n ∈ (Finset.Icc 1 N).filter (fun n => squarefreePart n = 1),
    α n * (formalCoefficient0 a b n : ℂ) / (Real.sqrt n : ℂ)

noncomputable def formalPolynomialProductBlock (a b : ℤ) (N : ℕ)
    (α : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ z ∈ k.divisorsAntidiagonal,
    if z.1 ≤ N ∧ z.2 ≤ N then
      α z.1 * conj (α z.2) *
        ((formalCoefficient0 a b z.1 * formalCoefficient0 a b z.2 : ℝ) : ℂ) /
          (Real.sqrt k : ℂ) else 0

noncomputable def formalPolynomialSquareHeadContribution (a b : ℤ) (N : ℕ)
    (α : ℕ → ℂ) : ℂ :=
  ∑ k ∈ (Finset.Icc 1 (N ^ 2)).filter (fun k => squarefreePart k = 1),
    formalPolynomialProductBlock a b N α k

theorem formalWeightedPolynomial_eq_head_add_tail (a b : ℤ) (N : ℕ) (α : ℕ → ℂ) :
    formalWeightedPolynomial a b N α = formalPolynomialHeadContribution a b N α +
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => squarefreePart n ≠ 1),
        α n * (formalCoefficient0 a b n : ℂ) / (Real.sqrt n : ℂ) := by
  exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N)
    (fun n => squarefreePart n = 1)
    (fun n => α n * (formalCoefficient0 a b n : ℂ) / (Real.sqrt n : ℂ))).symm

theorem formalWeightedPolynomial_square_eq_head_add_tail (a b : ℤ)
    (N : ℕ) (α : ℕ → ℂ) :
    ((‖formalWeightedPolynomial a b N α‖ ^ 2 : ℝ) : ℂ) =
      formalPolynomialSquareHeadContribution a b N α +
        ∑ k ∈ (Finset.Icc 1 (N ^ 2)).filter (fun k => squarefreePart k ≠ 1),
          formalPolynomialProductBlock a b N α k := by
  rw [formalWeightedPolynomial_norm_sq_eq_product_sum]
  exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (N ^ 2))
    (fun k => squarefreePart k = 1) (formalPolynomialProductBlock a b N α)).symm

theorem formalCoefficient0_pair_eq_head (a b : ℤ) (m n : ℕ) :
    formalCoefficient0 a b m * formalCoefficient0 a b n =
      formalPairHeadCoefficient a b m n := by
  calc
    _ = (SmallPrime.smallKappa a b : ℝ) ^ 2 *
        formalCoefficientModel a b m * formalCoefficientModel a b n := by
      unfold formalCoefficient0
      ring
    _ = _ := by rw [smallKappa_sq]; rfl

theorem formalPolynomialProductBlock_norm_le (hH : PrimeCubicHasseInput)
    (a b : ℤ) (N : ℕ) (α : ℕ → ℂ) (hα : ∀ n, ‖α n‖ ≤ 1) (k : ℕ) :
    ‖formalPolynomialProductBlock a b N α k‖ ≤
      (k.divisors.card : ℝ) ^ 3 / Real.sqrt k := by
  unfold formalPolynomialProductBlock
  calc
    _ ≤ ∑ z ∈ k.divisorsAntidiagonal,
        ‖if z.1 ≤ N ∧ z.2 ≤ N then
          α z.1 * conj (α z.2) *
            ((formalCoefficient0 a b z.1 * formalCoefficient0 a b z.2 : ℝ) : ℂ) /
              (Real.sqrt k : ℂ) else 0‖ := norm_sum_le _ _
    _ ≤ ∑ _z ∈ k.divisorsAntidiagonal,
        (k.divisors.card : ℝ) ^ 2 / Real.sqrt k := by
      apply Finset.sum_le_sum
      intro z hz
      split_ifs
      · simp only [norm_div, norm_mul, Complex.norm_conj, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg k),
          formalCoefficient0_pair_eq_head]
        apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg k)
        have hphase : ‖α z.1‖ * ‖α z.2‖ ≤ 1 := by
          simpa only [one_mul] using mul_le_mul (hα z.1) (hα z.2) (norm_nonneg _) zero_le_one
        exact (mul_le_mul hphase (formalPairHeadCoefficient_abs_le hH a b hz)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      · simp only [norm_zero]
        positivity
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, divisor_pair_allocation_card]
      ring

theorem formalPolynomialHeadContribution_norm_le (hH : PrimeCubicHasseInput)
    (a b : ℤ) (N : ℕ) (α : ℕ → ℂ) (hα : ∀ n, ‖α n‖ ≤ 1) :
    ‖formalPolynomialHeadContribution a b N α‖ ≤
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => squarefreePart n = 1),
        (n.divisors.card : ℝ) / Real.sqrt n := by
  unfold formalPolynomialHeadContribution
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg n)]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg n)
  exact (mul_le_mul (hα n) (formalCoefficient0_abs_le_divisors hH a b n)
    (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem formalPolynomialHeadContribution_small_power (hH : PrimeCubicHasseInput)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ a b : ℤ, ∀ α : ℕ → ℂ,
      (∀ n, ‖α n‖ ≤ 1) →
      ‖formalPolynomialHeadContribution a b N α‖ ≤ C * (N : ℝ) ^ η := by
  obtain ⟨C, hC, hbound⟩ := head_divisor_sqrt_bound 1 hη
  refine ⟨C, hC, ?_⟩
  intro N hN a b α hα
  apply (formalPolynomialHeadContribution_norm_le hH a b N α hα).trans
  have hs : ∀ n ∈ (Finset.Icc 1 N).filter (fun n => squarefreePart n = 1),
      0 < n ∧ squarefreePart n = 1 ∧ (n : ℝ) ≤ N := by
    intro n hn
    obtain ⟨hnI, hnr⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn0, hnN⟩ := Finset.mem_Icc.mp hnI
    exact ⟨by omega, hnr, by exact_mod_cast hnN⟩
  simpa only [pow_one] using hbound N (Nat.cast_pos.mpr hN) _ hs

theorem formalPolynomialSquareHeadContribution_small_power (hH : PrimeCubicHasseInput)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ a b : ℤ, ∀ α : ℕ → ℂ,
      (∀ n, ‖α n‖ ≤ 1) →
      ‖formalPolynomialSquareHeadContribution a b N α‖ ≤ C * (N : ℝ) ^ η := by
  obtain ⟨C, hC, hbound⟩ := head_divisor_sqrt_bound 3 (half_pos hη)
  refine ⟨C, hC, ?_⟩
  intro N hN a b α hα
  have hs : ∀ k ∈ (Finset.Icc 1 (N ^ 2)).filter (fun k => squarefreePart k = 1),
      0 < k ∧ squarefreePart k = 1 ∧ (k : ℝ) ≤ (N ^ 2 : ℕ) := by
    intro k hk
    obtain ⟨hkI, hkr⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk0, hkN⟩ := Finset.mem_Icc.mp hkI
    exact ⟨by omega, hkr, by exact_mod_cast hkN⟩
  have hpow : ((N ^ 2 : ℕ) : ℝ) ^ (η / 2) = (N : ℝ) ^ η := by
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg N)]
    congr 1
    ring
  unfold formalPolynomialSquareHeadContribution
  calc
    _ ≤ ∑ k ∈ (Finset.Icc 1 (N ^ 2)).filter (fun k => squarefreePart k = 1),
        ‖formalPolynomialProductBlock a b N α k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ (Finset.Icc 1 (N ^ 2)).filter (fun k => squarefreePart k = 1),
        (k.divisors.card : ℝ) ^ 3 / Real.sqrt k :=
      Finset.sum_le_sum (fun k hk => formalPolynomialProductBlock_norm_le hH a b N α hα k)
    _ ≤ C * ((N ^ 2 : ℕ) : ℝ) ^ (η / 2) :=
      hbound _ (by positivity) _ hs
    _ = _ := by rw [hpow]

#print axioms formalPolynomialHeadContribution
#print axioms formalPolynomialProductBlock
#print axioms formalPolynomialSquareHeadContribution
#print axioms formalWeightedPolynomial_eq_head_add_tail
#print axioms formalWeightedPolynomial_square_eq_head_add_tail
#print axioms formalCoefficient0_pair_eq_head
#print axioms formalPolynomialProductBlock_norm_le
#print axioms formalPolynomialHeadContribution_norm_le
#print axioms formalPolynomialHeadContribution_small_power
#print axioms formalPolynomialSquareHeadContribution_small_power

end EllipticFirstMoment
