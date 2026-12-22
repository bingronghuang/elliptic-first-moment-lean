import EllipticFirstMoment.CovarianceTailDecomposition

set_option autoImplicit false

/-!
# Actual covariance coefficients after head and squarefree allocation

The original two coefficient sequences, their conjugates, the two Jacobi
symbols and both individual cutoffs are retained. Only the model factors
are combined along a coprime squarefree tail. The resulting squarefree
sequence is independent of the integer model and has its proved divisor
bound. Source awaiting root-controlled compilation and printed-axiom review.
-/

namespace EllipticFirstMoment

open Complex
open scoped BigOperators Classical ComplexConjugate

theorem formalPairHeadCoefficient_eq_pair (a b : ℤ) (m n : ℕ) :
    formalPairHeadCoefficient a b m n = formalCoefficient0 a b m * formalCoefficient0 a b n := by
  unfold formalPairHeadCoefficient formalCoefficient0
  calc
    _ = (SmallPrime.smallKappa a b : ℝ) ^ 2 *
        (formalCoefficientModel a b m * formalCoefficientModel a b n) := by
      rw [smallKappa_sq]
      ring
    _ = _ := by ring

/-- The discriminant character and the common-prime indicator stay in
the periodic head; only the actual squarefree coefficient is factored out. -/
theorem covarianceModelPairFactor_allocation (a b : ℤ) (q g : ℕ)
    {h r : ℕ} (hc : h.Coprime r) (hr : Squarefree r)
    {z t : ℕ × ℕ} (hz : z ∈ h.divisorsAntidiagonal) (ht : t ∈ r.divisorsAntidiagonal) :
    covarianceModelPairFactor a b (z.1 * t.1) (z.2 * t.2) q g =
      covarianceModelPairFactor a b z.1 z.2 q g * formalCoefficientModel a b r := by
  simp only [covarianceModelPairFactor, formalCoefficient0_pair_allocation a b hc hr hz ht,
    formalPairHeadCoefficient_eq_pair]
  ring

/-- The numerator of the original complex pair weight, without its
central square-root denominator. -/
noncomputable def covariancePairNumerator (β b : ℕ → ℂ) (d₁ d₂ m n : ℕ) : ℂ :=
  (b d₁ * conj (b d₂)) * (β m * conj (β n)) *
    (((jacobiSym (m : ℤ) d₁ : ℝ) * (jacobiSym (n : ℤ) d₂ : ℝ) : ℝ) : ℂ)

theorem covarianceComplexPairWeight_eq_numerator (β b : ℕ → ℂ) (d₁ d₂ m n : ℕ) :
    covarianceComplexPairWeight β b d₁ d₂ m n =
      covariancePairNumerator β b d₁ d₂ m n / (Real.sqrt (m * n : ℕ) : ℂ) := rfl

theorem covariancePairNumerator_norm_le {β b : ℕ → ℂ} {d₁ d₂ m n : ℕ}
    (hb₁ : ‖b d₁‖ ≤ 1) (hb₂ : ‖b d₂‖ ≤ 1)
    (hβm : ‖β m‖ ≤ 1) (hβn : ‖β n‖ ≤ 1) :
    ‖covariancePairNumerator β b d₁ d₂ m n‖ ≤ 1 := by
  have hb : ‖b d₁‖ * ‖b d₂‖ ≤ 1 :=
    (mul_le_mul hb₁ hb₂ (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hβ : ‖β m‖ * ‖β n‖ ≤ 1 :=
    (mul_le_mul hβm hβn (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hj : |(jacobiSym (m : ℤ) d₁ : ℝ) * (jacobiSym (n : ℤ) d₂ : ℝ)| ≤ 1 := by
    simpa only [abs_mul, one_mul] using mul_le_mul
      (jacobiSym_real_abs_le_one (m : ℤ) d₁) (jacobiSym_real_abs_le_one (n : ℤ) d₂)
      (abs_nonneg _) zero_le_one
  have hbb := (mul_le_mul hb hβ (by positivity) zero_le_one).trans_eq (one_mul 1)
  simpa only [covariancePairNumerator, norm_mul, Complex.norm_conj,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, one_mul] using
    mul_le_mul hbb hj (abs_nonneg _) zero_le_one

noncomputable def covarianceAllocatedTailCoefficient (N d₁ d₂ : ℕ) (β b : ℕ → ℂ)
    (z : ℕ × ℕ) (r : ℕ) : ℂ :=
  ∑ t ∈ r.divisorsAntidiagonal,
    if z.1 * t.1 ≤ N ∧ z.2 * t.2 ≤ N then
      covariancePairNumerator β b d₁ d₂ (z.1 * t.1) (z.2 * t.2) else 0

theorem covarianceAllocatedTailCoefficient_norm_le (N d₁ d₂ : ℕ) (β b : ℕ → ℂ)
    (hb₁ : ‖b d₁‖ ≤ 1) (hb₂ : ‖b d₂‖ ≤ 1) (hβ : ∀ n, ‖β n‖ ≤ 1)
    (z : ℕ × ℕ) (r : ℕ) :
    ‖covarianceAllocatedTailCoefficient N d₁ d₂ β b z r‖ ≤ (r.divisors.card : ℝ) := by
  unfold covarianceAllocatedTailCoefficient
  calc
    _ ≤ ∑ t ∈ r.divisorsAntidiagonal,
        ‖if z.1 * t.1 ≤ N ∧ z.2 * t.2 ≤ N then
          covariancePairNumerator β b d₁ d₂ (z.1 * t.1) (z.2 * t.2) else 0‖ := norm_sum_le _ _
    _ ≤ ∑ _t ∈ r.divisorsAntidiagonal, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro t _
      split_ifs
      · exact covariancePairNumerator_norm_le hb₁ hb₂ (hβ _) (hβ _)
      · simp only [norm_zero, zero_le_one]
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one, divisor_pair_allocation_card]

theorem covarianceAllocatedTailCoefficient_zero_of_cutoff (N d₁ d₂ : ℕ) (β b : ℕ → ℂ)
    {h r : ℕ} {z : ℕ × ℕ} (hz : z ∈ h.divisorsAntidiagonal)
    (hcut : N ^ 2 < h * r) : covarianceAllocatedTailCoefficient N d₁ d₂ β b z r = 0 := by
  unfold covarianceAllocatedTailCoefficient
  apply Finset.sum_eq_zero
  intro t ht
  apply if_neg
  rintro ⟨hm, hn⟩
  have hbound : (z.1 * t.1) * (z.2 * t.2) ≤ N ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul hm hn
  have he : (z.1 * t.1) * (z.2 * t.2) = h * r := by
    rw [← (Nat.mem_divisorsAntidiagonal.mp hz).1, ← (Nat.mem_divisorsAntidiagonal.mp ht).1]
    ring
  omega

/-- The unaltered model sum for a fixed head allocation and actual finite tail support. -/
noncomputable def covarianceAllocatedTailBlock (a b : ℤ) (N d₁ d₂ q g : ℕ)
    (β bcoef : ℕ → ℂ) (z : ℕ × ℕ) (R : Finset ℕ) : ℂ :=
  ∑ r ∈ R, ∑ t ∈ r.divisorsAntidiagonal,
    if z.1 * t.1 ≤ N ∧ z.2 * t.2 ≤ N then
      covarianceComplexPairWeight β bcoef d₁ d₂ (z.1 * t.1) (z.2 * t.2) *
        (covarianceModelPairFactor a b (z.1 * t.1) (z.2 * t.2) q g : ℂ) else 0

/-- Exact model separation, including the original two square-root factors. -/
theorem covarianceAllocatedTailBlock_eq (a b : ℤ) (N d₁ d₂ q g : ℕ)
    (β bcoef : ℕ → ℂ) {h : ℕ} {z : ℕ × ℕ} (hz : z ∈ h.divisorsAntidiagonal)
    (R : Finset ℕ) (hR : ∀ r ∈ R, Squarefree r ∧ h.Coprime r) :
    covarianceAllocatedTailBlock a b N d₁ d₂ q g β bcoef z R =
      ((covarianceModelPairFactor a b z.1 z.2 q g : ℂ) / (Real.sqrt h : ℂ)) *
        ∑ r ∈ R, covarianceAllocatedTailCoefficient N d₁ d₂ β bcoef z r *
          (formalCoefficientModel a b r : ℂ) / (Real.sqrt r : ℂ) := by
  unfold covarianceAllocatedTailBlock
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  unfold covarianceAllocatedTailCoefficient
  rw [Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have hprod : (z.1 * t.1) * (z.2 * t.2) = h * r := by
    rw [← (Nat.mem_divisorsAntidiagonal.mp hz).1, ← (Nat.mem_divisorsAntidiagonal.mp ht).1]
    ring
  by_cases hcut : z.1 * t.1 ≤ N ∧ z.2 * t.2 ≤ N
  · rw [if_pos hcut, if_pos hcut, covarianceComplexPairWeight_eq_numerator,
      covarianceModelPairFactor_allocation a b q g (hR r hr).2 (hR r hr).1 hz ht,
      hprod, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg h), Complex.ofReal_mul,
      Complex.ofReal_mul]
    ring
  · simp only [if_neg hcut, zero_mul, zero_div, mul_zero]

theorem covariance_product_pair_sum_eq_allocated (a b : ℤ) (N d₁ d₂ q g : ℕ)
    (β bcoef : ℕ → ℂ) {h r : ℕ} (hc : h.Coprime r) :
    (∑ v ∈ (h * r).divisorsAntidiagonal,
      if v.1 ≤ N ∧ v.2 ≤ N then
        covarianceComplexPairWeight β bcoef d₁ d₂ v.1 v.2 *
          (covarianceModelPairFactor a b v.1 v.2 q g : ℂ) else 0) =
      ∑ z ∈ h.divisorsAntidiagonal,
        covarianceAllocatedTailBlock a b N d₁ d₂ q g β bcoef z {r} := by
  rw [sum_divisor_pair_allocation hc]
  simp only [covarianceAllocatedTailBlock, Finset.sum_singleton]

#print axioms formalPairHeadCoefficient_eq_pair
#print axioms covarianceModelPairFactor_allocation
#print axioms covariancePairNumerator
#print axioms covarianceComplexPairWeight_eq_numerator
#print axioms covariancePairNumerator_norm_le
#print axioms covarianceAllocatedTailCoefficient
#print axioms covarianceAllocatedTailCoefficient_norm_le
#print axioms covarianceAllocatedTailCoefficient_zero_of_cutoff
#print axioms covarianceAllocatedTailBlock
#print axioms covarianceAllocatedTailBlock_eq
#print axioms covariance_product_pair_sum_eq_allocated

end EllipticFirstMoment
