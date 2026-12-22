import EllipticFirstMoment.PolynomialPeriodicBlocks
import EllipticFirstMoment.RawFourierLattice

set_option autoImplicit false

/-!
# Absolute lattice summability and exact polynomial-average reindexing

The all-index divisor bound for formalCoefficient0 gives a finite uniform
majorant for each actual polynomial and each actual head/allocation block.
Multiplication by the scaled Schwartz weight is therefore absolutely
summable on the full integer-model lattice. No Poisson formula, mean-value
estimate or summability hypothesis is used; the classical Hasse input is
retained only in the coefficient bound.

These summability statements justify moving the actual finite head and
allocation sums through the model tsum. Both original cutoffs and the
coefficient/conjugate-coefficient phases remain in the resulting averages.
The coefficient sequence is arbitrary, since it is sampled only finitely
many times. This module stops at exact reindexing of the full averages.

Development source awaiting root-controlled compilation and axiom audit.
-/

namespace EllipticFirstMoment

open Complex
open scoped BigOperators Classical SchwartzMap ComplexConjugate

/-- A proved scaled Schwartz majorant turns a uniform pointwise bound
into absolute summability on the actual integer-model lattice. -/
theorem schwartz_model_product_norm_summable
    (w : 𝓢(ℝ × ℝ, ℂ)) (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (F : ℤ × ℤ → ℂ) {C : ℝ} (hF : ∀ n, ‖F n‖ ≤ C) :
    Summable (fun n : ℤ × ℤ =>
      ‖w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) * F n‖) := by
  have hs : Summable (fun n : ℤ × ℤ =>
      ‖w ((n.1 : ℝ) / A, (n.2 : ℝ) / B)‖) := by
    simpa only [div_eq_inv_mul] using scaled_schwartz_two_lattice_norm_summable
      w A⁻¹ B⁻¹ (inv_pos.mpr hA) (inv_pos.mpr hB)
  apply (hs.mul_right C).of_norm_bounded
  intro n
  simp only [norm_norm, norm_mul]
  exact mul_le_mul_of_nonneg_left (hF n) (norm_nonneg _)

/-- The finite majorant uses the actual coefficient phases; no bound on
the entire infinite coefficient sequence is needed. -/
theorem formalWeightedPolynomial_norm_le_divisor_sum (hH : PrimeCubicHasseInput)
    (a b : ℤ) (N : ℕ) (α : ℕ → ℂ) :
    ‖formalWeightedPolynomial a b N α‖ ≤
      ∑ n ∈ Finset.Icc 1 N,
        ‖α n‖ * (n.divisors.card : ℝ) / Real.sqrt n := by
  unfold formalWeightedPolynomial
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro n hn
  simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg n)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (formalCoefficient0_abs_le_divisors hH a b n)
      (norm_nonneg _)) (Real.sqrt_nonneg n)

theorem formalWeightedPolynomial_square_norm_le_divisor_sum
    (hH : PrimeCubicHasseInput) (a b : ℤ) (N : ℕ) (α : ℕ → ℂ) :
    ‖((‖formalWeightedPolynomial a b N α‖ ^ 2 : ℝ) : ℂ)‖ ≤
      (∑ n ∈ Finset.Icc 1 N,
        ‖α n‖ * (n.divisors.card : ℝ) / Real.sqrt n) ^ 2 := by
  simp only [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg (‖formalWeightedPolynomial a b N α‖ : ℝ))]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (formalWeightedPolynomial_norm_le_divisor_sum hH a b N α) 2

theorem formalHeadPolynomialBlock_norm_le_divisor_sum (hH : PrimeCubicHasseInput)
    (a b : ℤ) (N : ℕ) (α : ℕ → ℂ) (h : ℕ) (R : Finset ℕ) :
    ‖formalHeadPolynomialBlock a b N α h R‖ ≤
      ∑ r ∈ R, ‖α (h * r)‖ * ((h * r).divisors.card : ℝ) /
        Real.sqrt (h * r : ℕ) := by
  unfold formalHeadPolynomialBlock
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro r hr
  split_ifs
  · simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg (h * r : ℕ))]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (formalCoefficient0_abs_le_divisors hH a b (h * r))
        (norm_nonneg _)) (Real.sqrt_nonneg (h * r : ℕ))
  · simp only [norm_zero]
    positivity

theorem formalAllocationPolynomialBlock_norm_le_divisor_sum
    (hH : PrimeCubicHasseInput) (a b : ℤ) (N : ℕ) (α : ℕ → ℂ)
    (h : ℕ) (z : ℕ × ℕ) (R : Finset ℕ) :
    ‖formalAllocationPolynomialBlock a b N α h z R‖ ≤
      ∑ r ∈ R, ∑ t ∈ r.divisorsAntidiagonal,
        (‖α (z.1 * t.1)‖ * ‖α (z.2 * t.2)‖) *
          (((z.1 * t.1).divisors.card : ℝ) * (z.2 * t.2).divisors.card) /
            Real.sqrt (h * r : ℕ) := by
  unfold formalAllocationPolynomialBlock
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro r hr
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro t ht
  split_ifs
  · simp only [norm_div, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg (h * r : ℕ))]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg (h * r : ℕ))
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (formalCoefficient0_abs_le_divisors hH a b (z.1 * t.1))
        (formalCoefficient0_abs_le_divisors hH a b (z.2 * t.2))
        (abs_nonneg _) (Nat.cast_nonneg _)) (by positivity)
  · simp only [norm_zero]
    positivity

theorem formalWeightedPolynomial_lattice_norm_summable
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (N : ℕ) (α : ℕ → ℂ) :
    Summable (fun n : ℤ × ℤ =>
      ‖w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
        formalWeightedPolynomial n.1 n.2 N α‖) :=
  schwartz_model_product_norm_summable w A B hA hB _
    (fun n => formalWeightedPolynomial_norm_le_divisor_sum hH n.1 n.2 N α)

theorem formalWeightedPolynomial_lattice_summable
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (N : ℕ) (α : ℕ → ℂ) :
    Summable (fun n : ℤ × ℤ =>
      w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) * formalWeightedPolynomial n.1 n.2 N α) :=
  (formalWeightedPolynomial_lattice_norm_summable hH w A B hA hB N α).of_norm

theorem formalWeightedPolynomial_square_lattice_norm_summable
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (N : ℕ) (α : ℕ → ℂ) :
    Summable (fun n : ℤ × ℤ =>
      ‖w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
        ((‖formalWeightedPolynomial n.1 n.2 N α‖ ^ 2 : ℝ) : ℂ)‖) :=
  schwartz_model_product_norm_summable w A B hA hB _
    (fun n => formalWeightedPolynomial_square_norm_le_divisor_sum hH n.1 n.2 N α)

theorem formalWeightedPolynomial_square_lattice_summable
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (N : ℕ) (α : ℕ → ℂ) :
    Summable (fun n : ℤ × ℤ =>
      w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
        ((‖formalWeightedPolynomial n.1 n.2 N α‖ ^ 2 : ℝ) : ℂ)) :=
  (formalWeightedPolynomial_square_lattice_norm_summable hH w A B hA hB N α).of_norm

theorem formalHeadPolynomialBlock_lattice_norm_summable
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (N : ℕ) (α : ℕ → ℂ)
    (h : ℕ) (R : Finset ℕ) :
    Summable (fun n : ℤ × ℤ =>
      ‖w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
        formalHeadPolynomialBlock n.1 n.2 N α h R‖) :=
  schwartz_model_product_norm_summable w A B hA hB _
    (fun n => formalHeadPolynomialBlock_norm_le_divisor_sum hH n.1 n.2 N α h R)

theorem formalHeadPolynomialBlock_lattice_summable
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (N : ℕ) (α : ℕ → ℂ)
    (h : ℕ) (R : Finset ℕ) :
    Summable (fun n : ℤ × ℤ =>
      w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) * formalHeadPolynomialBlock n.1 n.2 N α h R) :=
  (formalHeadPolynomialBlock_lattice_norm_summable hH w A B hA hB N α h R).of_norm

theorem formalAllocationPolynomialBlock_lattice_norm_summable
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (N : ℕ) (α : ℕ → ℂ)
    (h : ℕ) (z : ℕ × ℕ) (R : Finset ℕ) :
    Summable (fun n : ℤ × ℤ =>
      ‖w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
        formalAllocationPolynomialBlock n.1 n.2 N α h z R‖) :=
  schwartz_model_product_norm_summable w A B hA hB _
    (fun n => formalAllocationPolynomialBlock_norm_le_divisor_sum hH n.1 n.2 N α h z R)

theorem formalAllocationPolynomialBlock_lattice_summable
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (N : ℕ) (α : ℕ → ℂ)
    (h : ℕ) (z : ℕ × ℕ) (R : Finset ℕ) :
    Summable (fun n : ℤ × ℤ =>
      w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) * formalAllocationPolynomialBlock n.1 n.2 N α h z R) :=
  (formalAllocationPolynomialBlock_lattice_norm_summable hH w A B hA hB N α h z R).of_norm

noncomputable def formalPolynomialAverage (w : 𝓢(ℝ × ℝ, ℂ)) (A B : ℝ)
    (N : ℕ) (α : ℕ → ℂ) : ℂ :=
  (∑' n : ℤ × ℤ, w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
    formalWeightedPolynomial n.1 n.2 N α) / ((A * B : ℝ) : ℂ)

noncomputable def formalPolynomialSquareAverage (w : 𝓢(ℝ × ℝ, ℂ)) (A B : ℝ)
    (N : ℕ) (α : ℕ → ℂ) : ℂ :=
  (∑' n : ℤ × ℤ, w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
    ((‖formalWeightedPolynomial n.1 n.2 N α‖ ^ 2 : ℝ) : ℂ)) / ((A * B : ℝ) : ℂ)

/-- The original normalized full-model first average is exactly the
finite sum of the actual head averages, with its original product cutoff. -/
theorem formalPolynomialAverage_eq_head_averages
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (N : ℕ) (α : ℕ → ℂ) :
    formalPolynomialAverage w A B N α =
      ∑ h ∈ (Finset.Icc 1 N).filter (fun h => squarefreePart h = 1),
        formalHeadPolynomialAverage w A B N α h
          ((Finset.Icc 1 N).filter (fun r => Squarefree r ∧ r.Coprime 6 ∧
            h.Coprime r ∧ h * r ≤ N)) := by
  let H : Finset ℕ := (Finset.Icc 1 N).filter (fun h => squarefreePart h = 1)
  let R : ℕ → Finset ℕ := fun h => (Finset.Icc 1 N).filter (fun r =>
    Squarefree r ∧ r.Coprime 6 ∧ h.Coprime r ∧ h * r ≤ N)
  have he (n : ℤ × ℤ) :
      w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) * formalWeightedPolynomial n.1 n.2 N α =
        ∑ h ∈ H, w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
          formalHeadPolynomialBlock n.1 n.2 N α h (R h) := by
    rw [formalWeightedPolynomial_eq_head_blocks, Finset.mul_sum]
  unfold formalPolynomialAverage
  simp_rw [he]
  rw [Summable.tsum_finsetSum (fun h _ =>
    formalHeadPolynomialBlock_lattice_summable hH w A B hA hB N α h (R h)),
    Finset.sum_div] <;> rfl

/-- The original normalized full-model second average is exactly the
finite sum over actual heads and their actual divisor-pair allocations.
The two original cutoffs and the conjugate phases are unchanged. -/
theorem formalPolynomialSquareAverage_eq_allocation_averages
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (N : ℕ) (α : ℕ → ℂ) :
    formalPolynomialSquareAverage w A B N α =
      ∑ h ∈ (Finset.Icc 1 (N ^ 2)).filter (fun h => squarefreePart h = 1),
        ∑ z ∈ h.divisorsAntidiagonal, formalAllocationPolynomialAverage w A B N α h z
          ((Finset.Icc 1 (N ^ 2)).filter (fun r => Squarefree r ∧ r.Coprime 6 ∧
            h.Coprime r ∧ h * r ≤ N ^ 2)) := by
  let H : Finset ℕ := (Finset.Icc 1 (N ^ 2)).filter (fun h => squarefreePart h = 1)
  let R : ℕ → Finset ℕ := fun h => (Finset.Icc 1 (N ^ 2)).filter (fun r =>
    Squarefree r ∧ r.Coprime 6 ∧ h.Coprime r ∧ h * r ≤ N ^ 2)
  have he (n : ℤ × ℤ) :
      w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
        ((‖formalWeightedPolynomial n.1 n.2 N α‖ ^ 2 : ℝ) : ℂ) =
        ∑ h ∈ H, ∑ z ∈ h.divisorsAntidiagonal,
          w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
            formalAllocationPolynomialBlock n.1 n.2 N α h z (R h) := by
    rw [formalWeightedPolynomial_square_eq_allocation_blocks, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h hh
    rw [Finset.mul_sum]
  have hs (h : ℕ) (z : ℕ × ℕ) : Summable (fun n : ℤ × ℤ =>
      w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
        formalAllocationPolynomialBlock n.1 n.2 N α h z (R h)) :=
    formalAllocationPolynomialBlock_lattice_summable hH w A B hA hB N α h z (R h)
  unfold formalPolynomialSquareAverage
  simp_rw [he]
  rw [Summable.tsum_finsetSum (fun h _ => summable_sum (fun z _ => hs h z)),
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro h hh
  rw [Summable.tsum_finsetSum (fun z _ => hs h z), Finset.sum_div] <;> rfl

#print axioms schwartz_model_product_norm_summable
#print axioms formalWeightedPolynomial_norm_le_divisor_sum
#print axioms formalWeightedPolynomial_square_norm_le_divisor_sum
#print axioms formalHeadPolynomialBlock_norm_le_divisor_sum
#print axioms formalAllocationPolynomialBlock_norm_le_divisor_sum
#print axioms formalWeightedPolynomial_lattice_norm_summable
#print axioms formalWeightedPolynomial_lattice_summable
#print axioms formalWeightedPolynomial_square_lattice_norm_summable
#print axioms formalWeightedPolynomial_square_lattice_summable
#print axioms formalHeadPolynomialBlock_lattice_norm_summable
#print axioms formalHeadPolynomialBlock_lattice_summable
#print axioms formalAllocationPolynomialBlock_lattice_norm_summable
#print axioms formalAllocationPolynomialBlock_lattice_summable
#print axioms formalPolynomialAverage
#print axioms formalPolynomialSquareAverage
#print axioms formalPolynomialAverage_eq_head_averages
#print axioms formalPolynomialSquareAverage_eq_allocation_averages

end EllipticFirstMoment
