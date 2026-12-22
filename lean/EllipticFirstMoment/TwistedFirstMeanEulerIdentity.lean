import EllipticFirstMoment.TwistedFirstMeanResidue

set_option autoImplicit false
set_option maxHeartbeats 2400000

/-!
# The true twisted arithmetic constant and its uniform positivity

The full Dirichlet series of the actual complete coefficients is
identified with the averaged small-prime factor and the genuine twisted
large-prime Euler product. The proof exchanges only absolutely summable
series with finite residue averages. This closes the coefficient-to-
Euler-product identification, including the existing kappa mask.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

theorem primeTwistedFirstMeanActualAverage_residue_mean {d : ℕ}
    (hd : d.Prime) (hd3 : 3 < d) (n : ℕ) :
    primeTwistedFirstMeanActualAverage d hd n * (n : ℝ) ^ (-(1 / 2 : ℝ)) =
      ((1 - 1 / (d : ℝ)) / (covarianceSmallModulus : ℝ) ^ 2) *
        (∑ a : ZMod covarianceSmallModulus, ∑ b : ZMod covarianceSmallModulus,
          (SmallPrime.smallKappa (a.val : ℤ) (b.val : ℤ) : ℝ) *
            twistedFirstMeanResidueTerm d (a.val : ℤ) (b.val : ℤ) n) := by
  rw [primeTwistedFirstMeanActualAverage_eq hd hd3]
  calc
    _ = ((1 - 1 / (d : ℝ)) * (jacobiSym (n : ℤ) d : ℝ)) *
        (firstMeanActualAverage n * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
    _ = ((1 - 1 / (d : ℝ)) / (covarianceSmallModulus : ℝ) ^ 2) *
        ((jacobiSym (n : ℤ) d : ℝ) *
          (∑ a : ZMod covarianceSmallModulus, ∑ b : ZMod covarianceSmallModulus,
            (SmallPrime.smallKappa (a.val : ℤ) (b.val : ℤ) : ℝ) *
              firstMeanResidueTerm (a.val : ℤ) (b.val : ℤ) n)) := by
      rw [firstMeanActualAverage_residue_mean]
      ring
    _ = _ := by
      apply congrArg (fun x : ℝ =>
        ((1 - 1 / (d : ℝ)) / (covarianceSmallModulus : ℝ) ^ 2) * x)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      dsimp only [twistedFirstMeanResidueTerm]
      ring

theorem primeTwistedFirstMeanActualAverage_dirichlet_tsum (hH : PrimeCubicHasseInput)
    {d : ℕ} (hd : d.Prime) (hd3 : 3 < d) (hd24 : d % 24 = 1) :
    (∑' n : ℕ, primeTwistedFirstMeanActualAverage d hd n * (n : ℝ) ^ (-(1 / 2 : ℝ))) =
      SmallPrime.completeSmallPrimeEulerMean *
        (letI : Fact d.Prime := ⟨hd⟩; twistedLargePrimeFirstMomentProduct d) := by
  letI : Fact d.Prime := ⟨hd⟩
  have hb (a b : ZMod covarianceSmallModulus) : Summable (fun n : ℕ =>
      (SmallPrime.smallKappa (a.val : ℤ) (b.val : ℤ) : ℝ) *
        twistedFirstMeanResidueTerm d (a.val : ℤ) (b.val : ℤ) n) :=
    (twistedFirstMeanResidueTerm_summable hH d _ _).mul_left _
  have ha (a : ZMod covarianceSmallModulus) : Summable (fun n : ℕ =>
      ∑ b : ZMod covarianceSmallModulus,
        (SmallPrime.smallKappa (a.val : ℤ) (b.val : ℤ) : ℝ) *
          twistedFirstMeanResidueTerm d (a.val : ℤ) (b.val : ℤ) n) :=
    summable_sum (fun b _ => hb a b)
  simp_rw [primeTwistedFirstMeanActualAverage_residue_mean hd hd3]
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun a _ => ha a)]
  have hinner (a : ZMod covarianceSmallModulus) :
      (∑' n : ℕ, ∑ b : ZMod covarianceSmallModulus,
        (SmallPrime.smallKappa (a.val : ℤ) (b.val : ℤ) : ℝ) *
          twistedFirstMeanResidueTerm d (a.val : ℤ) (b.val : ℤ) n) =
      ∑ b : ZMod covarianceSmallModulus,
        (SmallPrime.smallKappa (a.val : ℤ) (b.val : ℤ) : ℝ) *
          (SmallPrime.extendedLocalEulerValue 2 (a.val : ℤ) (b.val : ℤ) *
            SmallPrime.extendedLocalEulerValue 3 (a.val : ℤ) (b.val : ℤ) *
              (largePrimeFirstMomentProduct / primeLocalEulerMean d)) := by
    rw [Summable.tsum_finsetSum (fun b _ => hb a b)]
    simp only [tsum_mul_left, twistedFirstMeanResidueTerm_tsum hH hd3 hd24]
  simp_rw [hinner]
  rw [twistedLargePrimeFirstMomentProduct_ratio hH hd3]
  have hperiod : SmallPrime.smallPrimePeriod.natAbs = covarianceSmallModulus := by
    norm_num [SmallPrime.smallPrimePeriod, covarianceSmallModulus]
  have hperiodR : (SmallPrime.smallPrimePeriod : ℝ) = (covarianceSmallModulus : ℝ) := by
    norm_num [SmallPrime.smallPrimePeriod, covarianceSmallModulus]
  simp only [SmallPrime.completeSmallPrimeEulerMean, hperiod, hperiodR]
  have heq :
      (∑ a : ZMod covarianceSmallModulus, ∑ b : ZMod covarianceSmallModulus,
        (SmallPrime.smallKappa (a.val : ℤ) (b.val : ℤ) : ℝ) *
          (SmallPrime.extendedLocalEulerValue 2 (a.val : ℤ) (b.val : ℤ) *
            SmallPrime.extendedLocalEulerValue 3 (a.val : ℤ) (b.val : ℤ) *
              (largePrimeFirstMomentProduct / primeLocalEulerMean d))) =
      (∑ a : ZMod covarianceSmallModulus, ∑ b : ZMod covarianceSmallModulus,
        (SmallPrime.smallKappa (a.val : ℤ) (b.val : ℤ) : ℝ) *
          SmallPrime.extendedLocalEulerValue 2 (a.val : ℤ) (b.val : ℤ) *
            SmallPrime.extendedLocalEulerValue 3 (a.val : ℤ) (b.val : ℤ)) *
        (largePrimeFirstMomentProduct / primeLocalEulerMean d) := by
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha'
    apply Finset.sum_congr rfl
    intro b hb'
    ring
  rw [heq]
  let S : ℝ := ∑ a : ZMod covarianceSmallModulus, ∑ b : ZMod covarianceSmallModulus,
    (SmallPrime.smallKappa (a.val : ℤ) (b.val : ℤ) : ℝ) *
      SmallPrime.extendedLocalEulerValue 2 (a.val : ℤ) (b.val : ℤ) *
        SmallPrime.extendedLocalEulerValue 3 (a.val : ℤ) (b.val : ℤ)
  change ((1 - 1 / (d : ℝ)) / (covarianceSmallModulus : ℝ) ^ 2) *
      (S * (largePrimeFirstMomentProduct / primeLocalEulerMean d)) =
    (S / (covarianceSmallModulus : ℝ) ^ 2) *
      (((1 - 1 / (d : ℝ)) / primeLocalEulerMean d) * largePrimeFirstMomentProduct)
  ring

theorem primeTwistedFirstMeanActualAverage_dirichlet_ratio (hH : PrimeCubicHasseInput)
    {d : ℕ} (hd : d.Prime) (hd3 : 3 < d) (hd24 : d % 24 = 1) :
    (∑' n : ℕ, primeTwistedFirstMeanActualAverage d hd n * (n : ℝ) ^ (-(1 / 2 : ℝ))) =
      ((1 - 1 / (d : ℝ)) / (letI : Fact d.Prime := ⟨hd⟩; primeLocalEulerMean d)) *
        (SmallPrime.completeSmallPrimeEulerMean * largePrimeFirstMomentProduct) := by
  letI : Fact d.Prime := ⟨hd⟩
  rw [primeTwistedFirstMeanActualAverage_dirichlet_tsum hH hd hd3 hd24,
    twistedLargePrimeFirstMomentProduct_ratio hH hd3]
  ring

theorem primeTwistedFirstMeanActualAverage_dirichlet_uniform_bounds
    (hH : PrimeCubicHasseInput) {d : ℕ} (hd : d.Prime) (hd3 : 3 < d) (hd24 : d % 24 = 1) :
    (3 / 68 : ℝ) * (SmallPrime.completeSmallPrimeEulerMean * largePrimeFirstMomentProduct) ≤
      (∑' n : ℕ, primeTwistedFirstMeanActualAverage d hd n * (n : ℝ) ^ (-(1 / 2 : ℝ))) ∧
    (∑' n : ℕ, primeTwistedFirstMeanActualAverage d hd n * (n : ℝ) ^ (-(1 / 2 : ℝ))) ≤
      4 * (SmallPrime.completeSmallPrimeEulerMean * largePrimeFirstMomentProduct) := by
  letI : Fact d.Prime := ⟨hd⟩
  rw [primeTwistedFirstMeanActualAverage_dirichlet_ratio hH hd hd3 hd24]
  have : 0 < SmallPrime.completeSmallPrimeEulerMean * largePrimeFirstMomentProduct :=
    by
      with_reducible
        exact mul_pos (a := SmallPrime.completeSmallPrimeEulerMean)
          (b := largePrimeFirstMomentProduct) SmallPrime.completeSmallPrimeEulerMean_pos
          (largePrimeFirstMomentProduct_pos hH)
  with_reducible
    exact ⟨mul_le_mul_of_nonneg_right (primeLocalEulerMean_twist_ratio_bounds hH hd3).1 this.le,
      mul_le_mul_of_nonneg_right (primeLocalEulerMean_twist_ratio_bounds hH hd3).2 this.le⟩

theorem primeTwistedFirstMeanActualAverage_dirichlet_tsum_pos
    (hH : PrimeCubicHasseInput) {d : ℕ} (hd : d.Prime) (hd3 : 3 < d) (hd24 : d % 24 = 1) :
    0 < ∑' n : ℕ, primeTwistedFirstMeanActualAverage d hd n * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have : 0 < SmallPrime.completeSmallPrimeEulerMean * largePrimeFirstMomentProduct :=
    by
      with_reducible
        exact mul_pos (a := SmallPrime.completeSmallPrimeEulerMean)
          (b := largePrimeFirstMomentProduct) SmallPrime.completeSmallPrimeEulerMean_pos
          (largePrimeFirstMomentProduct_pos hH)
  with_reducible
    exact (mul_pos (by norm_num : (0 : ℝ) < 3 / 68) this).trans_le
      (primeTwistedFirstMeanActualAverage_dirichlet_uniform_bounds hH hd hd3 hd24).1

#print axioms primeTwistedFirstMeanActualAverage_residue_mean
#print axioms primeTwistedFirstMeanActualAverage_dirichlet_tsum
#print axioms primeTwistedFirstMeanActualAverage_dirichlet_ratio
#print axioms primeTwistedFirstMeanActualAverage_dirichlet_uniform_bounds
#print axioms primeTwistedFirstMeanActualAverage_dirichlet_tsum_pos

end EllipticFirstMoment
