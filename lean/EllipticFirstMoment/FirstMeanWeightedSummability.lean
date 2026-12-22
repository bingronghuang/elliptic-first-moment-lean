import EllipticFirstMoment.FirstMeanCompleteAverage
import EllipticFirstMoment.LocalMeanAbsoluteEulerProduct
import EllipticFirstMoment.CovarianceCentralAllocation
import EllipticFirstMoment.DivisorGrowth

set_option autoImplicit false

/-! # Weighted absolute convergence of the actual integer means

For every theta < 1/4, the complete means of the actual masked formal
coefficients satisfy sum_n |a(n)| n^(theta-1/2) < infinity. The finite
integer indices inject into their own local exponent images. CRT, the
small-prime bound and the convergent high-prime Euler product then give
one bound before all finite index and prime cutoffs. The only external
mathematical input is the explicitly named classical Hasse bound.
Development draft awaiting coordinated compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

def firstMeanExponentType (P : Finset ℕ) : Option ↥P → Type
  | none => ℕ × ℕ
  | some _ => ℕ

noncomputable def firstMeanExponentVector (P : Finset ℕ) (n : ℕ) :
    (i : Option ↥P) → firstMeanExponentType P i
  | none => (n.factorization 2, n.factorization 3)
  | some p => n.factorization p.val

noncomputable def firstMeanWeightedLocal (P : Finset ℕ) (θ : ℝ) :
    (i : Option ↥P) → firstMeanExponentType P i → ℝ
  | none => fun (e : ℕ × ℕ) => |smallPrimeFirstLocalAverage e.1 e.2| *
      ((2 : ℝ) ^ (θ - 1 / 2)) ^ e.1 * ((3 : ℝ) ^ (θ - 1 / 2)) ^ e.2
  | some p => fun (j : ℕ) =>
      |firstMeanPrimeFactor p.val j| * ((p.val : ℝ) ^ (θ - 1 / 2)) ^ j

theorem firstMeanWeightedLocal_nonneg (P : Finset ℕ) (θ : ℝ)
    (i : Option ↥P) (e : firstMeanExponentType P i) :
    0 ≤ firstMeanWeightedLocal P θ i e := by
  cases i <;> dsimp only [firstMeanWeightedLocal] <;> positivity

theorem firstMeanExponentVector_injOn (S P : Finset ℕ)
    (hS : ∀ n ∈ S, n ≠ 0)
    (hP : ∀ n ∈ S, ∀ p ∈ n.primeFactors, 3 < p → p ∈ P) :
    Set.InjOn (firstMeanExponentVector P) (S : Set ℕ) := by
  intro m hm n hn he
  apply factorizationOn_eq_implies_eq (hS m hm) (hS n hn)
    (prime_support_subset_two_three_high P (hP m hm))
    (prime_support_subset_two_three_high P (hP n hn))
  funext p
  obtain hp2 | hp3 | hpP := by
    simpa only [Finset.mem_insert] using p.property
  · simpa only [factorizationOn, hp2, firstMeanExponentVector] using
      congrArg Prod.fst (congrFun he none)
  · simpa only [factorizationOn, hp3, firstMeanExponentVector] using
      congrArg Prod.snd (congrFun he none)
  · exact congrFun he (some ⟨p.val, hpP⟩)

theorem nat_rpow_two_three_high_product {n : ℕ} (hn : n ≠ 0) (s : ℝ)
    (P : Finset ℕ) (hp3 : ∀ p ∈ P, 3 < p)
    (hP : ∀ p ∈ n.primeFactors, 3 < p → p ∈ P) :
    (n : ℝ) ^ s = ((2 : ℝ) ^ s) ^ n.factorization 2 *
      ((3 : ℝ) ^ s) ^ n.factorization 3 *
        ∏ p : ↥P, ((p.val : ℝ) ^ s) ^ n.factorization p.val := by
  let Q := insert 2 (insert 3 P)
  have he : (n : ℝ) = ∏ p ∈ Q, (p : ℝ) ^ n.factorization p := by
    exact_mod_cast nat_eq_factorization_product_on hn Q
      (prime_support_subset_two_three_high P hP)
  have hr : (n : ℝ) ^ s = ∏ p ∈ Q, ((p : ℝ) ^ s) ^ n.factorization p := by
    rw [he, ← finset_real_rpow_product Q _ (fun p => pow_nonneg (Nat.cast_nonneg p) _)]
    apply Finset.prod_congr rfl
    intro p hp
    exact (Real.rpow_pow_comm (Nat.cast_nonneg p) s (n.factorization p)).symm
  have h2 : 2 ∉ P := by intro h; have := hp3 2 h; omega
  have h3 : 3 ∉ P := by intro h; have := hp3 3 h; omega
  have h23 : 2 ∉ insert 3 P := by simp [h2]
  rw [hr]
  dsimp only [Q]
  rw [Finset.prod_insert h23, Finset.prod_insert h3,
    Finset.prod_coe_sort P (fun p : ℕ => ((p : ℝ) ^ s) ^ n.factorization p)]
  ring

theorem firstMean_weighted_term_eq_product {n : ℕ} (hn : n ≠ 0) (θ : ℝ)
    (P : Finset ℕ) (hp3 : ∀ p ∈ P, 3 < p)
    (hP : ∀ p ∈ n.primeFactors, 3 < p → p ∈ P) :
    |firstMeanActualAverage n| * (n : ℝ) ^ (θ - 1 / 2) =
      ∏ i : Option ↥P, firstMeanWeightedLocal P θ i (firstMeanExponentVector P n i) := by
  rw [firstMeanActualAverage_eq_product_on hn P hp3 hP,
    nat_rpow_two_three_high_product hn (θ - 1 / 2) P hp3 hP,
    abs_mul, Finset.abs_prod, Fintype.prod_option]
  simp only [firstMeanWeightedLocal, firstMeanExponentVector, Finset.prod_mul_distrib,
    Finset.prod_coe_sort P (fun p : ℕ => |firstMeanPrimeFactor p (n.factorization p)|),
    Finset.prod_coe_sort P
      (fun p : ℕ => ((p : ℝ) ^ (θ - 1 / 2)) ^ n.factorization p)]
  ring

theorem firstMean_weighted_finite_le_on (hH : PrimeCubicHasseInput)
    {θ : ℝ} (hθ : θ < 1 / 4) (S P : Finset ℕ)
    (hS : ∀ n ∈ S, n ≠ 0) (hp : ∀ p ∈ P, p.Prime) (hp3 : ∀ p ∈ P, 3 < p)
    (hP : ∀ n ∈ S, ∀ p ∈ n.primeFactors, 3 < p → p ∈ P) :
    (∑ n ∈ S, |firstMeanActualAverage n| * (n : ℝ) ^ (θ - 1 / 2)) ≤
      (smallPrimeWeightedSeriesConstant θ) ^ 2 * largePrimeAbsoluteEulerProduct θ := by
  let F (i : Option ↥P) : ℝ :=
    ∑ e ∈ S.image (fun n => firstMeanExponentVector P n i), firstMeanWeightedLocal P θ i e
  have hF (i : Option ↥P) : 0 ≤ F i :=
    Finset.sum_nonneg (fun e _ => firstMeanWeightedLocal_nonneg P θ i e)
  have hsmall : F none ≤ (smallPrimeWeightedSeriesConstant θ) ^ 2 := by
    calc
      F none = ∑ e ∈ S.image (fun n : ℕ =>
          (n.factorization 2, n.factorization 3)),
        |smallPrimeFirstLocalAverage e.1 e.2| *
          ((2 : ℝ) ^ (θ - 1 / 2)) ^ e.1 * ((3 : ℝ) ^ (θ - 1 / 2)) ^ e.2 := by
        dsimp only [F, firstMeanExponentType, firstMeanWeightedLocal]
        apply Finset.sum_congr
        · ext e
          simp only [firstMeanExponentType, Finset.mem_image, firstMeanExponentVector]
          exact @Finset.mem_image _ _ (fun a b => Classical.propDecidable (a = b)) _ _ _
        · intro e he
          rfl
      _ ≤ _ := smallPrimeFirstLocalAverage_weighted_finite_le (θ := θ)
        (by linarith) _
  have hlarge (p : ↥P) : F (some p) ≤ largePrimeAbsoluteEulerFactor θ p.val := by
    letI : Fact p.val.Prime := ⟨hp p.val p.property⟩
    calc
      F (some p) = ∑ j ∈ S.image (fun n : ℕ => n.factorization p.val),
          |firstMeanPrimeFactor p.val j| * ((p.val : ℝ) ^ (θ - 1 / 2)) ^ j := by
        dsimp only [F, firstMeanExponentType, firstMeanWeightedLocal]
        apply Finset.sum_congr
        · ext j
          simp only [firstMeanExponentType, Finset.mem_image, firstMeanExponentVector]
          exact @Finset.mem_image _ _ (fun a b => Classical.propDecidable (a = b)) _ _ _
        · intro j hj
          rfl
      _ ≤ largePrimeAbsoluteEulerFactor θ p.val := by
        simp only [firstMeanPrimeFactor_eq]
        rw [largePrimeAbsoluteEulerFactor_eq (hp3 p.val p.property)]
        exact primeLocalAbsoluteEulerMean_finite_le hH (θ := θ) (by linarith)
          (hp3 p.val p.property) _
  have halloc := finite_injective_allocation_sum_le S (firstMeanExponentVector P)
    (firstMeanExponentVector_injOn S P hS hP) (firstMeanWeightedLocal P θ)
    (firstMeanWeightedLocal_nonneg P θ)
  have he : (∑ n ∈ S, |firstMeanActualAverage n| * (n : ℝ) ^ (θ - 1 / 2)) =
      ∑ n ∈ S, ∏ i : Option ↥P,
        firstMeanWeightedLocal P θ i (firstMeanExponentVector P n i) := by
    apply Finset.sum_congr rfl
    intro n hn
    exact firstMean_weighted_term_eq_product (hS n hn) θ P hp3 (hP n hn)
  change (∑ n ∈ S, ∏ i : Option ↥P,
    firstMeanWeightedLocal P θ i (firstMeanExponentVector P n i)) ≤ ∏ i, F i at halloc
  rw [Fintype.prod_option] at halloc
  calc
    _ ≤ F none * ∏ p : ↥P, F (some p) := he.trans_le halloc
    _ ≤ (smallPrimeWeightedSeriesConstant θ) ^ 2 *
        ∏ p : ↥P, largePrimeAbsoluteEulerFactor θ p.val :=
      mul_le_mul hsmall
        (Finset.prod_le_prod₀ (fun p _ => hF (some p)) (fun p _ => hlarge p))
        (Finset.prod_nonneg (fun p _ => hF (some p))) (sq_nonneg _)
    _ ≤ _ := by
      rw [Finset.prod_coe_sort]
      exact mul_le_mul_of_nonneg_left (largePrimeAbsoluteEulerProduct_finite_le hH hθ P)
        (sq_nonneg _)

theorem firstMean_weighted_finite_le (hH : PrimeCubicHasseInput)
    {θ : ℝ} (hθ : θ < 1 / 4) (S : Finset ℕ) :
    (∑ n ∈ S, |firstMeanActualAverage n| * (n : ℝ) ^ (θ - 1 / 2)) ≤
      (smallPrimeWeightedSeriesConstant θ) ^ 2 * largePrimeAbsoluteEulerProduct θ := by
  let T := S.erase 0
  let P := (T.biUnion Nat.primeFactors).filter (fun p => 3 < p)
  have hT : ∀ n ∈ T, n ≠ 0 := by
    intro n hn
    exact (Finset.mem_erase.mp hn).1
  have hp : ∀ p ∈ P, p.Prime := by
    intro p hp
    obtain ⟨n, hn, hpn⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hp).1
    exact Nat.prime_of_mem_primeFactors hpn
  have hp3 : ∀ p ∈ P, 3 < p := fun p hp => (Finset.mem_filter.mp hp).2
  have hnP : ∀ n ∈ T, ∀ p ∈ n.primeFactors, 3 < p → p ∈ P := by
    intro n hn p hpn hp3
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨n, hn, hpn⟩, hp3⟩
  have he : (∑ n ∈ T, |firstMeanActualAverage n| * (n : ℝ) ^ (θ - 1 / 2)) =
      ∑ n ∈ S, |firstMeanActualAverage n| * (n : ℝ) ^ (θ - 1 / 2) := by
    apply Finset.sum_subset (Finset.erase_subset _ _)
    intro n hn hnT
    have hn0 : n = 0 := by
      by_contra hne
      exact hnT (Finset.mem_erase.mpr ⟨hne, hn⟩)
    rw [hn0, firstMeanActualAverage_zero, abs_zero, zero_mul]
  rw [← he]
  exact firstMean_weighted_finite_le_on hH hθ T P hT hp hp3 hnP

theorem firstMean_weighted_absolute_summable (hH : PrimeCubicHasseInput)
    {θ : ℝ} (hθ : θ < 1 / 4) :
    Summable (fun n : ℕ => |firstMeanActualAverage n| * (n : ℝ) ^ (θ - 1 / 2)) :=
  summable_of_sum_le (fun n => by positivity) (firstMean_weighted_finite_le hH hθ)

theorem firstMean_weighted_absolute_tsum_le (hH : PrimeCubicHasseInput)
    {θ : ℝ} (hθ : θ < 1 / 4) :
    (∑' n : ℕ, |firstMeanActualAverage n| * (n : ℝ) ^ (θ - 1 / 2)) ≤
      (smallPrimeWeightedSeriesConstant θ) ^ 2 * largePrimeAbsoluteEulerProduct θ :=
  Real.tsum_le_of_sum_le (fun n => by positivity) (firstMean_weighted_finite_le hH hθ)

#print axioms firstMeanWeightedLocal_nonneg
#print axioms firstMeanExponentVector_injOn
#print axioms nat_rpow_two_three_high_product
#print axioms firstMean_weighted_term_eq_product
#print axioms firstMean_weighted_finite_le_on
#print axioms firstMean_weighted_finite_le
#print axioms firstMean_weighted_absolute_summable
#print axioms firstMean_weighted_absolute_tsum_le

end EllipticFirstMoment
