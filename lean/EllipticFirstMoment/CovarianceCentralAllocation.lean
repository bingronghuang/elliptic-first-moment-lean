import EllipticFirstMoment.CovarianceExponentAllocation
import EllipticFirstMoment.CovarianceSmallBlockMass

set_option autoImplicit false

/-! Exact central Dirichlet weights for the actual covariance indices.
The square root of m*n is split using their prime factorizations, with
the two independent exponents retained at every prime. The complete
average is then enlarged to the local exponent images of the original
finite set. Development draft awaiting coordinated compilation. -/

namespace EllipticFirstMoment

open scoped BigOperators Classical

theorem nat_eq_factorization_product_on {n : ℕ} (hn : n ≠ 0)
    (P : Finset ℕ) (hP : n.primeFactors ⊆ P) :
    n = ∏ p ∈ P, p ^ n.factorization p := by
  calc
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      Nat.prod_primeFactors_pow_factorization hn
    _ = _ := by
      apply Finset.prod_subset hP
      intro p hp hnot
      have hz : n.factorization p = 0 := by
        apply Finsupp.notMem_support_iff.mp
        simpa only [Nat.support_factorization] using hnot
      rw [hz, pow_zero]

theorem sqrt_nat_factorization_product_on {n : ℕ} (hn : n ≠ 0)
    (P : Finset ℕ) (hP : n.primeFactors ⊆ P) :
    Real.sqrt n = ∏ p ∈ P, (Real.sqrt p) ^ n.factorization p := by
  have he : (n : ℝ) = ∏ p ∈ P, (p : ℝ) ^ n.factorization p := by
    exact_mod_cast nat_eq_factorization_product_on hn P hP
  calc
    _ = Real.sqrt (∏ p ∈ P, (p : ℝ) ^ n.factorization p) := congrArg Real.sqrt he
    _ = ∏ p ∈ P, Real.sqrt ((p : ℝ) ^ n.factorization p) :=
      Real.sqrt_prod P (fun p _ => pow_nonneg (Nat.cast_nonneg p) _)
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p hp
      have hs (k : ℕ) : Real.sqrt ((p : ℝ) ^ k) = (Real.sqrt p) ^ k := by
        induction k with
        | zero => simp
        | succ k ih =>
            rw [pow_succ, Real.sqrt_mul (pow_nonneg (Nat.cast_nonneg p) k), ih, pow_succ]
      exact hs _

theorem sqrt_nat_two_three_high_product {n : ℕ} (hn : n ≠ 0)
    (P : Finset ℕ) (hp3 : ∀ p ∈ P, 3 < p)
    (hP : ∀ p ∈ n.primeFactors, 3 < p → p ∈ P) :
    Real.sqrt n = (Real.sqrt 2) ^ n.factorization 2 *
      (Real.sqrt 3) ^ n.factorization 3 *
        ∏ p : ↥P, (Real.sqrt p.val) ^ n.factorization p.val := by
  have h2 : 2 ∉ P := by intro h; have := hp3 2 h; omega
  have h3 : 3 ∉ P := by intro h; have := hp3 3 h; omega
  have h23 : 2 ∉ insert 3 P := by simp [h2]
  rw [sqrt_nat_factorization_product_on hn _ (prime_support_subset_two_three_high P hP),
    Finset.prod_insert h23, Finset.prod_insert h3,
    Finset.prod_coe_sort P (fun p => (Real.sqrt p) ^ n.factorization p)]
  ring

noncomputable def covarianceExponentDenominator (P : Finset ℕ) :
    (i : Option ↥P) → covarianceExponentType P i → ℝ
  | none, e => covarianceSmallCentralDenominator e
  | some p, e => (Real.sqrt p.val) ^ (e.1 + e.2)

theorem covarianceExponentDenominator_pos (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime) (i : Option ↥P) (e : covarianceExponentType P i) :
    0 < covarianceExponentDenominator P i e := by
  cases i with
  | none => exact covarianceSmallCentralDenominator_pos e
  | some p =>
      exact pow_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hp p.val p.property).pos)) _

theorem covariance_central_denominator_product {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (P : Finset ℕ) (hp3 : ∀ p ∈ P, 3 < p)
    (hmP : ∀ p ∈ m.primeFactors, 3 < p → p ∈ P)
    (hnP : ∀ p ∈ n.primeFactors, 3 < p → p ∈ P) :
    (∏ i : Option ↥P, covarianceExponentDenominator P i
      (covarianceExponentVector P (m, n) i)) = Real.sqrt ((m * n : ℕ) : ℝ) := by
  rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m),
    sqrt_nat_two_three_high_product hm P hp3 hmP,
    sqrt_nat_two_three_high_product hn P hp3 hnP, Fintype.prod_option]
  simp only [covarianceExponentDenominator, covarianceExponentVector,
    covarianceSmallCentralDenominator, pow_add, Finset.prod_mul_distrib]
  ring

theorem covariance_complete_central_allocation_le {q g : ℕ}
    (hq : Squarefree q) (hg : Squarefree g)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (hp3 : ∀ p ∈ P, 3 < p)
    (hqP : q.primeFactors ⊆ P) (hgP : g.primeFactors ⊆ P)
    (T : Finset (ℕ × ℕ)) (hT : ∀ mn ∈ T, mn.1 ≠ 0 ∧ mn.2 ≠ 0)
    (hP : ∀ mn ∈ T,
      (∀ p ∈ mn.1.primeFactors, 3 < p → p ∈ P) ∧
      (∀ p ∈ mn.2.primeFactors, 3 < p → p ∈ P)) :
    (∑ mn ∈ T, |covarianceActualCompleteAverage P hp mn.1 mn.2 q g| /
      Real.sqrt ((mn.1 * mn.2 : ℕ) : ℝ)) ≤
        ∏ i : Option ↥P,
          ∑ e ∈ T.image (fun mn => covarianceExponentVector P mn i),
            |covarianceExponentLocalAverage P hp q g i e| /
              covarianceExponentDenominator P i e := by
  have h := covariance_complete_weighted_allocation_le hq hg P hp hp3 hqP hgP T hT hP
    (fun i e => (covarianceExponentDenominator P i e)⁻¹)
    (fun i e => inv_nonneg.mpr (covarianceExponentDenominator_pos P hp i e).le)
  have he (mn : ℕ × ℕ) (hmn : mn ∈ T) :
      (∏ i : Option ↥P, (covarianceExponentDenominator P i
        (covarianceExponentVector P mn i))⁻¹) =
          (Real.sqrt ((mn.1 * mn.2 : ℕ) : ℝ))⁻¹ := by
    rw [Finset.prod_inv_distrib,
      covariance_central_denominator_product (hT mn hmn).1 (hT mn hmn).2 P hp3
        (hP mn hmn).1 (hP mn hmn).2]
  have hsum : (∑ mn ∈ T, |covarianceActualCompleteAverage P hp mn.1 mn.2 q g| /
      Real.sqrt ((mn.1 * mn.2 : ℕ) : ℝ)) =
      ∑ mn ∈ T, |covarianceActualCompleteAverage P hp mn.1 mn.2 q g| *
        ∏ i : Option ↥P, (covarianceExponentDenominator P i
          (covarianceExponentVector P mn i))⁻¹ := by
    apply Finset.sum_congr rfl
    intro mn hmn
    rw [he mn hmn, div_eq_mul_inv]
  rw [hsum]
  simpa only [div_eq_mul_inv] using h

#print axioms nat_eq_factorization_product_on
#print axioms sqrt_nat_factorization_product_on
#print axioms sqrt_nat_two_three_high_product
#print axioms covarianceExponentDenominator
#print axioms covarianceExponentDenominator_pos
#print axioms covariance_central_denominator_product
#print axioms covariance_complete_central_allocation_le

end EllipticFirstMoment
