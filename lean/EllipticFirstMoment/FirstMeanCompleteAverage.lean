import EllipticFirstMoment.CovarianceActualLocalCases
import EllipticFirstMoment.SmallPrimeWeightedMean

set_option autoImplicit false

/-! # The actual first coefficient mean and its CRT factors

The mean is defined by averaging `formalCoefficient0` itself over a full
integer residue system. Its equality with the product of the actual local
means is proved from CRT. Enlarging the set of high primes does not change
the mean, because every added prime has exponent zero and local mean one.
Development draft awaiting coordinated compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

def firstMeanPrimeSupport (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => 3 < p)

theorem firstMeanPrimeSupport_prime (n : ℕ) (p : ℕ)
    (hp : p ∈ firstMeanPrimeSupport n) : p.Prime :=
  Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1

theorem firstMeanPrimeSupport_gt_three (n : ℕ) (p : ℕ)
    (hp : p ∈ firstMeanPrimeSupport n) : 3 < p :=
  (Finset.mem_filter.mp hp).2

noncomputable def firstMeanPrimeFactor (p j : ℕ) : ℝ :=
  if hp : p.Prime then @covarianceLocalAverage p ⟨hp⟩ (fun _ _ => 1) j 0 else 1

theorem firstMeanPrimeFactor_eq {p : ℕ} [Fact p.Prime] (j : ℕ) :
    firstMeanPrimeFactor p j = covarianceLocalAverage p (fun _ _ => 1) j 0 := by
  simp only [firstMeanPrimeFactor, dif_pos (Fact.out : p.Prime)]

theorem firstMeanPrimeFactor_zero (p : ℕ) : firstMeanPrimeFactor p 0 = 1 := by
  by_cases hp : p.Prime
  · letI : Fact p.Prime := ⟨hp⟩
    rw [firstMeanPrimeFactor_eq, covarianceLocalAverage_zero_zero]
  · simp only [firstMeanPrimeFactor, dif_neg hp]

noncomputable def firstMeanCompleteAverage (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime) (n : ℕ) : ℝ := by
  letI : NeZero (∏ i : Option ↥P, covarianceCRTModulus P i) :=
    ⟨covarianceCRTProduct_ne_zero P hp⟩
  exact (∑ a : ZMod (∏ i : Option ↥P, covarianceCRTModulus P i),
    ∑ b : ZMod (∏ i : Option ↥P, covarianceCRTModulus P i),
      formalCoefficient0 a.val b.val n) /
        ((∏ i : Option ↥P, covarianceCRTModulus P i : ℕ) : ℝ) ^ 2

theorem formalCoefficient0_mul_index_one (a b : ℤ) (n : ℕ) :
    formalCoefficient0 a b n * formalCoefficient0 a b 1 = formalCoefficient0 a b n := by
  rw [formalCoefficient0_one]
  unfold formalCoefficient0 SmallPrime.smallKappa
  split_ifs <;> simp

theorem covariance_first_index_eq_complete (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime) (n : ℕ) :
    covarianceActualCompleteAverage P hp n 1 1 1 = firstMeanCompleteAverage P hp n := by
  simp [covarianceActualCompleteAverage, firstMeanCompleteAverage,
    formalCoefficient0_mul_index_one]

theorem firstMeanCompleteAverage_eq_product {n : ℕ} (hn : n ≠ 0)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (hp3 : ∀ p ∈ P, 3 < p)
    (hnP : ∀ p ∈ n.primeFactors, 3 < p → p ∈ P) :
    firstMeanCompleteAverage P hp n =
      smallPrimeFirstLocalAverage (n.factorization 2) (n.factorization 3) *
        ∏ p ∈ P, firstMeanPrimeFactor p (n.factorization p) := by
  rw [← covariance_first_index_eq_complete]
  have h := covariance_actual_complete_average_eq hn (by decide : (1 : ℕ) ≠ 0)
    (by simp : Squarefree (1 : ℕ)) (by simp : Squarefree (1 : ℕ)) P hp hp3 hnP
    (by simp) (by simp) (by simp)
  rw [h]
  simp only [Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply]
  change smallPrimeFirstLocalAverage _ _ * _ = _
  congr 1
  rw [← Finset.prod_coe_sort P (fun p => firstMeanPrimeFactor p (n.factorization p))]
  apply Finset.prod_congr rfl
  intro p _
  letI : Fact p.val.Prime := ⟨hp p.val p.property⟩
  change covarianceActualPrimeAverage p.val 1 1 (n.factorization p.val, 0) = _
  have hnot : ¬ p.val ∣ 1 := (hp p.val p.property).not_dvd_one
  rw [covarianceActualPrimeAverage_unramified 1 1 _ hnot hnot, firstMeanPrimeFactor_eq]

noncomputable def firstMeanActualAverage (n : ℕ) : ℝ :=
  if n = 0 then 0 else
    firstMeanCompleteAverage (firstMeanPrimeSupport n) (firstMeanPrimeSupport_prime n) n

theorem firstMeanActualAverage_zero : firstMeanActualAverage 0 = 0 := by
  simp only [firstMeanActualAverage, if_pos rfl, ite_true]

theorem firstMeanActualAverage_eq_product {n : ℕ} (hn : n ≠ 0) :
    firstMeanActualAverage n =
      smallPrimeFirstLocalAverage (n.factorization 2) (n.factorization 3) *
        ∏ p ∈ firstMeanPrimeSupport n, firstMeanPrimeFactor p (n.factorization p) := by
  rw [firstMeanActualAverage, if_neg hn]
  exact firstMeanCompleteAverage_eq_product hn _ (firstMeanPrimeSupport_prime n)
    (firstMeanPrimeSupport_gt_three n) (fun p hp hp3 => Finset.mem_filter.mpr ⟨hp, hp3⟩)

theorem firstMeanActualAverage_eq_product_on {n : ℕ} (hn : n ≠ 0)
    (P : Finset ℕ) (hp3 : ∀ p ∈ P, 3 < p)
    (hnP : ∀ p ∈ n.primeFactors, 3 < p → p ∈ P) :
    firstMeanActualAverage n =
      smallPrimeFirstLocalAverage (n.factorization 2) (n.factorization 3) *
        ∏ p ∈ P, firstMeanPrimeFactor p (n.factorization p) := by
  rw [firstMeanActualAverage_eq_product hn]
  congr 1
  apply Finset.prod_subset
  · intro p hp
    obtain ⟨hpn, hp3⟩ := Finset.mem_filter.mp hp
    exact hnP p hpn hp3
  · intro p hp hnot
    have hnprime : p ∉ n.primeFactors := by
      intro hpn
      exact hnot (Finset.mem_filter.mpr ⟨hpn, hp3 p hp⟩)
    have hz : n.factorization p = 0 := by
      apply Finsupp.notMem_support_iff.mp
      simpa only [Nat.support_factorization] using hnprime
    rw [hz, firstMeanPrimeFactor_zero]

theorem firstMeanActualAverage_eq_complete_on {n : ℕ} (hn : n ≠ 0)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (hp3 : ∀ p ∈ P, 3 < p)
    (hnP : ∀ p ∈ n.primeFactors, 3 < p → p ∈ P) :
    firstMeanActualAverage n = firstMeanCompleteAverage P hp n := by
  rw [firstMeanActualAverage_eq_product_on hn P hp3 hnP,
    firstMeanCompleteAverage_eq_product hn P hp hp3 hnP]

#print axioms firstMeanPrimeSupport_prime
#print axioms firstMeanPrimeSupport_gt_three
#print axioms firstMeanPrimeFactor_eq
#print axioms firstMeanPrimeFactor_zero
#print axioms formalCoefficient0_mul_index_one
#print axioms covariance_first_index_eq_complete
#print axioms firstMeanCompleteAverage_eq_product
#print axioms firstMeanActualAverage_zero
#print axioms firstMeanActualAverage_eq_product
#print axioms firstMeanActualAverage_eq_product_on
#print axioms firstMeanActualAverage_eq_complete_on

end EllipticFirstMoment
