import EllipticFirstMoment.CovarianceCompleteMass

set_option autoImplicit false

/-! Uniform q and M dependence of the actual complete covariance mass.
Primes from q or g may exceed M: only the unrestricted primes must be at
most M. The constants precede the twists, support set and index ranges.
Development draft awaiting coordinated compilation. -/

namespace EllipticFirstMoment

open scoped BigOperators Classical

theorem covariance_prime_majorant_product_eq {q g : ℕ} (hq : q ≠ 0)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (hqP : q.primeFactors ⊆ P) :
    (∏ p ∈ P, covariancePrimeMassMajorant q g p) =
      (∏ p ∈ q.primeFactors, 64 / (p : ℝ)) *
        ∏ p ∈ P.filter (fun p => ¬ p ∣ q ∧ ¬ p ∣ g),
          (1 + 1 / (p : ℝ) + 256 / (p : ℝ) ^ 2) := by
  have he (p : ℕ) : covariancePrimeMassMajorant q g p =
      (if p ∣ q then 64 / (p : ℝ) else 1) *
        (if ¬ p ∣ q ∧ ¬ p ∣ g then (1 + 1 / (p : ℝ) + 256 / (p : ℝ) ^ 2) else 1) := by
    by_cases hqp : p ∣ q <;> by_cases hgp : p ∣ g <;>
      simp [covariancePrimeMassMajorant, hqp, hgp]
  simp_rw [he]
  rw [Finset.prod_mul_distrib, prime_product_extend_divisibility
    (fun p => 64 / (p : ℝ)) P hp hq hqP, ← Finset.prod_filter]

theorem covariance_prime_majorant_product_small_power {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q g : ℕ), Squarefree q →
      ∀ M : ℝ, 2 ≤ M →
      ∀ (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime), q.primeFactors ⊆ P →
      (∀ p ∈ P, ¬ p ∣ q → ¬ p ∣ g → (p : ℝ) ≤ M) →
      (∏ p ∈ P, covariancePrimeMassMajorant q g p) ≤
        C * (q : ℝ) ^ (η - 1) * M ^ η := by
  obtain ⟨Cq, hCq, hqbound⟩ := covariance_ramified_majorant_small_power hη
  obtain ⟨CM, hCM, hMbound⟩ := covariance_prime_product_small_power η hη
  refine ⟨Cq * CM, mul_pos hCq hCM, ?_⟩
  intro q g hq M hM P hp hqP hpM
  let U := P.filter (fun p => ¬ p ∣ q ∧ ¬ p ∣ g)
  have hUprime : ∀ p ∈ U, p.Prime := by
    intro p hpU
    exact hp p (Finset.mem_filter.mp hpU).1
  have hUM : ∀ p ∈ U, (p : ℝ) ≤ M := by
    intro p hpU
    obtain ⟨hpP, hqp, hgp⟩ := Finset.mem_filter.mp hpU
    exact hpM p hpP hqp hgp
  have hUnonneg : 0 ≤ ∏ p ∈ U, (1 + 1 / (p : ℝ) + 256 / (p : ℝ) ^ 2) :=
    Finset.prod_nonneg (fun p _ => by positivity)
  rw [covariance_prime_majorant_product_eq hq.ne_zero P hp hqP]
  calc
    _ ≤ (Cq * (q : ℝ) ^ (η - 1)) * (CM * M ^ η) :=
      mul_le_mul (hqbound q hq) (hMbound M hM U hUprime hUM) hUnonneg
        (mul_nonneg hCq.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    _ = _ := by ring

theorem covariance_complete_mass_small_power (hH : PrimeCubicHasseInput)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q g : ℕ), Squarefree q → Squarefree g → q.Coprime g →
      ∀ M : ℝ, 2 ≤ M →
      ∀ (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime), (∀ p ∈ P, 3 < p) →
      q.primeFactors ⊆ P → g.primeFactors ⊆ P →
      (∀ p ∈ P, ¬ p ∣ q → ¬ p ∣ g → (p : ℝ) ≤ M) →
      ∀ T : Finset (ℕ × ℕ), (∀ mn ∈ T, mn.1 ≠ 0 ∧ mn.2 ≠ 0) →
      (∀ mn ∈ T,
        (∀ p ∈ mn.1.primeFactors, 3 < p → p ∈ P) ∧
        (∀ p ∈ mn.2.primeFactors, 3 < p → p ∈ P)) →
      (∀ p ∈ P, p ∣ g → ∀ mn ∈ T,
        mn.1.factorization p = 0 ∧ mn.2.factorization p = 0) →
      (∑ mn ∈ T, |covarianceActualCompleteAverage P hp mn.1 mn.2 q g| /
        Real.sqrt ((mn.1 * mn.2 : ℕ) : ℝ)) ≤ C * (q : ℝ) ^ (η - 1) * M ^ η := by
  obtain ⟨C, hC, hbound⟩ := covariance_prime_majorant_product_small_power hη
  refine ⟨65536 * C, by positivity, ?_⟩
  intro q g hq hg hqg M hM P hp hp3 hqP hgP hpM T hT hP hcommon
  calc
    _ ≤ 65536 * ∏ p ∈ P, covariancePrimeMassMajorant q g p :=
      covariance_complete_mass_le_finite_product hH hq hg hqg P hp hp3 hqP hgP T hT hP hcommon
    _ ≤ 65536 * (C * (q : ℝ) ^ (η - 1) * M ^ η) :=
      mul_le_mul_of_nonneg_left (hbound q g hq M hM P hp hqP hpM) (by norm_num)
    _ = _ := by ring

#print axioms covariance_prime_majorant_product_eq
#print axioms covariance_prime_majorant_product_small_power
#print axioms covariance_complete_mass_small_power

end EllipticFirstMoment
