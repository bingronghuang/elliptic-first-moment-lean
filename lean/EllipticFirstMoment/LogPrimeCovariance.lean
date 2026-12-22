import EllipticFirstMoment.LogCovarianceComplete

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! Exact ramified factors and a cardinality main term for prime twists.
No q^eta bound is used in this module. The two distinct ramified primes
give exactly 64^2/(d1*d2), while the diagonal ramified product is one. -/

namespace EllipticFirstMoment

open Complex
open scoped BigOperators Classical ComplexConjugate

theorem covariance_prime_majorant_product_log_exact
    (hMertens : ClassicalMertensProductInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ q g : ℕ, q ≠ 0 → ∀ M : ℝ, 2 ≤ M →
      ∀ (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime), q.primeFactors ⊆ P →
      (∀ p ∈ P, ¬ p ∣ q → ¬ p ∣ g → (p : ℝ) ≤ M) →
      (∏ p ∈ P, covariancePrimeMassMajorant q g p) ≤
        C * (∏ p ∈ q.primeFactors, 64 / (p : ℝ)) * Real.log M := by
  obtain ⟨C, hC, hbound⟩ := covariance_prime_product_logarithmic hMertens
  refine ⟨C, hC, ?_⟩
  intro q g hq M hM P hp hqP hpM
  let U := P.filter (fun p => ¬ p ∣ q ∧ ¬ p ∣ g)
  have hUprime : ∀ p ∈ U, p.Prime := by
    intro p hpU
    exact hp p (Finset.mem_filter.mp hpU).1
  have hUM : ∀ p ∈ U, (p : ℝ) ≤ M := by
    intro p hpU
    obtain ⟨hpP, hqp, hgp⟩ := Finset.mem_filter.mp hpU
    exact hpM p hpP hqp hgp
  have hR : 0 ≤ ∏ p ∈ q.primeFactors, 64 / (p : ℝ) :=
    Finset.prod_nonneg (fun p hpq => by positivity)
  rw [covariance_prime_majorant_product_eq hq P hp hqP]
  calc
    _ ≤ (∏ p ∈ q.primeFactors, 64 / (p : ℝ)) * (C * Real.log M) :=
      mul_le_mul_of_nonneg_left (hbound M hM U hUprime hUM) hR
    _ = _ := by ring

theorem covariance_complete_mass_log_exact (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    :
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
        Real.sqrt ((mn.1 * mn.2 : ℕ) : ℝ)) ≤ C * (∏ p ∈ q.primeFactors, 64 / (p : ℝ)) * Real.log M := by
  obtain ⟨C, hC, hbound⟩ := covariance_prime_majorant_product_log_exact hMertens
  refine ⟨65536 * C, by positivity, ?_⟩
  intro q g hq hg hqg M hM P hp hp3 hqP hgP hpM T hT hP hcommon
  calc
    _ ≤ 65536 * ∏ p ∈ P, covariancePrimeMassMajorant q g p :=
      covariance_complete_mass_le_finite_product hH hq hg hqg P hp hp3 hqP hgP T hT hP hcommon
    _ ≤ 65536 * (C * (∏ p ∈ q.primeFactors, 64 / (p : ℝ)) * Real.log M) :=
      mul_le_mul_of_nonneg_left (hbound q g hq.ne_zero M hM P hp hqP hpM) (by norm_num)
    _ = _ := by ring

theorem covariance_cutoff_complete_mass_log_exact (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    :
    ∃ C : ℝ, 0 < C ∧ ∀ (d₁ d₂ : ℕ), Squarefree d₁ → Squarefree d₂ →
      d₁.Coprime 6 → d₂.Coprime 6 → ∀ N : ℕ, 2 ≤ N →
      (∑ mn ∈ covarianceIndexBox N,
        |(jacobiSym (mn.1 : ℤ) d₁ : ℝ) * (jacobiSym (mn.2 : ℤ) d₂ : ℝ)| *
          (|covarianceCutoffActualAverage N d₁ d₂ mn.1 mn.2| /
            Real.sqrt ((mn.1 * mn.2 : ℕ) : ℝ))) ≤
        C * (∏ p ∈ (covarianceTwistQuotient d₁ d₂).primeFactors, 64 / (p : ℝ)) * Real.log N := by
  obtain ⟨C, hC, hbound⟩ := covariance_complete_mass_log_exact hH hMertens
  refine ⟨C, hC, ?_⟩
  intro d₁ d₂ hd₁ hd₂ hd₁6 hd₂6 N hN
  let q := covarianceTwistQuotient d₁ d₂
  let g := d₁.gcd d₂
  let P := covarianceCutoffPrimeSet N q g
  let hp : ∀ p ∈ P, p.Prime := covarianceCutoffPrimeSet_prime N q g
  let T := covarianceNonzeroCharacterBox N d₁ d₂
  have hq : Squarefree q := covarianceTwistQuotient_squarefree hd₁ hd₂
  have hg : Squarefree g := hd₁.squarefree_of_dvd (Nat.gcd_dvd_left d₁ d₂)
  have hqg : q.Coprime g := covarianceTwistQuotient_coprime_gcd hd₁ hd₂
  have hq6 : q.Coprime 6 := covarianceTwistQuotient_coprime_six hd₁6 hd₂6
  have hg6 : g.Coprime 6 := hd₁6.of_dvd_left (Nat.gcd_dvd_left d₁ d₂)
  have hP3 : ∀ p ∈ P, 3 < p := covarianceCutoffPrimeSet_gt_three hq6 hg6
  have hPM : ∀ p ∈ P, ¬ p ∣ q → ¬ p ∣ g → (p : ℝ) ≤ N := by
    intro p hpP hpq hpg
    exact_mod_cast covarianceCutoffPrimeSet_unrestricted_le N q g p hpP hpq hpg
  have hT : ∀ mn ∈ T, mn.1 ≠ 0 ∧ mn.2 ≠ 0 := by
    intro mn hmn
    exact covarianceIndexBox_pos (Finset.mem_filter.mp hmn).1
  have hTP : ∀ mn ∈ T,
      (∀ p ∈ mn.1.primeFactors, 3 < p → p ∈ P) ∧
      (∀ p ∈ mn.2.primeFactors, 3 < p → p ∈ P) := by
    intro mn hmn
    have hupper := covarianceIndexBox_upper (Finset.mem_filter.mp hmn).1
    exact ⟨covarianceCutoffPrimeSet_contains_index hupper.1,
      covarianceCutoffPrimeSet_contains_index hupper.2⟩
  have hcommon : ∀ p ∈ P, p ∣ g → ∀ mn ∈ T,
      mn.1.factorization p = 0 ∧ mn.2.factorization p = 0 := by
    intro p hpP hpg mn hmn
    letI : Fact p.Prime := ⟨hp p hpP⟩
    have hχ := (Finset.mem_filter.mp hmn).2
    exact covariance_common_twist_indices_zero hd₁.ne_zero hd₂.ne_zero hpg hχ.1 hχ.2
  rw [covariance_character_box_sum_eq]
  exact hbound q g hq hg hqg N (by exact_mod_cast hN) P hp hP3
    (covarianceCutoffPrimeSet_contains_q N q g)
    (covarianceCutoffPrimeSet_contains_g N q g) hPM T hT hTP hcommon

theorem covariance_index_complete_mass_log_exact (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    :
    ∃ C : ℝ, 0 < C ∧ ∀ (d₁ d₂ : ℕ), Squarefree d₁ → Squarefree d₂ →
      d₁.Coprime 6 → d₂.Coprime 6 → ∀ N : ℕ, 2 ≤ N →
      (∑ mn ∈ covarianceIndexBox N,
        |(jacobiSym (mn.1 : ℤ) d₁ : ℝ) * (jacobiSym (mn.2 : ℤ) d₂ : ℝ)| *
          (|covarianceIndexCompleteAverage mn.1 mn.2
            (covarianceTwistQuotient d₁ d₂) (d₁.gcd d₂)| /
              Real.sqrt ((mn.1 * mn.2 : ℕ) : ℝ))) ≤
        C * (∏ p ∈ (covarianceTwistQuotient d₁ d₂).primeFactors, 64 / (p : ℝ)) * Real.log N := by
  obtain ⟨C, hC, hbound⟩ := covariance_cutoff_complete_mass_log_exact hH hMertens
  refine ⟨C, hC, ?_⟩
  intro d₁ d₂ hd₁ hd₂ hd₁6 hd₂6 N hN
  have he : (∑ mn ∈ covarianceIndexBox N,
      |(jacobiSym (mn.1 : ℤ) d₁ : ℝ) * (jacobiSym (mn.2 : ℤ) d₂ : ℝ)| *
        (|covarianceIndexCompleteAverage mn.1 mn.2
          (covarianceTwistQuotient d₁ d₂) (d₁.gcd d₂)| /
            Real.sqrt ((mn.1 * mn.2 : ℕ) : ℝ))) =
      ∑ mn ∈ covarianceIndexBox N,
        |(jacobiSym (mn.1 : ℤ) d₁ : ℝ) * (jacobiSym (mn.2 : ℤ) d₂ : ℝ)| *
          (|covarianceCutoffActualAverage N d₁ d₂ mn.1 mn.2| /
            Real.sqrt ((mn.1 * mn.2 : ℕ) : ℝ)) := by
    apply Finset.sum_congr rfl
    intro mn hmn
    obtain ⟨hm, hn⟩ := covarianceIndexBox_pos hmn
    obtain ⟨hmN, hnN⟩ := covarianceIndexBox_upper hmn
    rw [covariance_cutoff_average_eq_index_average hd₁ hd₂ hd₁6 hd₂6 hm hn hmN hnN]
  rw [he]
  exact hbound d₁ d₂ hd₁ hd₂ hd₁6 hd₂6 N hN

#print axioms covariance_prime_majorant_product_log_exact
#print axioms covariance_complete_mass_log_exact
#print axioms covariance_cutoff_complete_mass_log_exact
#print axioms covariance_index_complete_mass_log_exact

end EllipticFirstMoment