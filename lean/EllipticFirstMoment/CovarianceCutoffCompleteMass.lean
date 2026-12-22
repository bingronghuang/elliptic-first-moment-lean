import EllipticFirstMoment.CovarianceCutoffSupport

set_option autoImplicit false

/-! The complete part of cov:complete-main for the actual truncated
coefficient indices and both Jacobi factors. The fixed residue modulus
is constructed from the cutoff and the two twists. No factorization,
support, injectivity or local exponent restrictions are supplied by the
caller. The completion error remains a separate proof obligation.
Development draft awaiting coordinated compilation. -/

namespace EllipticFirstMoment

open scoped BigOperators Classical

noncomputable def covarianceCutoffActualAverage (N d₁ d₂ m n : ℕ) : ℝ :=
  covarianceActualCompleteAverage
    (covarianceCutoffPrimeSet N (covarianceTwistQuotient d₁ d₂) (d₁.gcd d₂))
    (covarianceCutoffPrimeSet_prime N (covarianceTwistQuotient d₁ d₂) (d₁.gcd d₂))
    m n (covarianceTwistQuotient d₁ d₂) (d₁.gcd d₂)

/-- The constants are uniform in the cutoff and both squarefree twists.
The complete model average is evaluated on actual residue classes of
the explicit cutoff modulus, and the two index cutoffs are unchanged. -/
theorem covariance_cutoff_complete_mass_small_power (hH : PrimeCubicHasseInput)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d₁ d₂ : ℕ), Squarefree d₁ → Squarefree d₂ →
      d₁.Coprime 6 → d₂.Coprime 6 → ∀ N : ℕ, 2 ≤ N →
      (∑ mn ∈ covarianceIndexBox N,
        |(jacobiSym (mn.1 : ℤ) d₁ : ℝ) * (jacobiSym (mn.2 : ℤ) d₂ : ℝ)| *
          (|covarianceCutoffActualAverage N d₁ d₂ mn.1 mn.2| /
            Real.sqrt ((mn.1 * mn.2 : ℕ) : ℝ))) ≤
        C * (covarianceTwistQuotient d₁ d₂ : ℝ) ^ (η - 1) * (N : ℝ) ^ η := by
  obtain ⟨C, hC, hbound⟩ := covariance_complete_mass_small_power hH hη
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

#print axioms covarianceCutoffActualAverage
#print axioms covariance_cutoff_complete_mass_small_power

end EllipticFirstMoment
