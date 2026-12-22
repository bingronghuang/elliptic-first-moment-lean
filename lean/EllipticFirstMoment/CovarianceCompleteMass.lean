import EllipticFirstMoment.CovarianceCentralAllocation
import EllipticFirstMoment.CovarianceEulerProduct

set_option autoImplicit false

/-! The complete covariance mass on actual integer indices is bounded
by the actual small-prime block and the three high-prime local cases.
Only the classical Hasse bound is an analytic input. Common twist primes
are restricted to the zero exponent pair by the actual index characters;
this is not inferred from nonvanishing of a complete model average.
Development draft awaiting coordinated compilation. -/

namespace EllipticFirstMoment

open scoped BigOperators Classical

noncomputable def covariancePrimeMassMajorant (q g p : ℕ) : ℝ :=
  if p ∣ q then 64 / (p : ℝ)
  else if p ∣ g then 1
  else 1 + 1 / (p : ℝ) + 256 / (p : ℝ) ^ 2

theorem covariancePrimeMassMajorant_nonneg (q g p : ℕ) :
    0 ≤ covariancePrimeMassMajorant q g p := by
  unfold covariancePrimeMassMajorant
  split_ifs <;> positivity

theorem covariance_actual_prime_mass_le (hH : PrimeCubicHasseInput)
    {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) {q g : ℕ} (hqg : q.Coprime g)
    (E : Finset (ℕ × ℕ)) (hcommon : p ∣ g → ∀ e ∈ E, e = (0, 0)) :
    (∑ e ∈ E, |covarianceActualPrimeAverage p q g e| /
      (Real.sqrt p) ^ (e.1 + e.2)) ≤ covariancePrimeMassMajorant q g p := by
  by_cases hq : p ∣ q
  · have hg : ¬ p ∣ g := by
      intro hd
      have hdiv := Nat.dvd_gcd hq hd
      rw [hqg.gcd_eq_one] at hdiv
      exact (Fact.out : p.Prime).ne_one (Nat.dvd_one.mp hdiv)
    simp only [covariancePrimeMassMajorant, if_pos hq]
    simp_rw [covarianceActualPrimeAverage_ramified q g _ hq hg]
    exact covarianceLocalMass_ramified_le hH (Fact.out : p.Prime) hp3 E
  · by_cases hg : p ∣ g
    · have hE : E ⊆ {(0, 0)} := by
        intro e he
        exact Finset.mem_singleton.mpr (hcommon hg e he)
      simp only [covariancePrimeMassMajorant, if_neg hq, if_pos hg]
      calc
        _ ≤ ∑ e ∈ ({(0, 0)} : Finset (ℕ × ℕ)),
            |covarianceActualPrimeAverage p q g e| / (Real.sqrt p) ^ (e.1 + e.2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hE (fun e _ _ => by positivity)
        _ = covarianceActualPrimeAverage p q g (0, 0) := by
          simp only [Finset.sum_singleton, Nat.zero_add, pow_zero, div_one,
            abs_of_nonneg (covarianceActualPrimeAverage_common_zero_zero_nonneg q g hq hg)]
        _ ≤ 1 := covarianceActualPrimeAverage_common_zero_zero_le_one q g hq hg
    · simp only [covariancePrimeMassMajorant, if_neg hq, if_neg hg]
      simp_rw [covarianceActualPrimeAverage_unramified q g _ hq hg]
      exact covarianceLocalMass_unramified_le hH (Fact.out : p.Prime) hp3 E

/-- This is a bound for the actual finite m,n sum, with the original
cutoffs retained. The local exponent sets on the proof side are its own
images, and are not postulated independent ranges. -/
theorem covariance_complete_mass_le_finite_product (hH : PrimeCubicHasseInput)
    {q g : ℕ} (hq : Squarefree q) (hg : Squarefree g) (hqg : q.Coprime g)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (hp3 : ∀ p ∈ P, 3 < p)
    (hqP : q.primeFactors ⊆ P) (hgP : g.primeFactors ⊆ P)
    (T : Finset (ℕ × ℕ)) (hT : ∀ mn ∈ T, mn.1 ≠ 0 ∧ mn.2 ≠ 0)
    (hP : ∀ mn ∈ T,
      (∀ p ∈ mn.1.primeFactors, 3 < p → p ∈ P) ∧
      (∀ p ∈ mn.2.primeFactors, 3 < p → p ∈ P))
    (hcommon : ∀ p ∈ P, p ∣ g → ∀ mn ∈ T,
      mn.1.factorization p = 0 ∧ mn.2.factorization p = 0) :
    (∑ mn ∈ T, |covarianceActualCompleteAverage P hp mn.1 mn.2 q g| /
      Real.sqrt ((mn.1 * mn.2 : ℕ) : ℝ)) ≤
        65536 * ∏ p ∈ P, covariancePrimeMassMajorant q g p := by
  let F (i : Option ↥P) : ℝ :=
    ∑ e ∈ T.image (fun mn => covarianceExponentVector P mn i),
      |covarianceExponentLocalAverage P hp q g i e| / covarianceExponentDenominator P i e
  have hF (i : Option ↥P) : 0 ≤ F i := by
    apply Finset.sum_nonneg
    intro e he
    exact div_nonneg (abs_nonneg _) (covarianceExponentDenominator_pos P hp i e).le
  have hsmall : F none ≤ 65536 := by
    calc
      F none = ∑ e ∈ T.image (fun mn =>
          ((mn.1.factorization 2, mn.2.factorization 2),
            (mn.1.factorization 3, mn.2.factorization 3))),
        |(∑ a : ZMod covarianceSmallModulus, ∑ b : ZMod covarianceSmallModulus,
          covarianceSmallResiduePair e.1 e.2 a b) / (covarianceSmallModulus : ℝ) ^ 2| /
            covarianceSmallCentralDenominator e := by
        dsimp only [F, covarianceExponentType, covarianceExponentLocalAverage,
          covarianceExponentDenominator]
        apply Finset.sum_congr
        · ext e
          simp only [covarianceExponentType, Finset.mem_image, covarianceExponentVector]
          exact @Finset.mem_image _ _ (fun a b => Classical.propDecidable (a = b)) _ _ _
        · intro e he
          rfl
      _ ≤ 65536 := covariance_small_complete_four_index_mass_le _
  have hlarge (p : ↥P) : F (some p) ≤ covariancePrimeMassMajorant q g p.val := by
    letI : Fact p.val.Prime := ⟨hp p.val p.property⟩
    have hcommon' : p.val ∣ g →
        ∀ e ∈ T.image (fun mn =>
          (mn.1.factorization p.val, mn.2.factorization p.val)), e = (0, 0) := by
      intro hpg e he
      obtain ⟨mn, hmn, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hm, hn⟩ := hcommon p.val p.property hpg mn hmn
      exact Prod.ext hm hn
    calc
      F (some p) = ∑ e ∈ T.image (fun mn =>
          (mn.1.factorization p.val, mn.2.factorization p.val)),
        |covarianceActualPrimeAverage p.val q g e| /
          (Real.sqrt p.val) ^ (e.1 + e.2) := by
        dsimp only [F, covarianceExponentType, covarianceExponentLocalAverage,
          covarianceExponentDenominator]
        apply Finset.sum_congr
        · ext e
          simp only [covarianceExponentType, Finset.mem_image, covarianceExponentVector]
          exact @Finset.mem_image _ _ (fun a b => Classical.propDecidable (a = b)) _ _ _
        · intro e he
          rfl
      _ ≤ covariancePrimeMassMajorant q g p.val :=
        covariance_actual_prime_mass_le hH (hp3 p.val p.property) hqg _ hcommon'
  have hmain := covariance_complete_central_allocation_le hq hg P hp hp3 hqP hgP T hT hP
  change (∑ mn ∈ T, |covarianceActualCompleteAverage P hp mn.1 mn.2 q g| /
    Real.sqrt ((mn.1 * mn.2 : ℕ) : ℝ)) ≤ ∏ i : Option ↥P, F i at hmain
  rw [Fintype.prod_option] at hmain
  calc
    _ ≤ F none * ∏ p : ↥P, F (some p) := hmain
    _ ≤ 65536 * ∏ p : ↥P, covariancePrimeMassMajorant q g p.val :=
      mul_le_mul hsmall
        (Finset.prod_le_prod₀ (fun p _ => hF (some p)) (fun p _ => hlarge p))
        (Finset.prod_nonneg (fun p _ => hF (some p))) (by norm_num)
    _ = _ := by rw [Finset.prod_coe_sort]

/-- The common-prime restriction in the preceding theorem follows from
the two actual Jacobi coefficients. No local-exponent vanishing assumption
is required for this specialization. -/
theorem covariance_twisted_complete_mass_le_finite_product (hH : PrimeCubicHasseInput)
    {d₁ d₂ : ℕ} (hd₁ : Squarefree d₁) (hd₂ : Squarefree d₂)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (hp3 : ∀ p ∈ P, 3 < p)
    (hqP : (covarianceTwistQuotient d₁ d₂).primeFactors ⊆ P)
    (hgP : (d₁.gcd d₂).primeFactors ⊆ P)
    (T : Finset (ℕ × ℕ)) (hT : ∀ mn ∈ T, mn.1 ≠ 0 ∧ mn.2 ≠ 0)
    (hP : ∀ mn ∈ T,
      (∀ p ∈ mn.1.primeFactors, 3 < p → p ∈ P) ∧
      (∀ p ∈ mn.2.primeFactors, 3 < p → p ∈ P))
    (hχ : ∀ mn ∈ T, jacobiSym (mn.1 : ℤ) d₁ ≠ 0 ∧ jacobiSym (mn.2 : ℤ) d₂ ≠ 0) :
    (∑ mn ∈ T,
      |covarianceActualCompleteAverage P hp mn.1 mn.2 (covarianceTwistQuotient d₁ d₂)
        (d₁.gcd d₂)| / Real.sqrt ((mn.1 * mn.2 : ℕ) : ℝ)) ≤
          65536 * ∏ p ∈ P, covariancePrimeMassMajorant (covarianceTwistQuotient d₁ d₂)
            (d₁.gcd d₂) p := by
  apply covariance_complete_mass_le_finite_product hH
    (covarianceTwistQuotient_squarefree hd₁ hd₂)
    (hd₁.squarefree_of_dvd (Nat.gcd_dvd_left d₁ d₂))
    (covarianceTwistQuotient_coprime_gcd hd₁ hd₂) P hp hp3 hqP hgP T hT hP
  intro p hpP hpg mn hmn
  letI : Fact p.Prime := ⟨hp p hpP⟩
  exact covariance_common_twist_indices_zero hd₁.ne_zero hd₂.ne_zero hpg
    (hχ mn hmn).1 (hχ mn hmn).2

#print axioms covariancePrimeMassMajorant
#print axioms covariancePrimeMassMajorant_nonneg
#print axioms covariance_actual_prime_mass_le
#print axioms covariance_complete_mass_le_finite_product
#print axioms covariance_twisted_complete_mass_le_finite_product

end EllipticFirstMoment
