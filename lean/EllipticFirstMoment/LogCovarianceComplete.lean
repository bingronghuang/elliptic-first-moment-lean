import EllipticFirstMoment.LogPrimeProduct
import EllipticFirstMoment.CovarianceCompletePolynomial

set_option autoImplicit false

/-! Sharp logarithmic complete covariance mass. All actual local factors,
CRT identifications, original index cutoffs, Jacobi restrictions and
common complex coefficients are retained. Only the standard Mertens
product is a new classical input. No covariance estimate is an input.
The smooth-box completion error is a separate obligation. -/

namespace EllipticFirstMoment

open Complex
open scoped BigOperators Classical ComplexConjugate

theorem covariance_prime_majorant_product_logarithmic (hMertens : ClassicalMertensProductInput) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q g : ℕ), Squarefree q →
      ∀ M : ℝ, 2 ≤ M →
      ∀ (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime), q.primeFactors ⊆ P →
      (∀ p ∈ P, ¬ p ∣ q → ¬ p ∣ g → (p : ℝ) ≤ M) →
      (∏ p ∈ P, covariancePrimeMassMajorant q g p) ≤
        C * (q : ℝ) ^ (η - 1) * Real.log M := by
  obtain ⟨Cq, hCq, hqbound⟩ := covariance_ramified_majorant_small_power hη
  obtain ⟨CM, hCM, hMbound⟩ := covariance_prime_product_logarithmic hMertens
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
    _ ≤ (Cq * (q : ℝ) ^ (η - 1)) * (CM * Real.log M) :=
      mul_le_mul (hqbound q hq) (hMbound M hM U hUprime hUM) hUnonneg
        (mul_nonneg hCq.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    _ = _ := by ring

theorem covariance_complete_mass_logarithmic (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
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
        Real.sqrt ((mn.1 * mn.2 : ℕ) : ℝ)) ≤ C * (q : ℝ) ^ (η - 1) * Real.log M := by
  obtain ⟨C, hC, hbound⟩ := covariance_prime_majorant_product_logarithmic hMertens hη
  refine ⟨65536 * C, by positivity, ?_⟩
  intro q g hq hg hqg M hM P hp hp3 hqP hgP hpM T hT hP hcommon
  calc
    _ ≤ 65536 * ∏ p ∈ P, covariancePrimeMassMajorant q g p :=
      covariance_complete_mass_le_finite_product hH hq hg hqg P hp hp3 hqP hgP T hT hP hcommon
    _ ≤ 65536 * (C * (q : ℝ) ^ (η - 1) * Real.log M) :=
      mul_le_mul_of_nonneg_left (hbound q g hq M hM P hp hqP hpM) (by norm_num)
    _ = _ := by ring

theorem covariance_cutoff_complete_mass_logarithmic (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d₁ d₂ : ℕ), Squarefree d₁ → Squarefree d₂ →
      d₁.Coprime 6 → d₂.Coprime 6 → ∀ N : ℕ, 2 ≤ N →
      (∑ mn ∈ covarianceIndexBox N,
        |(jacobiSym (mn.1 : ℤ) d₁ : ℝ) * (jacobiSym (mn.2 : ℤ) d₂ : ℝ)| *
          (|covarianceCutoffActualAverage N d₁ d₂ mn.1 mn.2| /
            Real.sqrt ((mn.1 * mn.2 : ℕ) : ℝ))) ≤
        C * (covarianceTwistQuotient d₁ d₂ : ℝ) ^ (η - 1) * Real.log N := by
  obtain ⟨C, hC, hbound⟩ := covariance_complete_mass_logarithmic hH hMertens hη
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

theorem covariance_index_complete_mass_logarithmic (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d₁ d₂ : ℕ), Squarefree d₁ → Squarefree d₂ →
      d₁.Coprime 6 → d₂.Coprime 6 → ∀ N : ℕ, 2 ≤ N →
      (∑ mn ∈ covarianceIndexBox N,
        |(jacobiSym (mn.1 : ℤ) d₁ : ℝ) * (jacobiSym (mn.2 : ℤ) d₂ : ℝ)| *
          (|covarianceIndexCompleteAverage mn.1 mn.2
            (covarianceTwistQuotient d₁ d₂) (d₁.gcd d₂)| /
              Real.sqrt ((mn.1 * mn.2 : ℕ) : ℝ))) ≤
        C * (covarianceTwistQuotient d₁ d₂ : ℝ) ^ (η - 1) * Real.log N := by
  obtain ⟨C, hC, hbound⟩ := covariance_cutoff_complete_mass_logarithmic hH hMertens hη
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

theorem covarianceCompletePolynomial_logarithmic (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    {η : ℝ} (hη : 0 < η) (hηhalf : η < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B N : ℕ), 2 ≤ N → ∀ D : Finset ℕ,
      D ⊆ Finset.Icc 1 B → (∀ d ∈ D, Squarefree d ∧ d.Coprime 6) →
      ∀ β b : ℕ → ℂ, (∀ n ∈ Finset.Icc 1 N, ‖β n‖ ≤ 1) →
      (∀ d ∈ D, ‖b d‖ ≤ 1) →
      ‖covarianceCompletePolynomial D N β b‖ ≤ C * (B : ℝ) * Real.log N := by
  obtain ⟨Cm, hCm, hmass⟩ := covariance_index_complete_mass_logarithmic hH hMertens hη
  obtain ⟨Ct, hCt, htwist⟩ := covariance_twist_sum_uniform hη hηhalf
  refine ⟨Cm * Ct, mul_pos hCm hCt, ?_⟩
  intro B N hN D hDB hD β b hβ hb
  have hpair (d₁ : ℕ) (hd₁ : d₁ ∈ D) (d₂ : ℕ) (hd₂ : d₂ ∈ D) :
      ‖∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        covarianceComplexPairWeight β b d₁ d₂ m n *
          (covarianceIndexCompleteAverage m n (covarianceTwistQuotient d₁ d₂) (d₁.gcd d₂) : ℂ)‖ ≤
        Cm * (covarianceTwistQuotient d₁ d₂ : ℝ) ^ (-1 + η) * Real.log N := by
    have h := hmass d₁ d₂ (hD d₁ hd₁).1 (hD d₂ hd₂).1
      (hD d₁ hd₁).2 (hD d₂ hd₂).2 N hN
    rw [show η - 1 = -1 + η by ring] at h
    exact (covarianceCompletePolynomial_pair_norm_le D N β b hβ (hb d₁ hd₁) (hb d₂ hd₂)).trans h
  have hsum := (covariance_twist_subfamily_sum_le (η := η) D B hDB).trans (htwist B)
  unfold covarianceCompletePolynomial
  calc
    _ ≤ ∑ d₁ ∈ D, ∑ d₂ ∈ D,
        Cm * (covarianceTwistQuotient d₁ d₂ : ℝ) ^ (-1 + η) * Real.log N := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro d₁ hd₁
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun d₂ hd₂ => hpair d₁ hd₁ d₂ hd₂))
    _ = (Cm * Real.log N) *
        (∑ d₁ ∈ D, ∑ d₂ ∈ D, (covarianceTwistQuotient d₁ d₂ : ℝ) ^ (-1 + η)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d₁ hd₁
      apply Finset.sum_congr rfl
      intro d₂ hd₂
      ring
    _ ≤ (Cm * Real.log N) * (Ct * (B : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg hCm.le (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))))
    _ = _ := by ring

theorem covarianceCompletePolynomial_phase_logarithmic (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    {η : ℝ} (hη : 0 < η) (hηhalf : η < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B N : ℕ), 2 ≤ N → ∀ D : Finset ℕ,
      D ⊆ Finset.Icc 1 B → (∀ d ∈ D, Squarefree d ∧ d.Coprime 6) →
      ∀ α b : ℕ → ℂ, (∀ n ∈ Finset.Icc 1 N, ‖α n‖ ≤ 1) →
      (∀ d ∈ D, ‖b d‖ ≤ 1) → ∀ t : ℝ,
      ‖covarianceCompletePolynomial D N (covariancePhaseCoefficient α t) b‖ ≤
        C * (B : ℝ) * Real.log N := by
  obtain ⟨C, hC, hbound⟩ := covarianceCompletePolynomial_logarithmic hH hMertens hη hηhalf
  refine ⟨C, hC, ?_⟩
  intro B N hN D hDB hD α b hα hb t
  apply hbound B N hN D hDB hD (covariancePhaseCoefficient α t) b _ hb
  intro n hn
  exact covariancePhaseCoefficient_norm_le t (Finset.mem_Icc.mp hn).1 (hα n hn)

/-- The same estimate is stated directly for the mean of the original
nonnegative polynomial square over any common period containing its
actual support. Its constant remains uniform in t and both coefficients. -/
theorem covariancePolynomial_complete_mean_logarithmic (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    {η : ℝ} (hη : 0 < η) (hηhalf : η < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B N : ℕ), 2 ≤ N → ∀ D : Finset ℕ,
      D ⊆ Finset.Icc 1 B → (∀ d ∈ D, Squarefree d ∧ d.Coprime 6) →
      ∀ α b : ℕ → ℂ, (∀ n ∈ Finset.Icc 1 N, ‖α n‖ ≤ 1) →
      (∀ d ∈ D, ‖b d‖ ≤ 1) → ∀ t : ℝ,
      ∀ (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime), (∀ p ∈ P, 3 < p) →
      (∀ d ∈ D, d.primeFactors ⊆ P) →
      (∀ n ∈ Finset.Icc 1 N, ∀ p ∈ n.primeFactors, 3 < p → p ∈ P) →
      covarianceRealPeriodMean P hp
        (fun a c => ‖covariancePolynomial D N (covariancePhaseCoefficient α t) b a c‖ ^ 2) ≤
          C * (B : ℝ) * Real.log N := by
  obtain ⟨C, hC, hbound⟩ := covarianceCompletePolynomial_phase_logarithmic hH hMertens hη hηhalf
  refine ⟨C, hC, ?_⟩
  intro B N hN D hDB hD α b hα hb t P hp hp3 hDP hNP
  have h := hbound B N hN D hDB hD α b hα hb t
  have he := covariancePolynomial_complete_average_eq D N (fun d hd => (hD d hd).1)
    (covariancePhaseCoefficient α t) b P hp hp3 hDP hNP
  rw [← he, covarianceComplexPeriodMean_ofReal, Complex.norm_real, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

#print axioms covariance_prime_majorant_product_logarithmic
#print axioms covariance_complete_mass_logarithmic
#print axioms covariance_cutoff_complete_mass_logarithmic
#print axioms covariance_index_complete_mass_logarithmic
#print axioms covarianceCompletePolynomial_logarithmic
#print axioms covarianceCompletePolynomial_phase_logarithmic
#print axioms covariancePolynomial_complete_mean_logarithmic

end EllipticFirstMoment