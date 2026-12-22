import EllipticFirstMoment.CovarianceAverageModulus
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic

set_option autoImplicit false

/-! Exact polynomial expansion and the complete part of the covariance
estimate. Both complex coefficient families and the actual n^(-it) phase
are retained. Complete residue averaging is performed on the original
polynomial square and identified with the per-index coefficient means.
The resulting estimate has no covariance-bound assumption. It does not
estimate the error in completing a smooth model box. Draft pending build. -/

namespace EllipticFirstMoment

open Complex
open scoped BigOperators Classical ComplexConjugate

noncomputable def covariancePolynomial (D : Finset ℕ) (N : ℕ)
    (β b : ℕ → ℂ) (a c : ℤ) : ℂ :=
  ∑ d ∈ D, ∑ n ∈ Finset.Icc 1 N,
    b d * ((jacobiSym (-16 * (4 * a ^ 3 + 27 * c ^ 2)) d : ℝ) : ℂ) *
      β n * (formalCoefficient0 a c n : ℂ) * ((jacobiSym (n : ℤ) d : ℝ) : ℂ) /
        (Real.sqrt n : ℂ)

noncomputable def covariancePhaseCoefficient (α : ℕ → ℂ) (t : ℝ) (n : ℕ) : ℂ :=
  α n * (n : ℂ) ^ (-((t : ℂ) * Complex.I))

theorem covariancePhaseCoefficient_norm_le {α : ℕ → ℂ} (t : ℝ) {n : ℕ}
    (hn : 0 < n) (hα : ‖α n‖ ≤ 1) : ‖covariancePhaseCoefficient α t n‖ ≤ 1 := by
  have hphase : ‖(n : ℂ) ^ (-((t : ℂ) * Complex.I))‖ = 1 := by
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn)
      (-((t : ℂ) * Complex.I))
  simpa only [covariancePhaseCoefficient, norm_mul, hphase, mul_one] using hα

noncomputable def covarianceComplexPairWeight (β b : ℕ → ℂ)
    (d₁ d₂ m n : ℕ) : ℂ :=
  (b d₁ * conj (b d₂)) * (β m * conj (β n)) *
    (((jacobiSym (m : ℤ) d₁ : ℝ) * (jacobiSym (n : ℤ) d₂ : ℝ) : ℝ) : ℂ) /
      (Real.sqrt ((m * n : ℕ) : ℝ) : ℂ)

noncomputable def covarianceModelPairFactor (a c : ℤ) (m n q g : ℕ) : ℝ :=
  (formalCoefficient0 a c m * formalCoefficient0 a c n) *
    ((jacobiSym (-16 * (4 * a ^ 3 + 27 * c ^ 2)) q : ℝ) *
      (if (-16 * (4 * a ^ 3 + 27 * c ^ 2)).gcd g = 1 then 1 else 0))

theorem covariancePolynomial_norm_sq_expansion (D : Finset ℕ) (N : ℕ)
    (hD : ∀ d ∈ D, 0 < d) (β b : ℕ → ℂ) (a c : ℤ) :
    ((‖covariancePolynomial D N β b a c‖ ^ 2 : ℝ) : ℂ) =
      ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        covarianceComplexPairWeight β b d₁ d₂ m n *
          (covarianceModelPairFactor a c m n
            (covarianceTwistQuotient d₁ d₂) (d₁.gcd d₂) : ℂ) := by
  calc
    _ = covariancePolynomial D N β b a c * conj (covariancePolynomial D N β b a c) := by
      simpa only [Complex.ofReal_pow] using
        (Complex.mul_conj' (covariancePolynomial D N β b a c)).symm
    _ = _ := by
      simp only [covariancePolynomial, map_sum]
      rw [Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro d₁ hd₁
      apply Finset.sum_congr rfl
      intro d₂ hd₂
      rw [Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      apply Finset.sum_congr rfl
      intro n hn
      have hχ : (jacobiSym (-16 * (4 * a ^ 3 + 27 * c ^ 2)) d₁ : ℝ) *
          (jacobiSym (-16 * (4 * a ^ 3 + 27 * c ^ 2)) d₂ : ℝ) =
            (jacobiSym (-16 * (4 * a ^ 3 + 27 * c ^ 2))
              (covarianceTwistQuotient d₁ d₂) : ℝ) *
              (if (-16 * (4 * a ^ 3 + 27 * c ^ 2)).gcd (d₁.gcd d₂) = 1 then 1 else 0) := by
        have hpair := covariance_jacobi_pair
          (-16 * (4 * a ^ (3 : ℕ) + 27 * c ^ (2 : ℕ))) (hD d₁ hd₁) (hD d₂ hd₂)
        exact_mod_cast hpair
      have hχC := congrArg (fun x : ℝ => (x : ℂ)) hχ
      simp only [Complex.ofReal_mul] at hχC
      simp only [map_div₀, map_mul, Complex.conj_ofReal,
        covarianceComplexPairWeight, covarianceModelPairFactor,
        Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m), Complex.ofReal_mul]
      calc
        _ = ((b d₁ * conj (b d₂)) * (β m * conj (β n)) *
            (((jacobiSym (m : ℤ) d₁ : ℝ) : ℂ) * ((jacobiSym (n : ℤ) d₂ : ℝ) : ℂ)) /
              ((Real.sqrt m : ℂ) * (Real.sqrt n : ℂ))) *
            ((formalCoefficient0 a c m : ℂ) * (formalCoefficient0 a c n : ℂ)) *
            (((jacobiSym (-16 * (4 * a ^ 3 + 27 * c ^ 2)) d₁ : ℝ) : ℂ) *
              ((jacobiSym (-16 * (4 * a ^ 3 + 27 * c ^ 2)) d₂ : ℝ) : ℂ)) := by
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
        _ = _ := by
          rw [hχC]
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring

noncomputable def covarianceComplexPeriodMean (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime) (F : ℤ → ℤ → ℂ) : ℂ := by
  letI : NeZero (∏ i : Option ↥P, covarianceCRTModulus P i) :=
    ⟨covarianceCRTProduct_ne_zero P hp⟩
  exact (∑ a : ZMod (∏ i : Option ↥P, covarianceCRTModulus P i),
    ∑ c : ZMod (∏ i : Option ↥P, covarianceCRTModulus P i), F a.val c.val) /
      ((((∏ i : Option ↥P, covarianceCRTModulus P i : ℕ) : ℝ) ^ 2) : ℂ)

noncomputable def covarianceRealPeriodMean (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime) (F : ℤ → ℤ → ℝ) : ℝ := by
  letI : NeZero (∏ i : Option ↥P, covarianceCRTModulus P i) :=
    ⟨covarianceCRTProduct_ne_zero P hp⟩
  exact (∑ a : ZMod (∏ i : Option ↥P, covarianceCRTModulus P i),
    ∑ c : ZMod (∏ i : Option ↥P, covarianceCRTModulus P i), F a.val c.val) /
      ((∏ i : Option ↥P, covarianceCRTModulus P i : ℕ) : ℝ) ^ 2

theorem covarianceComplexPeriodMean_ofReal (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime) (F : ℤ → ℤ → ℝ) :
    covarianceComplexPeriodMean P hp (fun a c => (F a c : ℂ)) =
      (covarianceRealPeriodMean P hp F : ℂ) := by
  simp only [covarianceComplexPeriodMean, covarianceRealPeriodMean,
    Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_pow]

theorem covarianceComplexPeriodMean_zero (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime) : covarianceComplexPeriodMean P hp (fun _ _ => 0) = 0 := by
  simp [covarianceComplexPeriodMean]

theorem covarianceComplexPeriodMean_add (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime) (F G : ℤ → ℤ → ℂ) :
    covarianceComplexPeriodMean P hp (fun a c => F a c + G a c) =
      covarianceComplexPeriodMean P hp F + covarianceComplexPeriodMean P hp G := by
  simp only [covarianceComplexPeriodMean, Finset.sum_add_distrib, add_div]

theorem covarianceComplexPeriodMean_const_mul (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime) (z : ℂ) (F : ℤ → ℤ → ℂ) :
    covarianceComplexPeriodMean P hp (fun a c => z * F a c) =
      z * covarianceComplexPeriodMean P hp F := by
  unfold covarianceComplexPeriodMean
  simp_rw [← Finset.mul_sum]
  ring

theorem covarianceComplexPeriodMean_sum {ι : Type*} (S : Finset ι)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (F : ι → ℤ → ℤ → ℂ) :
    covarianceComplexPeriodMean P hp (fun a c => ∑ i ∈ S, F i a c) =
      ∑ i ∈ S, covarianceComplexPeriodMean P hp (F i) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, covarianceComplexPeriodMean_zero]
  | @insert i S hi ih =>
      simp only [Finset.sum_insert hi, covarianceComplexPeriodMean_add, ih]

theorem covarianceComplexPeriodMean_model_factor (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime) (m n q g : ℕ) :
    covarianceComplexPeriodMean P hp (fun a c => (covarianceModelPairFactor a c m n q g : ℂ)) =
      (covarianceActualCompleteAverage P hp m n q g : ℂ) := by
  rw [covarianceComplexPeriodMean_ofReal]
  rfl

theorem covariance_twist_pair_prime_support {D : Finset ℕ} {P : Finset ℕ}
    (hD : ∀ d ∈ D, Squarefree d) (hDP : ∀ d ∈ D, d.primeFactors ⊆ P)
    {d₁ d₂ : ℕ} (hd₁ : d₁ ∈ D) (hd₂ : d₂ ∈ D) :
    (covarianceTwistQuotient d₁ d₂).primeFactors ⊆ P ∧ (d₁.gcd d₂).primeFactors ⊆ P := by
  constructor
  · intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdiv := (covariance_prime_dvd_quotient_iff (hD d₁ hd₁) (hD d₂ hd₂) hprime).mp
      (Nat.dvd_of_mem_primeFactors hp)
    rcases hdiv with h₁ | h₂
    · exact hDP d₁ hd₁ (Nat.mem_primeFactors.mpr ⟨hprime, h₁.1, (hD d₁ hd₁).ne_zero⟩)
    · exact hDP d₂ hd₂ (Nat.mem_primeFactors.mpr ⟨hprime, h₂.1, (hD d₂ hd₂).ne_zero⟩)
  · intro p hp
    exact hDP d₁ hd₁ (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      (Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_left d₁ d₂), (hD d₁ hd₁).ne_zero⟩)

noncomputable def covarianceCompletePolynomial (D : Finset ℕ) (N : ℕ)
    (β b : ℕ → ℂ) : ℂ :=
  ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
    covarianceComplexPairWeight β b d₁ d₂ m n *
      (covarianceIndexCompleteAverage m n (covarianceTwistQuotient d₁ d₂) (d₁.gcd d₂) : ℂ)

/-- The support assumptions only choose a legitimate common period.
No estimate or equality of averages is supplied as a premise. -/
theorem covariancePolynomial_complete_average_eq (D : Finset ℕ) (N : ℕ)
    (hD : ∀ d ∈ D, Squarefree d) (β b : ℕ → ℂ)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (hp3 : ∀ p ∈ P, 3 < p)
    (hDP : ∀ d ∈ D, d.primeFactors ⊆ P)
    (hNP : ∀ n ∈ Finset.Icc 1 N, ∀ p ∈ n.primeFactors, 3 < p → p ∈ P) :
    covarianceComplexPeriodMean P hp
      (fun a c => ((‖covariancePolynomial D N β b a c‖ ^ 2 : ℝ) : ℂ)) =
        covarianceCompletePolynomial D N β b := by
  have hpos : ∀ d ∈ D, 0 < d := fun d hd => Nat.pos_of_ne_zero (hD d hd).ne_zero
  simp_rw [covariancePolynomial_norm_sq_expansion D N hpos,
    covarianceComplexPeriodMean_sum, covarianceComplexPeriodMean_const_mul,
    covarianceComplexPeriodMean_model_factor]
  unfold covarianceCompletePolynomial
  apply Finset.sum_congr rfl
  intro d₁ hd₁
  apply Finset.sum_congr rfl
  intro d₂ hd₂
  obtain ⟨hqP, hgP⟩ := covariance_twist_pair_prime_support hD hDP hd₁ hd₂
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
  have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  rw [covariance_actual_complete_average_eq_index_average hm0 hn0
    (covarianceTwistQuotient_squarefree (hD d₁ hd₁) (hD d₂ hd₂))
    ((hD d₁ hd₁).squarefree_of_dvd (Nat.gcd_dvd_left d₁ d₂))
    P hp hp3 (hNP m hm) (hNP n hn) hqP hgP]

theorem covarianceComplexPairWeight_norm_le {β b : ℕ → ℂ} {d₁ d₂ m n : ℕ}
    (hb₁ : ‖b d₁‖ ≤ 1) (hb₂ : ‖b d₂‖ ≤ 1)
    (hβm : ‖β m‖ ≤ 1) (hβn : ‖β n‖ ≤ 1) :
    ‖covarianceComplexPairWeight β b d₁ d₂ m n‖ ≤
      |(jacobiSym (m : ℤ) d₁ : ℝ) * (jacobiSym (n : ℤ) d₂ : ℝ)| /
        Real.sqrt ((m * n : ℕ) : ℝ) := by
  have hb : ‖b d₁‖ * ‖b d₂‖ ≤ 1 := by
    simpa only [one_mul] using mul_le_mul hb₁ hb₂ (norm_nonneg _) zero_le_one
  have hβ : ‖β m‖ * ‖β n‖ ≤ 1 := by
    simpa only [one_mul] using mul_le_mul hβm hβn (norm_nonneg _) zero_le_one
  have hcoeff : (‖b d₁‖ * ‖b d₂‖) * (‖β m‖ * ‖β n‖) ≤ 1 := by
    simpa only [one_mul] using mul_le_mul hb hβ (by positivity) zero_le_one
  simp only [covarianceComplexPairWeight, norm_div, norm_mul, Complex.norm_conj,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [← abs_mul]
  exact (mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)).trans_eq (one_mul _)

theorem covarianceCompletePolynomial_pair_norm_le (D : Finset ℕ) (N : ℕ)
    (β b : ℕ → ℂ) (hβ : ∀ n ∈ Finset.Icc 1 N, ‖β n‖ ≤ 1)
    {d₁ d₂ : ℕ} (hb₁ : ‖b d₁‖ ≤ 1) (hb₂ : ‖b d₂‖ ≤ 1) :
    ‖∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
      covarianceComplexPairWeight β b d₁ d₂ m n *
        (covarianceIndexCompleteAverage m n (covarianceTwistQuotient d₁ d₂) (d₁.gcd d₂) : ℂ)‖ ≤
      ∑ mn ∈ covarianceIndexBox N,
        |(jacobiSym (mn.1 : ℤ) d₁ : ℝ) * (jacobiSym (mn.2 : ℤ) d₂ : ℝ)| *
          (|covarianceIndexCompleteAverage mn.1 mn.2
            (covarianceTwistQuotient d₁ d₂) (d₁.gcd d₂)| /
              Real.sqrt ((mn.1 * mn.2 : ℕ) : ℝ)) := by
  simp only [covarianceIndexBox, Finset.product_eq_sprod, Finset.sum_product]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro m hm
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro n hn
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ (|(jacobiSym (m : ℤ) d₁ : ℝ) * (jacobiSym (n : ℤ) d₂ : ℝ)| /
          Real.sqrt ((m * n : ℕ) : ℝ)) *
        |covarianceIndexCompleteAverage m n (covarianceTwistQuotient d₁ d₂) (d₁.gcd d₂)| :=
      mul_le_mul_of_nonneg_right (covarianceComplexPairWeight_norm_le hb₁ hb₂ (hβ m hm) (hβ n hn))
        (abs_nonneg _)
    _ = _ := by ring

theorem covariance_twist_subfamily_sum_le {η : ℝ} (D : Finset ℕ) (B : ℕ)
    (hD : D ⊆ Finset.Icc 1 B) :
    (∑ d₁ ∈ D, ∑ d₂ ∈ D, (covarianceTwistQuotient d₁ d₂ : ℝ) ^ (-1 + η)) ≤
      ∑ d₁ ∈ Finset.Icc 1 B, ∑ d₂ ∈ Finset.Icc 1 B,
        (covarianceTwistQuotient d₁ d₂ : ℝ) ^ (-1 + η) := by
  calc
    _ ≤ ∑ d₁ ∈ D, ∑ d₂ ∈ Finset.Icc 1 B,
        (covarianceTwistQuotient d₁ d₂ : ℝ) ^ (-1 + η) := by
      apply Finset.sum_le_sum
      intro d₁ hd₁
      exact Finset.sum_le_sum_of_subset_of_nonneg hD (fun d₂ _ _ => by positivity)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hD
      (fun d₁ _ _ => Finset.sum_nonneg (fun d₂ _ => by positivity))

/-- The complete contribution is linear in the twist cutoff. The
constant is chosen before the family, both coefficient sequences and N.
No error term for a smooth model box is included in this theorem. -/
theorem covarianceCompletePolynomial_uniform (hH : PrimeCubicHasseInput)
    {η : ℝ} (hη : 0 < η) (hηhalf : η < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B N : ℕ), 2 ≤ N → ∀ D : Finset ℕ,
      D ⊆ Finset.Icc 1 B → (∀ d ∈ D, Squarefree d ∧ d.Coprime 6) →
      ∀ β b : ℕ → ℂ, (∀ n ∈ Finset.Icc 1 N, ‖β n‖ ≤ 1) →
      (∀ d ∈ D, ‖b d‖ ≤ 1) →
      ‖covarianceCompletePolynomial D N β b‖ ≤ C * (B : ℝ) * (N : ℝ) ^ η := by
  obtain ⟨Cm, hCm, hmass⟩ := covariance_index_complete_mass_small_power hH hη
  obtain ⟨Ct, hCt, htwist⟩ := covariance_twist_sum_uniform hη hηhalf
  refine ⟨Cm * Ct, mul_pos hCm hCt, ?_⟩
  intro B N hN D hDB hD β b hβ hb
  have hpair (d₁ : ℕ) (hd₁ : d₁ ∈ D) (d₂ : ℕ) (hd₂ : d₂ ∈ D) :
      ‖∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        covarianceComplexPairWeight β b d₁ d₂ m n *
          (covarianceIndexCompleteAverage m n (covarianceTwistQuotient d₁ d₂) (d₁.gcd d₂) : ℂ)‖ ≤
        Cm * (covarianceTwistQuotient d₁ d₂ : ℝ) ^ (-1 + η) * (N : ℝ) ^ η := by
    have h := hmass d₁ d₂ (hD d₁ hd₁).1 (hD d₂ hd₂).1
      (hD d₁ hd₁).2 (hD d₂ hd₂).2 N hN
    rw [show η - 1 = -1 + η by ring] at h
    exact (covarianceCompletePolynomial_pair_norm_le D N β b hβ (hb d₁ hd₁) (hb d₂ hd₂)).trans h
  have hsum := (covariance_twist_subfamily_sum_le (η := η) D B hDB).trans (htwist B)
  unfold covarianceCompletePolynomial
  calc
    _ ≤ ∑ d₁ ∈ D, ∑ d₂ ∈ D,
        Cm * (covarianceTwistQuotient d₁ d₂ : ℝ) ^ (-1 + η) * (N : ℝ) ^ η := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro d₁ hd₁
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun d₂ hd₂ => hpair d₁ hd₁ d₂ hd₂))
    _ = (Cm * (N : ℝ) ^ η) *
        (∑ d₁ ∈ D, ∑ d₂ ∈ D, (covarianceTwistQuotient d₁ d₂ : ℝ) ^ (-1 + η)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d₁ hd₁
      apply Finset.sum_congr rfl
      intro d₂ hd₂
      ring
    _ ≤ (Cm * (N : ℝ) ^ η) * (Ct * (B : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg hCm.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    _ = _ := by ring

theorem covarianceCompletePolynomial_phase_uniform (hH : PrimeCubicHasseInput)
    {η : ℝ} (hη : 0 < η) (hηhalf : η < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B N : ℕ), 2 ≤ N → ∀ D : Finset ℕ,
      D ⊆ Finset.Icc 1 B → (∀ d ∈ D, Squarefree d ∧ d.Coprime 6) →
      ∀ α b : ℕ → ℂ, (∀ n ∈ Finset.Icc 1 N, ‖α n‖ ≤ 1) →
      (∀ d ∈ D, ‖b d‖ ≤ 1) → ∀ t : ℝ,
      ‖covarianceCompletePolynomial D N (covariancePhaseCoefficient α t) b‖ ≤
        C * (B : ℝ) * (N : ℝ) ^ η := by
  obtain ⟨C, hC, hbound⟩ := covarianceCompletePolynomial_uniform hH hη hηhalf
  refine ⟨C, hC, ?_⟩
  intro B N hN D hDB hD α b hα hb t
  apply hbound B N hN D hDB hD (covariancePhaseCoefficient α t) b _ hb
  intro n hn
  exact covariancePhaseCoefficient_norm_le t (Finset.mem_Icc.mp hn).1 (hα n hn)

/-- The same estimate is stated directly for the mean of the original
nonnegative polynomial square over any common period containing its
actual support. Its constant remains uniform in t and both coefficients. -/
theorem covariancePolynomial_complete_mean_uniform (hH : PrimeCubicHasseInput)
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
          C * (B : ℝ) * (N : ℝ) ^ η := by
  obtain ⟨C, hC, hbound⟩ := covarianceCompletePolynomial_phase_uniform hH hη hηhalf
  refine ⟨C, hC, ?_⟩
  intro B N hN D hDB hD α b hα hb t P hp hp3 hDP hNP
  have h := hbound B N hN D hDB hD α b hα hb t
  have he := covariancePolynomial_complete_average_eq D N (fun d hd => (hD d hd).1)
    (covariancePhaseCoefficient α t) b P hp hp3 hDP hNP
  rw [← he, covarianceComplexPeriodMean_ofReal, Complex.norm_real, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

#print axioms covariancePolynomial
#print axioms covariancePhaseCoefficient
#print axioms covariancePhaseCoefficient_norm_le
#print axioms covarianceComplexPairWeight
#print axioms covarianceModelPairFactor
#print axioms covariancePolynomial_norm_sq_expansion
#print axioms covarianceComplexPeriodMean
#print axioms covarianceRealPeriodMean
#print axioms covarianceComplexPeriodMean_ofReal
#print axioms covarianceComplexPeriodMean_zero
#print axioms covarianceComplexPeriodMean_add
#print axioms covarianceComplexPeriodMean_const_mul
#print axioms covarianceComplexPeriodMean_sum
#print axioms covarianceComplexPeriodMean_model_factor
#print axioms covariance_twist_pair_prime_support
#print axioms covarianceCompletePolynomial
#print axioms covariancePolynomial_complete_average_eq
#print axioms covarianceComplexPairWeight_norm_le
#print axioms covarianceCompletePolynomial_pair_norm_le
#print axioms covariance_twist_subfamily_sum_le
#print axioms covarianceCompletePolynomial_uniform
#print axioms covarianceCompletePolynomial_phase_uniform
#print axioms covariancePolynomial_complete_mean_uniform

end EllipticFirstMoment
