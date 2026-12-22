import EllipticFirstMoment.ActualCovarianceSmoothing
import EllipticFirstMoment.CovarianceCompletePolynomial

set_option autoImplicit false

/-! The actual formal Mellin polynomial and its complete residue mean.
The twist factor d^(2s) is normalized by K^(2 sigma), with the resulting
K^(4 sigma) retained after squaring. The common index coefficient is n^(-s).
Both the positive natural cutoff and the real cutoff used by exponential
truncation are treated. No covariance estimate is assumed. This module
does not estimate completion of a smooth model box. Draft awaiting build. -/

namespace EllipticFirstMoment

open Complex
open scoped BigOperators Classical

noncomputable def covarianceMellinIndexCoefficient (σ t : ℝ) (n : ℕ) : ℂ :=
  (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))

theorem covarianceMellinIndexCoefficient_norm_le {σ : ℝ} (hσ : 0 ≤ σ)
    (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖covarianceMellinIndexCoefficient σ t n‖ ≤ 1 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have he : ‖covarianceMellinIndexCoefficient σ t n‖ = (n : ℝ) ^ (-σ) := by
    simpa [covarianceMellinIndexCoefficient] using
      Complex.norm_cpow_eq_rpow_re_of_pos hnR (-((σ : ℂ) + (t : ℂ) * Complex.I))
  rw [he]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (neg_nonpos.mpr hσ)

noncomputable def covarianceMellinTwistCoefficient (K : ℕ) (b : ℕ → ℂ)
    (σ t : ℝ) (d : ℕ) : ℂ :=
  b d * (d : ℂ) ^ (2 * ((σ : ℂ) + (t : ℂ) * Complex.I)) /
    (((K : ℝ) ^ (2 * σ) : ℝ) : ℂ)

theorem covarianceMellinTwistCoefficient_reconstruct {K : ℕ} (hK : 0 < K)
    (b : ℕ → ℂ) (σ t : ℝ) (d : ℕ) :
    (((K : ℝ) ^ (2 * σ) : ℝ) : ℂ) * covarianceMellinTwistCoefficient K b σ t d =
      b d * (d : ℂ) ^ (2 * ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  have hKpow : (((K : ℝ) ^ (2 * σ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hK) (2 * σ)).ne'
  unfold covarianceMellinTwistCoefficient
  field_simp [hKpow]

theorem covarianceMellinTwistCoefficient_norm_le {K d : ℕ} (hK : 0 < K)
    (hd : 0 < d) (hdK : d ≤ K) {σ : ℝ} (hσ : 0 ≤ σ)
    (t : ℝ) (b : ℕ → ℂ) (hb : ‖b d‖ ≤ 1) :
    ‖covarianceMellinTwistCoefficient K b σ t d‖ ≤ 1 := by
  have hKpow : 0 < (K : ℝ) ^ (2 * σ) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hK) _
  have hdNorm : ‖(d : ℂ) ^ (2 * ((σ : ℂ) + (t : ℂ) * Complex.I))‖ =
      (d : ℝ) ^ (2 * σ) := by
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hd)
      (2 * ((σ : ℂ) + (t : ℂ) * Complex.I))
  have hdPow : (d : ℝ) ^ (2 * σ) ≤ (K : ℝ) ^ (2 * σ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg d) (by exact_mod_cast hdK) (by positivity)
  rw [covarianceMellinTwistCoefficient, norm_div, norm_mul, hdNorm,
    Complex.norm_of_nonneg hKpow.le]
  apply (div_le_one hKpow).mpr
  exact (mul_le_mul hb hdPow (Real.rpow_nonneg (Nat.cast_nonneg d) _) zero_le_one).trans_eq
    (one_mul _)

theorem covariancePolynomial_const_mul_twist (D : Finset ℕ) (N : ℕ)
    (β b : ℕ → ℂ) (z : ℂ) (a c : ℤ) :
    covariancePolynomial D N β (fun d => z * b d) a c =
      z * covariancePolynomial D N β b a c := by
  unfold covariancePolynomial
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro n hn
  ring

/-- This is the coefficient system already used in actual family smoothing;
the equality holds on every integer model, including singular ones. -/
theorem twistMellinPolynomial_formal_eq_covariancePolynomial
    (D : Finset ℕ) (N : ℕ) (b : ℕ → ℂ) (E : ShortModel) (σ t : ℝ) :
    twistMellinPolynomial D (Finset.Icc 1 N) (formalCovarianceCoefficient b E) σ t =
      covariancePolynomial D N (covarianceMellinIndexCoefficient σ t)
        (fun d => b d * (d : ℂ) ^ (2 * ((σ : ℂ) + (t : ℂ) * Complex.I))) E.a E.b := by
  unfold twistMellinPolynomial covariancePolynomial
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro n hn
  simp only [formalCovarianceCoefficient, formalTwistedCentralCoefficient,
    covarianceMellinIndexCoefficient, ShortModel.discriminant]
  push_cast
  ring

theorem twistMellinPolynomial_formal_normalized {K : ℕ} (hK : 0 < K)
    (D : Finset ℕ) (N : ℕ) (b : ℕ → ℂ) (E : ShortModel) (σ t : ℝ) :
    twistMellinPolynomial D (Finset.Icc 1 N) (formalCovarianceCoefficient b E) σ t =
      (((K : ℝ) ^ (2 * σ) : ℝ) : ℂ) *
        covariancePolynomial D N (covarianceMellinIndexCoefficient σ t)
          (covarianceMellinTwistCoefficient K b σ t) E.a E.b := by
  rw [twistMellinPolynomial_formal_eq_covariancePolynomial,
    ← covariancePolynomial_const_mul_twist]
  congr 1
  funext d
  exact (covarianceMellinTwistCoefficient_reconstruct hK b σ t d).symm

theorem covarianceMellin_scale_sq (K : ℕ) (σ : ℝ) :
    ((K : ℝ) ^ (2 * σ)) ^ (2 : ℕ) = (K : ℝ) ^ (4 * σ) := by
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg K)]
  congr 1 <;> norm_num <;> ring

theorem twistMellinPolynomial_formal_norm_sq {K : ℕ} (hK : 0 < K)
    (D : Finset ℕ) (N : ℕ) (b : ℕ → ℂ) (E : ShortModel) (σ t : ℝ) :
    ‖twistMellinPolynomial D (Finset.Icc 1 N) (formalCovarianceCoefficient b E) σ t‖ ^ 2 =
      (K : ℝ) ^ (4 * σ) *
        ‖covariancePolynomial D N (covarianceMellinIndexCoefficient σ t)
          (covarianceMellinTwistCoefficient K b σ t) E.a E.b‖ ^ 2 := by
  rw [twistMellinPolynomial_formal_normalized hK, norm_mul,
    Complex.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg K) _),
    mul_pow, covarianceMellin_scale_sq]

theorem covarianceRealPeriodMean_const_mul (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime) (z : ℝ) (F : ℤ → ℤ → ℝ) :
    covarianceRealPeriodMean P hp (fun a c => z * F a c) =
      z * covarianceRealPeriodMean P hp F := by
  unfold covarianceRealPeriodMean
  simp_rw [← Finset.mul_sum]
  ring

/-- The zero term used by exponential truncation vanishes before the
positive-index polynomial estimate is applied. -/
theorem twistMellinPolynomial_formal_range_eq_Icc
    (D : Finset ℕ) (N : ℕ) (b : ℕ → ℂ) (E : ShortModel) (σ t : ℝ) :
    twistMellinPolynomial D (Finset.range (N + 1)) (formalCovarianceCoefficient b E) σ t =
      twistMellinPolynomial D (Finset.Icc 1 N) (formalCovarianceCoefficient b E) σ t := by
  unfold twistMellinPolynomial
  apply Finset.sum_congr rfl
  intro d hd
  congr 1
  symm
  apply Finset.sum_subset
  · intro n hn
    exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hn).2; omega)
  · intro n hn hnot
    have hn0 : n = 0 := by
      have hnN := Finset.mem_range.mp hn
      simp only [Finset.mem_Icc] at hnot
      omega
    subst n
    simp only [formalCovarianceCoefficient, formalTwistedCentralCoefficient_zero,
      mul_zero, zero_mul]

theorem mem_covariance_real_positive_cutoff {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    n ∈ Finset.Icc 1 ⌊R⌋₊ ↔ 0 < n ∧ (n : ℝ) ≤ R := by
  rw [Finset.mem_Icc, Nat.le_floor_iff hR]
  rfl

/-- The constant precedes the twist cutoff, coefficient cutoff, Mellin
line and frequency. The full K^(4 sigma) loss is retained explicitly. -/
theorem covarianceMellin_complete_mean_uniform (hH : PrimeCubicHasseInput)
    {η : ℝ} (hη : 0 < η) (hηhalf : η < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K N : ℕ), 0 < K → 2 ≤ N → ∀ D : Finset ℕ,
      D ⊆ Finset.Icc 1 K → (∀ d ∈ D, Squarefree d ∧ d.Coprime 6) →
      ∀ σ : ℝ, 0 ≤ σ → ∀ (t : ℝ) (b : ℕ → ℂ), (∀ d ∈ D, ‖b d‖ ≤ 1) →
      ∀ (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime), (∀ p ∈ P, 3 < p) →
      (∀ d ∈ D, d.primeFactors ⊆ P) →
      (∀ n ∈ Finset.Icc 1 N, ∀ p ∈ n.primeFactors, 3 < p → p ∈ P) →
      covarianceRealPeriodMean P hp (fun a c =>
        ‖twistMellinPolynomial D (Finset.Icc 1 N)
          (formalCovarianceCoefficient b ⟨a, c⟩) σ t‖ ^ 2) ≤
        C * (K : ℝ) * (K : ℝ) ^ (4 * σ) * (N : ℝ) ^ η := by
  obtain ⟨C, hC, hbound⟩ := covarianceCompletePolynomial_uniform hH hη hηhalf
  refine ⟨C, hC, ?_⟩
  intro K N hK hN D hDK hD σ hσ t b hb P hp hp3 hDP hNP
  let β := covarianceMellinIndexCoefficient σ t
  let b' := covarianceMellinTwistCoefficient K b σ t
  have hβ : ∀ n ∈ Finset.Icc 1 N, ‖β n‖ ≤ 1 := by
    intro n hn
    exact covarianceMellinIndexCoefficient_norm_le hσ t (Finset.mem_Icc.mp hn).1
  have hb' : ∀ d ∈ D, ‖b' d‖ ≤ 1 := by
    intro d hd
    obtain ⟨hd0, hdK⟩ := Finset.mem_Icc.mp (hDK hd)
    exact covarianceMellinTwistCoefficient_norm_le hK hd0 hdK hσ t b (hb d hd)
  have h := hbound K N hN D hDK hD β b' hβ hb'
  have he := covariancePolynomial_complete_average_eq D N (fun d hd => (hD d hd).1)
    β b' P hp hp3 hDP hNP
  rw [← he, covarianceComplexPeriodMean_ofReal, Complex.norm_real, Real.norm_eq_abs] at h
  have hmean : covarianceRealPeriodMean P hp
      (fun a c => ‖covariancePolynomial D N β b' a c‖ ^ 2) ≤ C * (K : ℝ) * (N : ℝ) ^ η :=
    (le_abs_self _).trans h
  have hpoint (a c : ℤ) := twistMellinPolynomial_formal_norm_sq hK D N b ⟨a, c⟩ σ t
  simp_rw [hpoint]
  rw [covarianceRealPeriodMean_const_mul]
  calc
    _ ≤ (K : ℝ) ^ (4 * σ) * (C * (K : ℝ) * (N : ℝ) ^ η) :=
      mul_le_mul_of_nonneg_left hmean (Real.rpow_nonneg (Nat.cast_nonneg K) _)
    _ = _ := by ring

/-- The exact real cutoff used by the exponential tail estimate. Its
floor and zero term are removed in the proof, not supplied as assumptions. -/
theorem covarianceMellin_complete_mean_real_cutoff (hH : PrimeCubicHasseInput)
    {η : ℝ} (hη : 0 < η) (hηhalf : η < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℕ), 0 < K → ∀ R : ℝ, 2 ≤ R → ∀ D : Finset ℕ,
      D ⊆ Finset.Icc 1 K → (∀ d ∈ D, Squarefree d ∧ d.Coprime 6) →
      ∀ σ : ℝ, 0 ≤ σ → ∀ (t : ℝ) (b : ℕ → ℂ), (∀ d ∈ D, ‖b d‖ ≤ 1) →
      ∀ (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime), (∀ p ∈ P, 3 < p) →
      (∀ d ∈ D, d.primeFactors ⊆ P) →
      (∀ n : ℕ, 0 < n → (n : ℝ) ≤ R →
        ∀ p ∈ n.primeFactors, 3 < p → p ∈ P) →
      covarianceRealPeriodMean P hp (fun a c =>
        ‖twistMellinPolynomial D (Finset.range (⌊R⌋₊ + 1))
          (formalCovarianceCoefficient b ⟨a, c⟩) σ t‖ ^ 2) ≤
        C * (K : ℝ) * (K : ℝ) ^ (4 * σ) * R ^ η := by
  obtain ⟨C, hC, hbound⟩ := covarianceMellin_complete_mean_uniform hH hη hηhalf
  refine ⟨C, hC, ?_⟩
  intro K hK R hR D hDK hD σ hσ t b hb P hp hp3 hDP hRP
  have hR0 : 0 ≤ R := by linarith
  have hN : 2 ≤ ⌊R⌋₊ := (Nat.le_floor_iff hR0).mpr (by exact_mod_cast hR)
  have hNP : ∀ n ∈ Finset.Icc 1 ⌊R⌋₊,
      ∀ p ∈ n.primeFactors, 3 < p → p ∈ P := by
    intro n hn
    obtain ⟨hn0, hnR⟩ := (mem_covariance_real_positive_cutoff hR0 n).mp hn
    exact hRP n hn0 hnR
  simp_rw [twistMellinPolynomial_formal_range_eq_Icc]
  apply (hbound K ⌊R⌋₊ hK hN D hDK hD σ hσ t b hb P hp hp3 hDP hNP).trans
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hR0) hη.le) (by positivity)

#print axioms covarianceMellinIndexCoefficient
#print axioms covarianceMellinIndexCoefficient_norm_le
#print axioms covarianceMellinTwistCoefficient
#print axioms covarianceMellinTwistCoefficient_reconstruct
#print axioms covarianceMellinTwistCoefficient_norm_le
#print axioms covariancePolynomial_const_mul_twist
#print axioms twistMellinPolynomial_formal_eq_covariancePolynomial
#print axioms twistMellinPolynomial_formal_normalized
#print axioms covarianceMellin_scale_sq
#print axioms twistMellinPolynomial_formal_norm_sq
#print axioms covarianceRealPeriodMean_const_mul
#print axioms twistMellinPolynomial_formal_range_eq_Icc
#print axioms mem_covariance_real_positive_cutoff
#print axioms covarianceMellin_complete_mean_uniform
#print axioms covarianceMellin_complete_mean_real_cutoff

end EllipticFirstMoment
