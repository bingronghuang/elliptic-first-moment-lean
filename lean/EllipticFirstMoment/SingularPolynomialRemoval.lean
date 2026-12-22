import EllipticFirstMoment.SingularIntegerModels
import EllipticFirstMoment.DivisorSqrtSum
import EllipticFirstMoment.PolynomialSquareReindex

set_option autoImplicit false

/-! Removal of singular integer models from the actual formal polynomial.
The Hasse bound is the sole external mathematical input. The integer
parametrization, coefficient divisor bound and all estimates are proved
in this project. Development module awaiting a logged compilation. -/

namespace EllipticFirstMoment

open scoped BigOperators

theorem formalWeightedPolynomial_uniform_trivial (hH : PrimeCubicHasseInput)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 0 < N → ∀ a b : ℤ, ∀ α : ℕ → ℂ,
      (∀ n ∈ Finset.Icc 1 N, ‖α n‖ ≤ 1) →
      ‖formalWeightedPolynomial a b N α‖ ≤ C * (N : ℝ) ^ (1 / 2 + η) := by
  obtain ⟨C, hC, hbound⟩ := divisor_bounded_polynomial_norm hη
  refine ⟨C, hC, ?_⟩
  intro N hN a b α hα
  apply hbound N hN (fun n => (formalCoefficient0 a b n : ℂ)) α _ hα
  intro n hn
  simpa only [Complex.norm_real, Real.norm_eq_abs] using
    formalCoefficient0_abs_le_divisors hH a b n

theorem singular_formalPolynomial_sum_le (hH : PrimeCubicHasseInput)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X W₀ : ℝ), 0 ≤ X → 0 ≤ W₀ →
      ∀ (N : ℕ), 0 < N → ∀ (S : Finset ShortModel),
      (∀ E ∈ S, E.discriminant = 0 ∧ (E.height : ℝ) ≤ X) →
      ∀ (W : ShortModel → ℂ), (∀ E ∈ S, ‖W E‖ ≤ W₀) → ∀ α : ℕ → ℂ,
      (∀ n ∈ Finset.Icc 1 N, ‖α n‖ ≤ 1) →
      ‖∑ E ∈ S, W E * formalWeightedPolynomial E.a E.b N α‖ ≤
        (2 * (X / 108) ^ (1 / 6 : ℝ) + 1) *
          (W₀ * (C * (N : ℝ) ^ (1 / 2 + η))) := by
  obtain ⟨C, hC, hbound⟩ := formalWeightedPolynomial_uniform_trivial hH hη
  refine ⟨C, hC, ?_⟩
  intro X W₀ hX hW₀ N hN S hS W hW α hα
  apply ShortModel.singular_models_norm_sum_le hX (by positivity) S hS
  intro E hE
  rw [norm_mul]
  exact mul_le_mul (hW E hE) (hbound N hN E.a E.b α hα)
    (norm_nonneg _) hW₀

theorem singular_count_factor_scaled {K X : ℝ} (hK : 0 ≤ K) (hX : 1 ≤ X) :
    2 * ((K * X) / 108) ^ (1 / 6 : ℝ) + 1 ≤
      (2 * (K / 108) ^ (1 / 6 : ℝ) + 1) * X ^ (1 / 6 : ℝ) := by
  have hX0 : 0 ≤ X := le_trans zero_le_one hX
  have hpow : 1 ≤ X ^ (1 / 6 : ℝ) := Real.one_le_rpow hX (by norm_num)
  rw [show K * X / 108 = (K / 108) * X by ring,
    Real.mul_rpow (div_nonneg hK (by norm_num)) hX0]
  nlinarith

/-- This is the error exponent asserted at the end of raw:polynomial-moments.
K bounds the height of the compact model support, and W₀ bounds its weight.
All constants precede X, N, the finite model set and coefficient phases. -/
theorem singular_formalPolynomial_normalized (hH : PrimeCubicHasseInput)
    {η K W₀ : ℝ} (hη : 0 < η) (hK : 0 ≤ K) (hW₀ : 0 ≤ W₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → ∀ (N : ℕ), 0 < N →
      ∀ (S : Finset ShortModel),
      (∀ E ∈ S, E.discriminant = 0 ∧ (E.height : ℝ) ≤ K * X) →
      ∀ (W : ShortModel → ℂ), (∀ E ∈ S, ‖W E‖ ≤ W₀) → ∀ α : ℕ → ℂ,
      (∀ n ∈ Finset.Icc 1 N, ‖α n‖ ≤ 1) →
      ‖∑ E ∈ S, W E * formalWeightedPolynomial E.a E.b N α‖ / X ^ (5 / 6 : ℝ) ≤
        C * X ^ (-2 / 3 : ℝ) * (N : ℝ) ^ (1 / 2 + η) := by
  obtain ⟨C₀, hC₀, hb⟩ := singular_formalPolynomial_sum_le hH hη
  let A : ℝ := 2 * (K / 108) ^ (1 / 6 : ℝ) + 1
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A * (W₀ + 1) * C₀, by positivity, ?_⟩
  intro X hX N hN S hS W hW α hα
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have h := hb (K * X) W₀ (mul_nonneg hK hX0.le) hW₀ N hN S hS W hW α hα
  have hscale := singular_count_factor_scaled hK hX
  have hnum : ‖∑ E ∈ S, W E * formalWeightedPolynomial E.a E.b N α‖ ≤
      (A * (W₀ + 1) * C₀) * X ^ (1 / 6 : ℝ) * (N : ℝ) ^ (1 / 2 + η) := by
    calc
      _ ≤ (A * X ^ (1 / 6 : ℝ)) * (W₀ * (C₀ * (N : ℝ) ^ (1 / 2 + η))) :=
        h.trans (mul_le_mul_of_nonneg_right hscale (by positivity))
      _ ≤ (A * X ^ (1 / 6 : ℝ)) * ((W₀ + 1) * (C₀ * (N : ℝ) ^ (1 / 2 + η))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  have hexp : X ^ (1 / 6 : ℝ) / X ^ (5 / 6 : ℝ) = X ^ (-2 / 3 : ℝ) := by
    rw [← Real.rpow_sub hX0]
    norm_num
  calc
    _ ≤ ((A * (W₀ + 1) * C₀) * X ^ (1 / 6 : ℝ) *
        (N : ℝ) ^ (1 / 2 + η)) / X ^ (5 / 6 : ℝ) :=
      div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hX0.le _)
    _ = (A * (W₀ + 1) * C₀) *
        (X ^ (1 / 6 : ℝ) / X ^ (5 / 6 : ℝ)) * (N : ℝ) ^ (1 / 2 + η) := by ring
    _ = _ := by rw [hexp]

theorem formalPolynomial_singular_deletion_identity
    (S : Finset ShortModel) (W : ShortModel → ℂ) (N : ℕ) (α : ℕ → ℂ) :
    (∑ E ∈ S, W E * formalWeightedPolynomial E.a E.b N α) -
      (∑ E ∈ S with E.discriminant ≠ 0, W E * formalWeightedPolynomial E.a E.b N α) =
      ∑ E ∈ S with E.discriminant = 0, W E * formalWeightedPolynomial E.a E.b N α := by
  classical
  have h := Finset.sum_filter_add_sum_filter_not S
    (fun E => E.discriminant = 0) (fun E => W E * formalWeightedPolynomial E.a E.b N α)
  linear_combination -h

theorem formalPolynomial_second_moment_subset (S T : Finset ShortModel) (hST : S ⊆ T)
    (W : ShortModel → ℝ) (hW : ∀ E ∈ T, 0 ≤ W E) (N : ℕ) (α : ℕ → ℂ) :
    (∑ E ∈ S, W E * ‖formalWeightedPolynomial E.a E.b N α‖ ^ 2) ≤
      ∑ E ∈ T, W E * ‖formalWeightedPolynomial E.a E.b N α‖ ^ 2 := by
  exact Finset.sum_le_sum_of_subset_of_nonneg hST
    (fun E hE _ => mul_nonneg (hW E hE) (sq_nonneg _))

#print axioms formalWeightedPolynomial_uniform_trivial
#print axioms singular_formalPolynomial_sum_le
#print axioms singular_count_factor_scaled
#print axioms singular_formalPolynomial_normalized
#print axioms formalPolynomial_singular_deletion_identity
#print axioms formalPolynomial_second_moment_subset

end EllipticFirstMoment
