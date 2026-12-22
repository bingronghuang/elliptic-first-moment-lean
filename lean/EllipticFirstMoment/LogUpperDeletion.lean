import EllipticFirstMoment.LogUpperFiniteMean
import EllipticFirstMoment.LogDeletionAverage
import EllipticFirstMoment.BoundedHeightLinear

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! The precise Euler deletion factor in the actual upper mean.
The product F(v) is retained before summing v; no small power of the
height enters the main term. Development source awaiting compilation. -/

namespace EllipticFirstMoment
open scoped BigOperators Classical SchwartzMap

theorem deletionMajorant_sum_eq_weight (v : ℕ) :
    (∑ d ∈ (EulerDeletion.radical v ^ 2).divisors,
      EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) d / Real.sqrt d) =
      deletionWeightProduct v := by
  rw [EulerDeletion.primeDeletionMajorant_sum, deletionWeightProduct_eq]

/-- The full deletion divisor sum retains its exact product, uniformly
in the common cutoff and actual conductor length. -/
theorem actual_deleted_conductor_log_mean
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (hGamma : ClassicalGammaVerticalLogInput) (hFE : EllipticFunctionalEquationInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ))
    {κ : ℝ} (hκ : 0 < κ) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H Y : ℝ, 2 ≤ H → 2 ≤ Y →
      ∀ R : ℝ, 2 ≤ R → ∀ v : ℕ, v.Coprime 6 → ∀ U V : ℝ,
      0 < U → 0 < V → V ≤ (2 * H) ^ B →
      (∀ k ∈ (EulerDeletion.radical v ^ 2).divisors, ∀ E : ShortModel,
        E.Primitive → E.discriminant ≠ 0 →
        ActualCompactUpper.heightModelWeight w Y E ≠ 0 →
          actualDeletedCovarianceScale E k U ≤ V) →
      ActualDeletedDualBound.weightedDeletedMean w Y v
        (fun k E => (ellipticFEConductor E.curve : ℝ) * k / U) (fun _ => 1) ≤
        C * deletionWeightProduct v * Y ^ (5 / 6 : ℝ) *
          ((1 + Real.log (Real.log (2 * H))) *
            Real.sqrt (Real.log (⌊R⌋₊ : ℝ) +
              (Y * (⌊R⌋₊ : ℝ)) ^ κ * CovarianceFamily.heightShape Y ⌊R⌋₊) +
            (2 * V) * Real.exp (-R / (2 * V)) * (1 + 2 * V)) := by
  obtain ⟨C, hC, hmean⟩ := compact_actual_conductor_infinite_log_mean
    poisson hMS hH hMertens hGamma hFE w hw hw0 hc hκ B
  refine ⟨C, hC, ?_⟩
  intro H Y hHt hY R hR v hv6 U V hU hV hVB hscale
  have hYpos : 0 < Y := by linarith
  let M := C * Y ^ (5 / 6 : ℝ) *
    ((1 + Real.log (Real.log (2 * H))) *
      Real.sqrt (Real.log (⌊R⌋₊ : ℝ) +
        (Y * (⌊R⌋₊ : ℝ)) ^ κ * CovarianceFamily.heightShape Y ⌊R⌋₊) +
      (2 * V) * Real.exp (-R / (2 * V)) * (1 + 2 * V))
  calc
    _ ≤ ∑ k ∈ (EulerDeletion.radical v ^ 2).divisors,
        (EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) k / Real.sqrt k) *
          (∑' E : ShortModel, if E.Primitive ∧ E.discriminant ≠ 0 then
            (ActualCompactUpper.heightModelWeight w Y E).re *
              ‖actualSmoothedPolynomial E (fun _ => 1)
                ((ellipticFEConductor E.curve : ℝ) * k / U)‖ else 0) :=
      ActualDeletedDualBound.weightedDeletedMean_le_majorant hH w hw0 hc hYpos hv6 _ _
    _ ≤ ∑ k ∈ (EulerDeletion.radical v ^ 2).divisors,
        (EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) k / Real.sqrt k) * M := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_left
        (hmean H Y hHt hY R hR k (Nat.pos_of_mem_divisors hk) U V hU hV hVB
          (hscale k hk))
        (div_nonneg (ActualDeletedDualBound.deletionMajorant_nonneg v k) (Real.sqrt_nonneg _))
    _ = deletionWeightProduct v * M := by
      rw [← Finset.sum_mul, deletionMajorant_sum_eq_weight]
    _ = _ := by dsimp only [M]; ring

/-- For length at most one the elementary actual coefficient bound is
sufficient; no logarithmic Mellin estimate is needed. -/
theorem compact_actual_small_length_mean
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y → ∀ T : ShortModel → ℝ,
      (∀ E : ShortModel, E.Primitive → E.discriminant ≠ 0 →
        ActualCompactUpper.heightModelWeight w Y E ≠ 0 → 0 < T E ∧ T E ≤ 1) →
      (∑' E : ShortModel, if E.Primitive ∧ E.discriminant ≠ 0 then
        (ActualCompactUpper.heightModelWeight w Y E).re *
          ‖actualSmoothedPolynomial E (fun _ => 1) (T E)‖ else 0) ≤
        C * Y ^ (5 / 6 : ℝ) := by
  obtain ⟨C₀, hC₀, hmass⟩ := compact_primitive_weight_mass_height_bound w hc
  obtain ⟨C₁, hC₁, hnorm⟩ := actualSmoothedPolynomial_norm_le_linear hH
  refine ⟨C₀ * C₁, mul_pos hC₀ hC₁, ?_⟩
  intro Y hY T hT
  have hYpos : 0 < Y := by linarith
  let S := ActualCompactUpper.compactPrimitiveModels w hc Y hYpos
  let W : ShortModel → ℝ := fun E => (ActualCompactUpper.heightModelWeight w Y E).re
  have hS (E : ShortModel) (hE : E ∈ S) :
      ActualCompactUpper.heightModelWeight w Y E ≠ 0 ∧ E.Primitive ∧ E.discriminant ≠ 0 :=
    (ActualCompactUpper.mem_compactPrimitiveModels w hc hYpos E).mp hE
  have hm : (∑ E ∈ S, W E) ≤ C₀ * Y ^ (5 / 6 : ℝ) := by
    have hh := hmass Y hY
    have he := ActualCompactUpper.compact_primitive_weighted_tsum w hc hYpos (fun _ => 1)
    simp only [mul_one] at he
    rwa [he] at hh
  rw [ActualCompactUpper.compact_primitive_weighted_tsum w hc hYpos]
  calc
    _ ≤ ∑ E ∈ S, W E * C₁ := by
      apply Finset.sum_le_sum
      intro E hE
      have ht := hT E (hS E hE).2.1 (hS E hE).2.2 (hS E hE).1
      have hn := hnorm E (hS E hE).2.1 (hS E hE).2.2
        (fun _ => 1) (by intro n; norm_num) (T E) ht.1
      have hn' : ‖actualSmoothedPolynomial E (fun _ => 1) (T E)‖ ≤ C₁ :=
        hn.trans ((mul_le_mul_of_nonneg_left ht.2 hC₁.le).trans_eq (mul_one _))
      exact mul_le_mul_of_nonneg_left hn' (hw0 _)
    _ = (∑ E ∈ S, W E) * C₁ := (Finset.sum_mul _ _ _).symm
    _ ≤ (C₀ * Y ^ (5 / 6 : ℝ)) * C₁ := mul_le_mul_of_nonneg_right hm hC₁.le
    _ = _ := by ring

theorem actual_deleted_small_length_mean
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y → ∀ v : ℕ, v.Coprime 6 →
      ∀ T : ℕ → ShortModel → ℝ,
      (∀ k ∈ (EulerDeletion.radical v ^ 2).divisors, ∀ E : ShortModel,
        E.Primitive → E.discriminant ≠ 0 →
        ActualCompactUpper.heightModelWeight w Y E ≠ 0 → 0 < T k E ∧ T k E ≤ 1) →
      ActualDeletedDualBound.weightedDeletedMean w Y v T (fun _ => 1) ≤
        C * deletionWeightProduct v * Y ^ (5 / 6 : ℝ) := by
  obtain ⟨C, hC, hmean⟩ := compact_actual_small_length_mean hH w hw0 hc
  refine ⟨C, hC, ?_⟩
  intro Y hY v hv6 T hT
  have hYpos : 0 < Y := by linarith
  calc
    _ ≤ ∑ k ∈ (EulerDeletion.radical v ^ 2).divisors,
        (EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) k / Real.sqrt k) *
          (∑' E : ShortModel, if E.Primitive ∧ E.discriminant ≠ 0 then
            (ActualCompactUpper.heightModelWeight w Y E).re *
              ‖actualSmoothedPolynomial E (fun _ => 1) (T k E)‖ else 0) :=
      ActualDeletedDualBound.weightedDeletedMean_le_majorant hH w hw0 hc hYpos hv6 T _
    _ ≤ ∑ k ∈ (EulerDeletion.radical v ^ 2).divisors,
        (EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) k / Real.sqrt k) *
          (C * Y ^ (5 / 6 : ℝ)) := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_left (hmean Y hY (T k) (hT k hk))
        (div_nonneg (ActualDeletedDualBound.deletionMajorant_nonneg v k) (Real.sqrt_nonneg _))
    _ = deletionWeightProduct v * (C * Y ^ (5 / 6 : ℝ)) := by
      rw [← Finset.sum_mul, deletionMajorant_sum_eq_weight]
    _ = _ := by ring

/-- Convergence of the actual deletion scaling series is already a
consequence of the proved subpolynomial product bound with eta=1.
No new classical input is used. -/
theorem deletionWeightProduct_scaled_sum_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset ℕ,
      (∀ v ∈ S, 0 < v) →
      (∑ v ∈ S, deletionWeightProduct v * (v : ℝ) ^ (-10 : ℝ)) ≤ C := by
  obtain ⟨C₀, hC₀, hb⟩ := EulerDeletion.primeDeletion_product_subpolynomial
    (η := 1) (by norm_num)
  have hs : Summable (fun v : ℕ => (v : ℝ) ^ (-9 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  let Z : ℝ := 1 + ∑' v : ℕ, (v : ℝ) ^ (-9 : ℝ)
  have hZ : 0 < Z := by
    have hn : (0 : ℝ) ≤ ∑' v : ℕ, (v : ℝ) ^ (-9 : ℝ) :=
      tsum_nonneg (fun v : ℕ => Real.rpow_nonneg (Nat.cast_nonneg v) (-9))
    dsimp only [Z]
    linarith
  refine ⟨C₀ * Z, mul_pos hC₀ hZ, ?_⟩
  intro S hS
  calc
    _ ≤ ∑ v ∈ S, C₀ * (v : ℝ) ^ (-9 : ℝ) := by
      apply Finset.sum_le_sum
      intro v hv
      have hvr : (0 : ℝ) < v := Nat.cast_pos.mpr (hS v hv)
      have hprod : deletionWeightProduct v ≤ C₀ * (v : ℝ) ^ (1 : ℝ) := by
        rw [deletionWeightProduct_eq]
        exact hb v (hS v hv)
      calc
        _ ≤ (C₀ * (v : ℝ) ^ (1 : ℝ)) * (v : ℝ) ^ (-10 : ℝ) :=
          mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg hvr.le _)
        _ = _ := by rw [mul_assoc, ← Real.rpow_add hvr]; norm_num
    _ = C₀ * ∑ v ∈ S, (v : ℝ) ^ (-9 : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ C₀ * Z := by
      apply mul_le_mul_of_nonneg_left _ hC₀.le
      have hh := hs.sum_le_tsum S (fun v _ => Real.rpow_nonneg (Nat.cast_nonneg v) _)
      dsimp only [Z]
      linarith

#print axioms deletionMajorant_sum_eq_weight
#print axioms actual_deleted_conductor_log_mean
#print axioms compact_actual_small_length_mean
#print axioms actual_deleted_small_length_mean
#print axioms deletionWeightProduct_scaled_sum_bound

end EllipticFirstMoment
