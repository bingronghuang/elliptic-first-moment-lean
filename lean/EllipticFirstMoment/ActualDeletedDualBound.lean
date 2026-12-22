import EllipticFirstMoment.ActualWeightedSmoothedBound
import EllipticFirstMoment.DeletionGrowth
import EllipticFirstMoment.DeletionPrimeFact
import Mathlib.Analysis.PSeries

set_option autoImplicit false

/-!
# The actual divisor sum in the dual upper-bound term

The coefficients below are the explicit finite Euler-deletion coefficients
of the primitive curve. Their pointwise majorant is independent of that
curve. It is applied before the model mean, and its full divisor sum is
bounded by DeletionGrowth. All model sums use the original compact weight.

The varying lengths remain explicit positive functions bounded on the
actual weighted family. Their eventual specialization to the conductor
length N_E*d/U is a separate geometric step, not a mean-value input.
No new AFE or bound for the divisor/model sum is assumed.

This source awaits root-controlled compilation and printed-axiom review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

namespace ActualDeletedDualBound

noncomputable def modelDeletionCoeff (E : ShortModel) (v d : ℕ) : ℝ :=
  EulerDeletion.deletionCoeff (EulerDeletion.primeLabel v)
    (fun p => primeCubicCoeff p.val E.a E.b 1)
    (fun p => primeCubicGood p.val E.a E.b) d

theorem modelDeletionCoeff_abs_le (hH : PrimeCubicHasseInput)
    (E : ShortModel) {v : ℕ} (hv6 : v.Coprime 6) (d : ℕ) :
    |modelDeletionCoeff E v d| ≤ EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) d := by
  apply EulerDeletion.deletionCoeff_abs_le
  intro p
  letI : Fact p.val.Prime := ⟨EulerDeletion.primeLabel_prime v p⟩
  have hp : 3 < p.val := lt_trans (by decide : 3 < 4)
    (EulerDeletion.primeLabel_four_lt hv6 p)
  simpa only [Nat.cast_one, one_add_one_eq_two] using
    primeCubicCoeff_abs_le_succ hH hp E.a E.b 1

theorem deletionMajorant_nonneg (v d : ℕ) :
    0 ≤ EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) d := by
  unfold EulerDeletion.deletionMajorant EulerDeletion.aggregate EulerDeletion.choiceMajorant
  exact Finset.sum_nonneg (fun ν _ =>
    Finset.prod_nonneg (fun p _ => EulerDeletion.localMajorant_nonneg (ν p)))

/-- The actual absolute dual term, with the finite divisor sum outside.
The next theorem gives its equivalent model-first form. -/
noncomputable def weightedDeletedMean (w : 𝓢(ℝ × ℝ, ℂ)) (Y : ℝ) (v : ℕ)
    (T : ℕ → ShortModel → ℝ) (α : ℕ → ℂ) : ℝ :=
  ∑ d ∈ (EulerDeletion.radical v ^ 2).divisors,
    ∑' E : ShortModel, if E.Primitive ∧ E.discriminant ≠ 0 then
      (ActualCompactUpper.heightModelWeight w Y E).re *
        (|modelDeletionCoeff E v d| / Real.sqrt d * ‖actualSmoothedPolynomial E α (T d E)‖)
    else 0

theorem weightedDeletedMean_eq_model_sum (w : 𝓢(ℝ × ℝ, ℂ))
    (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) {Y : ℝ} (hY : 0 < Y)
    (v : ℕ) (T : ℕ → ShortModel → ℝ) (α : ℕ → ℂ) :
    weightedDeletedMean w Y v T α =
      ∑' E : ShortModel, if E.Primitive ∧ E.discriminant ≠ 0 then
        (ActualCompactUpper.heightModelWeight w Y E).re *
          (∑ d ∈ (EulerDeletion.radical v ^ 2).divisors,
            |modelDeletionCoeff E v d| / Real.sqrt d * ‖actualSmoothedPolynomial E α (T d E)‖)
      else 0 := by
  unfold weightedDeletedMean
  simp_rw [ActualCompactUpper.compact_primitive_weighted_tsum w hc hY]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro E _hE
  rw [Finset.mul_sum]

theorem weightedDeletedMean_nonneg (w : 𝓢(ℝ × ℝ, ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (Y : ℝ) (v : ℕ)
    (T : ℕ → ShortModel → ℝ) (α : ℕ → ℂ) :
    0 ≤ weightedDeletedMean w Y v T α := by
  unfold weightedDeletedMean
  apply Finset.sum_nonneg
  intro d _hd
  apply tsum_nonneg
  intro E
  split_ifs
  · exact mul_nonneg (hw0 _) (mul_nonneg (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
      (norm_nonneg _))
  · exact le_refl 0

/-- The majorant is chosen before summing over models; there is no
model-dependent supremum hidden inside a divisor-sum estimate. -/
theorem weightedDeletedMean_le_majorant (hH : PrimeCubicHasseInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw0 : ∀ z, 0 ≤ (w z).re)
    (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) {Y : ℝ} (hY : 0 < Y)
    {v : ℕ} (hv6 : v.Coprime 6) (T : ℕ → ShortModel → ℝ) (α : ℕ → ℂ) :
    weightedDeletedMean w Y v T α ≤
      ∑ d ∈ (EulerDeletion.radical v ^ 2).divisors,
        (EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) d / Real.sqrt d) *
          (∑' E : ShortModel, if E.Primitive ∧ E.discriminant ≠ 0 then
            (ActualCompactUpper.heightModelWeight w Y E).re *
              ‖actualSmoothedPolynomial E α (T d E)‖ else 0) := by
  unfold weightedDeletedMean
  apply Finset.sum_le_sum
  intro d _hd
  simp_rw [ActualCompactUpper.compact_primitive_weighted_tsum w hc hY]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro E _hE
  have hcoeff := div_le_div_of_nonneg_right (modelDeletionCoeff_abs_le hH E hv6 d)
    (Real.sqrt_nonneg (d : ℝ))
  calc
    _ ≤ (ActualCompactUpper.heightModelWeight w Y E).re *
        ((EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) d / Real.sqrt d) *
          ‖actualSmoothedPolynomial E α (T d E)‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)) (hw0 _)
    _ = _ := by ring

end ActualDeletedDualBound

/-- The full d-sum in the dual term at heights Y>=2, for the actual
deletion coefficients and actual smoothing series. -/
theorem actual_deleted_weighted_mean_height_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) {η : ℝ} (hη : 0 < η)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y → ∀ V : ℝ, 0 < V →
      ∀ v : ℕ, 0 < v → v.Coprime 6 → ∀ T : ℕ → ShortModel → ℝ,
        (∀ d ∈ (EulerDeletion.radical v ^ 2).divisors, ∀ E : ShortModel,
          E.Primitive → E.discriminant ≠ 0 →
          ActualCompactUpper.heightModelWeight w Y E ≠ 0 → 0 < T d E) →
        (∀ d ∈ (EulerDeletion.radical v ^ 2).divisors, ∀ E : ShortModel,
          E.Primitive → E.discriminant ≠ 0 →
          ActualCompactUpper.heightModelWeight w Y E ≠ 0 → T d E ≤ V) →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      ActualDeletedDualBound.weightedDeletedMean w Y v T α ≤
        C * (v : ℝ) ^ η * Y ^ (5 / 6 : ℝ) * (Y * (1 + V)) ^ η *
          (1 + Y ^ (-(1 / 3 : ℝ)) * V + Y ^ (-(1 / 6 : ℝ)) * Real.sqrt V +
            Y ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ)) := by
  obtain ⟨C₀, hC₀, hmean⟩ :=
    compact_actual_varyingLength_weighted_mean_height_bound poisson hMS hH hη w hw hw0 hc
  obtain ⟨C₁, hC₁, hdiv⟩ := EulerDeletion.primeDeletionMajorant_subpolynomial hη
  refine ⟨C₀ * C₁, mul_pos hC₀ hC₁, ?_⟩
  intro Y hY V hV v hv hv6 T hT hTV α hα
  have hYpos : 0 < Y := by linarith
  let M : ℝ := C₀ * Y ^ (5 / 6 : ℝ) * (Y * (1 + V)) ^ η *
    (1 + Y ^ (-(1 / 3 : ℝ)) * V + Y ^ (-(1 / 6 : ℝ)) * Real.sqrt V +
      Y ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ))
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  calc
    _ ≤ ∑ d ∈ (EulerDeletion.radical v ^ 2).divisors,
        (EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) d / Real.sqrt d) *
          (∑' E : ShortModel, if E.Primitive ∧ E.discriminant ≠ 0 then
            (ActualCompactUpper.heightModelWeight w Y E).re *
              ‖actualSmoothedPolynomial E α (T d E)‖ else 0) :=
      ActualDeletedDualBound.weightedDeletedMean_le_majorant hH w hw0 hc hYpos hv6 T α
    _ ≤ ∑ d ∈ (EulerDeletion.radical v ^ 2).divisors,
        (EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) d / Real.sqrt d) * M := by
      apply Finset.sum_le_sum
      intro d hd
      exact mul_le_mul_of_nonneg_left
        (hmean Y hY V hV (T d) (hT d hd) (hTV d hd) α hα)
        (div_nonneg (ActualDeletedDualBound.deletionMajorant_nonneg v d) (Real.sqrt_nonneg _))
    _ = (∑ d ∈ (EulerDeletion.radical v ^ 2).divisors,
        EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) d / Real.sqrt d) * M :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ (C₁ * (v : ℝ) ^ η) * M := mul_le_mul_of_nonneg_right (hdiv v hv) hM
    _ = _ := by dsimp only [M]; ring

/-- The full actual divisor/model mean at bounded heights, retaining the
explicit small-length exponential bound. -/
theorem actual_deleted_weighted_mean_bounded_height
    (hH : PrimeCubicHasseInput) {η : ℝ} (hη : 0 < η)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw0 : ∀ z, 0 ≤ (w z).re)
    (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 0 < Y → Y ≤ 2 → ∀ V : ℝ, 0 < V →
      ∀ v : ℕ, 0 < v → v.Coprime 6 → ∀ T : ℕ → ShortModel → ℝ,
        (∀ d ∈ (EulerDeletion.radical v ^ 2).divisors, ∀ E : ShortModel,
          E.Primitive → E.discriminant ≠ 0 →
          ActualCompactUpper.heightModelWeight w Y E ≠ 0 → 0 < T d E) →
        (∀ d ∈ (EulerDeletion.radical v ^ 2).divisors, ∀ E : ShortModel,
          E.Primitive → E.discriminant ≠ 0 →
          ActualCompactUpper.heightModelWeight w Y E ≠ 0 → T d E ≤ V) →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      ActualDeletedDualBound.weightedDeletedMean w Y v T α ≤
        C * (v : ℝ) ^ η *
          ((V / Real.pi) * Real.exp (-Real.pi / V) * (1 + V / Real.pi)) := by
  obtain ⟨C₀, hC₀, hmean⟩ :=
    compact_actual_varyingLength_weighted_mean_bounded_height hH w hw0 hc
  obtain ⟨C₁, hC₁, hdiv⟩ := EulerDeletion.primeDeletionMajorant_subpolynomial hη
  refine ⟨C₀ * C₁, mul_pos hC₀ hC₁, ?_⟩
  intro Y hY hY2 V hV v hv hv6 T hT hTV α hα
  let M : ℝ := C₀ * ((V / Real.pi) * Real.exp (-Real.pi / V) * (1 + V / Real.pi))
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  calc
    _ ≤ ∑ d ∈ (EulerDeletion.radical v ^ 2).divisors,
        (EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) d / Real.sqrt d) *
          (∑' E : ShortModel, if E.Primitive ∧ E.discriminant ≠ 0 then
            (ActualCompactUpper.heightModelWeight w Y E).re *
              ‖actualSmoothedPolynomial E α (T d E)‖ else 0) :=
      ActualDeletedDualBound.weightedDeletedMean_le_majorant hH w hw0 hc hY hv6 T α
    _ ≤ ∑ d ∈ (EulerDeletion.radical v ^ 2).divisors,
        (EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) d / Real.sqrt d) * M := by
      apply Finset.sum_le_sum
      intro d hd
      exact mul_le_mul_of_nonneg_left
        (hmean Y hY hY2 V hV (T d) (hT d hd) (hTV d hd) α hα)
        (div_nonneg (ActualDeletedDualBound.deletionMajorant_nonneg v d) (Real.sqrt_nonneg _))
    _ = (∑ d ∈ (EulerDeletion.radical v ^ 2).divisors,
        EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) d / Real.sqrt d) * M :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ (C₁ * (v : ℝ) ^ η) * M := mul_le_mul_of_nonneg_right (hdiv v hv) hM
    _ = _ := by dsimp only [M]; ring

namespace ActualDeletedDualBound

theorem scaled_div_rpow {X r : ℝ} (hX : 0 ≤ X) (hr : 0 < r) (n : ℕ) (s : ℝ) :
    (X / r ^ n) ^ s = X ^ s * r ^ (-((n : ℝ) * s)) := by
  rw [Real.div_rpow hX (pow_nonneg hr.le n), ← Real.rpow_natCast_mul hr.le,
    div_eq_mul_inv, ← Real.rpow_neg hr.le]

/-- The three savings in the manuscript's v-bracket are exact identities. -/
theorem scaled_dual_shape {X V r : ℝ} (hX : 0 < X) (hV : 0 < V) (hr : 0 < r) :
    1 + (X / r ^ 12) ^ (-(1 / 3 : ℝ)) * (V / r ^ 10) +
        (X / r ^ 12) ^ (-(1 / 6 : ℝ)) * Real.sqrt (V / r ^ 10) +
        (X / r ^ 12) ^ (-(7 / 12 : ℝ)) * (V / r ^ 10) ^ (3 / 2 : ℝ) =
      1 + X ^ (-(1 / 3 : ℝ)) * V * r ^ (-6 : ℝ) +
        X ^ (-(1 / 6 : ℝ)) * Real.sqrt V * r ^ (-3 : ℝ) +
        X ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ) * r ^ (-8 : ℝ) := by
  have hV10 : V / r ^ 10 = V * r ^ (-10 : ℝ) := by
    simpa using scaled_div_rpow hV.le hr 10 1
  have hX4 : (X / r ^ 12) ^ (-(1 / 3 : ℝ)) = X ^ (-(1 / 3 : ℝ)) * r ^ (4 : ℝ) := by
    convert scaled_div_rpow hX.le hr 12 (-(1 / 3 : ℝ)) using 1 <;> norm_num
  have hX2 : (X / r ^ 12) ^ (-(1 / 6 : ℝ)) = X ^ (-(1 / 6 : ℝ)) * r ^ (2 : ℝ) := by
    convert scaled_div_rpow hX.le hr 12 (-(1 / 6 : ℝ)) using 1 <;> norm_num
  have hX7 : (X / r ^ 12) ^ (-(7 / 12 : ℝ)) = X ^ (-(7 / 12 : ℝ)) * r ^ (7 : ℝ) := by
    convert scaled_div_rpow hX.le hr 12 (-(7 / 12 : ℝ)) using 1 <;> norm_num
  have hVsqrt : Real.sqrt (V / r ^ 10) = Real.sqrt V * r ^ (-5 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    convert scaled_div_rpow hV.le hr 10 (1 / 2 : ℝ) using 1 <;> norm_num
  have hV15 : (V / r ^ 10) ^ (3 / 2 : ℝ) = V ^ (3 / 2 : ℝ) * r ^ (-15 : ℝ) := by
    convert scaled_div_rpow hV.le hr 10 (3 / 2 : ℝ) using 1 <;> norm_num
  have hfirst : (X / r ^ 12) ^ (-(1 / 3 : ℝ)) * (V / r ^ 10) =
      X ^ (-(1 / 3 : ℝ)) * V * r ^ (-6 : ℝ) := by
    rw [hX4, hV10]
    calc
      _ = X ^ (-(1 / 3 : ℝ)) * V * (r ^ (4 : ℝ) * r ^ (-10 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hr]; norm_num
  have hsecond : (X / r ^ 12) ^ (-(1 / 6 : ℝ)) * Real.sqrt (V / r ^ 10) =
      X ^ (-(1 / 6 : ℝ)) * Real.sqrt V * r ^ (-3 : ℝ) := by
    rw [hX2, hVsqrt]
    calc
      _ = X ^ (-(1 / 6 : ℝ)) * Real.sqrt V * (r ^ (2 : ℝ) * r ^ (-5 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hr]; norm_num
  have hthird : (X / r ^ 12) ^ (-(7 / 12 : ℝ)) * (V / r ^ 10) ^ (3 / 2 : ℝ) =
      X ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ) * r ^ (-8 : ℝ) := by
    rw [hX7, hV15]
    calc
      _ = X ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ) * (r ^ (7 : ℝ) * r ^ (-15 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hr]; norm_num
  rw [hfirst, hsecond, hthird]

theorem scaled_dual_shape_le {X V r : ℝ} (hX : 0 < X) (hV : 0 < V) (hr : 1 ≤ r) :
    1 + X ^ (-(1 / 3 : ℝ)) * V * r ^ (-6 : ℝ) +
        X ^ (-(1 / 6 : ℝ)) * Real.sqrt V * r ^ (-3 : ℝ) +
        X ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ) * r ^ (-8 : ℝ) ≤
      1 + X ^ (-(1 / 3 : ℝ)) * V + X ^ (-(1 / 6 : ℝ)) * Real.sqrt V +
        X ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ) := by
  have h₁ := mul_le_mul_of_nonneg_left
    (Real.rpow_le_one_of_one_le_of_nonpos hr (by norm_num : (-6 : ℝ) ≤ 0))
    (by positivity : 0 ≤ X ^ (-(1 / 3 : ℝ)) * V)
  have h₂ := mul_le_mul_of_nonneg_left
    (Real.rpow_le_one_of_one_le_of_nonpos hr (by norm_num : (-3 : ℝ) ≤ 0))
    (by positivity : 0 ≤ X ^ (-(1 / 6 : ℝ)) * Real.sqrt V)
  have h₃ := mul_le_mul_of_nonneg_left
    (Real.rpow_le_one_of_one_le_of_nonpos hr (by norm_num : (-8 : ℝ) ≤ 0))
    (by positivity : 0 ≤ X ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ))
  nlinarith

end ActualDeletedDualBound

/-- The actual d-sum at a fixed positive v, in the height range Y=X/v^12>=2.
The global small power is kept as X*(1+V), before choosing U and V. -/
theorem actual_deleted_weighted_v_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) {η : ℝ} (hη : 0 < η)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X V : ℝ, 0 < X → 0 < V →
      ∀ v : ℕ, 0 < v → v.Coprime 6 → 2 ≤ X / (v : ℝ) ^ 12 →
      ∀ T : ℕ → ShortModel → ℝ,
        (∀ d ∈ (EulerDeletion.radical v ^ 2).divisors, ∀ E : ShortModel,
          E.Primitive → E.discriminant ≠ 0 →
          ActualCompactUpper.heightModelWeight w (X / (v : ℝ) ^ 12) E ≠ 0 → 0 < T d E) →
        (∀ d ∈ (EulerDeletion.radical v ^ 2).divisors, ∀ E : ShortModel,
          E.Primitive → E.discriminant ≠ 0 →
          ActualCompactUpper.heightModelWeight w (X / (v : ℝ) ^ 12) E ≠ 0 →
            T d E ≤ V / (v : ℝ) ^ 10) →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      ActualDeletedDualBound.weightedDeletedMean w (X / (v : ℝ) ^ 12) v T α ≤
        C * X ^ (5 / 6 : ℝ) * (X * (1 + V)) ^ η * (v : ℝ) ^ (-10 + η) *
          (1 + X ^ (-(1 / 3 : ℝ)) * V * (v : ℝ) ^ (-6 : ℝ) +
            X ^ (-(1 / 6 : ℝ)) * Real.sqrt V * (v : ℝ) ^ (-3 : ℝ) +
            X ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ) * (v : ℝ) ^ (-8 : ℝ)) := by
  obtain ⟨C, hC, hmean⟩ := actual_deleted_weighted_mean_height_bound poisson hMS hH hη w hw hw0 hc
  refine ⟨C, hC, ?_⟩
  intro X V hX hV v hv hv6 hY T hT hTV α hα
  have hvpos : (0 : ℝ) < v := by exact_mod_cast hv
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hL : 0 < V / (v : ℝ) ^ 10 := by positivity
  have hbase := hmean (X / (v : ℝ) ^ 12) hY (V / (v : ℝ) ^ 10) hL
    v hv hv6 T hT hTV α hα
  have hmass : (X / (v : ℝ) ^ 12) ^ (5 / 6 : ℝ) =
      X ^ (5 / 6 : ℝ) * (v : ℝ) ^ (-10 : ℝ) := by
    convert ActualDeletedDualBound.scaled_div_rpow hX.le hvpos 12 (5 / 6 : ℝ) using 1 <;> norm_num
  have hYle : X / (v : ℝ) ^ 12 ≤ X := div_le_self hX.le (one_le_pow₀ hv1)
  have hLle : V / (v : ℝ) ^ 10 ≤ V := div_le_self hV.le (one_le_pow₀ hv1)
  have hpower : ((X / (v : ℝ) ^ 12) * (1 + V / (v : ℝ) ^ 10)) ^ η ≤
      (X * (1 + V)) ^ η := by
    apply Real.rpow_le_rpow (by positivity) _ hη.le
    exact mul_le_mul hYle (add_le_add le_rfl hLle) (by positivity) hX.le
  have hvprod : (v : ℝ) ^ η * (v : ℝ) ^ (-10 : ℝ) = (v : ℝ) ^ (-10 + η) := by
    rw [← Real.rpow_add hvpos]
    congr 1
    ring
  rw [hmass, ActualDeletedDualBound.scaled_dual_shape hX hV hvpos] at hbase
  calc
    _ ≤ C * (v : ℝ) ^ η * (X ^ (5 / 6 : ℝ) * (v : ℝ) ^ (-10 : ℝ)) *
        (((X / (v : ℝ) ^ 12) * (1 + V / (v : ℝ) ^ 10)) ^ η) *
          (1 + X ^ (-(1 / 3 : ℝ)) * V * (v : ℝ) ^ (-6 : ℝ) +
            X ^ (-(1 / 6 : ℝ)) * Real.sqrt V * (v : ℝ) ^ (-3 : ℝ) +
            X ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ) * (v : ℝ) ^ (-8 : ℝ)) := hbase
    _ ≤ C * (v : ℝ) ^ η * (X ^ (5 / 6 : ℝ) * (v : ℝ) ^ (-10 : ℝ)) *
        (X * (1 + V)) ^ η *
          (1 + X ^ (-(1 / 3 : ℝ)) * V * (v : ℝ) ^ (-6 : ℝ) +
            X ^ (-(1 / 6 : ℝ)) * Real.sqrt V * (v : ℝ) ^ (-3 : ℝ) +
            X ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ) * (v : ℝ) ^ (-8 : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpower (by positivity)) (by positivity)
    _ = C * X ^ (5 / 6 : ℝ) * (X * (1 + V)) ^ η *
        ((v : ℝ) ^ η * (v : ℝ) ^ (-10 : ℝ)) *
          (1 + X ^ (-(1 / 3 : ℝ)) * V * (v : ℝ) ^ (-6 : ℝ) +
            X ^ (-(1 / 6 : ℝ)) * Real.sqrt V * (v : ℝ) ^ (-3 : ℝ) +
            X ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ) * (v : ℝ) ^ (-8 : ℝ)) := by ring
    _ = _ := by rw [hvprod]

/-- Uniform summation of the actual d/model means over every finite set
of positive scaling integers in the range X/v^12>=2. -/
theorem actual_deleted_weighted_v_sum_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) {η : ℝ} (hη : 0 < η) (hη1 : η < 1)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X V : ℝ, 0 < X → 0 < V →
      ∀ R : Finset ℕ, (∀ v ∈ R, 0 < v ∧ v.Coprime 6 ∧ 2 ≤ X / (v : ℝ) ^ 12) →
      ∀ T : ℕ → ℕ → ShortModel → ℝ,
        (∀ v ∈ R, ∀ d ∈ (EulerDeletion.radical v ^ 2).divisors, ∀ E : ShortModel,
          E.Primitive → E.discriminant ≠ 0 →
          ActualCompactUpper.heightModelWeight w (X / (v : ℝ) ^ 12) E ≠ 0 → 0 < T v d E) →
        (∀ v ∈ R, ∀ d ∈ (EulerDeletion.radical v ^ 2).divisors, ∀ E : ShortModel,
          E.Primitive → E.discriminant ≠ 0 →
          ActualCompactUpper.heightModelWeight w (X / (v : ℝ) ^ 12) E ≠ 0 →
            T v d E ≤ V / (v : ℝ) ^ 10) →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      (∑ v ∈ R, ActualDeletedDualBound.weightedDeletedMean w (X / (v : ℝ) ^ 12) v (T v) α) ≤
        C * X ^ (5 / 6 : ℝ) * (X * (1 + V)) ^ η *
          (1 + X ^ (-(1 / 3 : ℝ)) * V + X ^ (-(1 / 6 : ℝ)) * Real.sqrt V +
            X ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ)) := by
  obtain ⟨C₀, hC₀, hbound⟩ := actual_deleted_weighted_v_bound poisson hMS hH hη w hw hw0 hc
  have hs : Summable (fun v : ℕ => (v : ℝ) ^ (-10 + η)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  let Z : ℝ := 1 + ∑' v : ℕ, (v : ℝ) ^ (-10 + η)
  have hZ : 0 < Z := by
    have hn : 0 ≤ ∑' v : ℕ, (v : ℝ) ^ (-10 + η) :=
      tsum_nonneg (fun v : ℕ => Real.rpow_nonneg (Nat.cast_nonneg v) (-10 + η))
    dsimp only [Z]
    linarith
  refine ⟨C₀ * Z, mul_pos hC₀ hZ, ?_⟩
  intro X V hX hV R hR T hT hTV α hα
  let M : ℝ := C₀ * X ^ (5 / 6 : ℝ) * (X * (1 + V)) ^ η *
    (1 + X ^ (-(1 / 3 : ℝ)) * V + X ^ (-(1 / 6 : ℝ)) * Real.sqrt V +
      X ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ))
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hterm : ∀ v ∈ R,
      ActualDeletedDualBound.weightedDeletedMean w (X / (v : ℝ) ^ 12) v (T v) α ≤
        M * (v : ℝ) ^ (-10 + η) := by
    intro v hv
    have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast (hR v hv).1
    have h := hbound X V hX hV v (hR v hv).1 (hR v hv).2.1 (hR v hv).2.2
      (T v) (hT v hv) (hTV v hv) α hα
    have hshape := ActualDeletedDualBound.scaled_dual_shape_le hX hV hv1
    have hpref : 0 ≤ C₀ * X ^ (5 / 6 : ℝ) * (X * (1 + V)) ^ η *
        (v : ℝ) ^ (-10 + η) := by positivity
    exact h.trans ((mul_le_mul_of_nonneg_left hshape hpref).trans_eq (by
      dsimp only [M]
      ring))
  have hsum : (∑ v ∈ R, (v : ℝ) ^ (-10 + η)) ≤ Z := by
    have h := hs.sum_le_tsum R (fun v _ => Real.rpow_nonneg (Nat.cast_nonneg v) _)
    dsimp only [Z]
    linarith
  calc
    _ ≤ ∑ v ∈ R, M * (v : ℝ) ^ (-10 + η) := Finset.sum_le_sum hterm
    _ = M * (∑ v ∈ R, (v : ℝ) ^ (-10 + η)) := (Finset.mul_sum _ _ _).symm
    _ ≤ M * Z := mul_le_mul_of_nonneg_left hsum hM
    _ = _ := by dsimp only [M]; ring

#print axioms ActualDeletedDualBound.modelDeletionCoeff
#print axioms ActualDeletedDualBound.modelDeletionCoeff_abs_le
#print axioms ActualDeletedDualBound.deletionMajorant_nonneg
#print axioms ActualDeletedDualBound.weightedDeletedMean
#print axioms ActualDeletedDualBound.weightedDeletedMean_eq_model_sum
#print axioms ActualDeletedDualBound.weightedDeletedMean_nonneg
#print axioms ActualDeletedDualBound.weightedDeletedMean_le_majorant
#print axioms actual_deleted_weighted_mean_height_bound
#print axioms actual_deleted_weighted_mean_bounded_height
#print axioms ActualDeletedDualBound.scaled_div_rpow
#print axioms ActualDeletedDualBound.scaled_dual_shape
#print axioms ActualDeletedDualBound.scaled_dual_shape_le
#print axioms actual_deleted_weighted_v_bound
#print axioms actual_deleted_weighted_v_sum_bound

end EllipticFirstMoment
