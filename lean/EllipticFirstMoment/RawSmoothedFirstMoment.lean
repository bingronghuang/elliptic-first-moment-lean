import EllipticFirstMoment.ActualCompactUpper
import EllipticFirstMoment.ExponentialMoments

set_option autoImplicit false

/-!
# The signed first mean of the actual formal smoothed polynomials

This is eq:raw-smoothed for X >= 2 and U >= 1, with the original height
weight and all nonsingular integer models. Compact support gives the exact
finite model sum. Partial summation is interchanged with that finite sum
before taking its norm. The complete nonsingular polynomial first moment
therefore retains its cancellation. No sum of individual absolute-value
bounds substitutes for that first moment.

The existing exponential envelope and its four positive Gamma moments
supply the final integral bound. The named classical inputs remain
Poisson, the Dirichlet mean square and Hasse. This source awaits
root-controlled compilation and review of its printed axioms.
-/

namespace EllipticFirstMoment

open MeasureTheory Set
open scoped BigOperators Classical SchwartzMap

namespace RawSmoothedFirstMoment

noncomputable def nonsingularSupport (w : 𝓢(ℝ × ℝ, ℂ))
    (hw : HasCompactSupport (w : ℝ × ℝ → ℂ)) (X : ℝ) (hX : 0 < X) : Finset ShortModel :=
  (ActualCompactUpper.heightModelWeight_support_finite w hw hX).toFinset.filter
    (fun E => E.discriminant ≠ 0)

theorem mem_nonsingularSupport (w : 𝓢(ℝ × ℝ, ℂ))
    (hw : HasCompactSupport (w : ℝ × ℝ → ℂ)) {X : ℝ} (hX : 0 < X) (E : ShortModel) :
    E ∈ nonsingularSupport w hw X hX ↔
      ActualCompactUpper.heightModelWeight w X E ≠ 0 ∧ E.discriminant ≠ 0 := by
  rw [nonsingularSupport, Finset.mem_filter]
  exact and_congr (ActualCompactUpper.heightModelWeight_support_finite w hw hX).mem_toFinset Iff.rfl

theorem weighted_hasSum (w : 𝓢(ℝ × ℝ, ℂ))
    (hw : HasCompactSupport (w : ℝ × ℝ → ℂ)) {X : ℝ} (hX : 0 < X)
    (f : ShortModel → ℂ) :
    HasSum (fun E : ShortModel => ActualCompactUpper.heightModelWeight w X E *
      (if E.discriminant ≠ 0 then f E else 0))
      (∑ E ∈ nonsingularSupport w hw X hX, ActualCompactUpper.heightModelWeight w X E * f E) := by
  let S := nonsingularSupport w hw X hX
  have hs : HasSum (fun E : ShortModel => ActualCompactUpper.heightModelWeight w X E *
      (if E.discriminant ≠ 0 then f E else 0))
      (∑ E ∈ S, ActualCompactUpper.heightModelWeight w X E *
        (if E.discriminant ≠ 0 then f E else 0)) := by
    apply hasSum_sum_of_ne_finset_zero
    intro E hE
    by_cases hΔ : E.discriminant ≠ 0
    · have hz : ActualCompactUpper.heightModelWeight w X E = 0 := by
        by_contra hne
        exact hE ((mem_nonsingularSupport w hw hX E).mpr ⟨hne, hΔ⟩)
      rw [hz, zero_mul]
    · simp only [hΔ, ite_false, mul_zero]
  have he : (∑ E ∈ S, ActualCompactUpper.heightModelWeight w X E *
      (if E.discriminant ≠ 0 then f E else 0)) =
        ∑ E ∈ S, ActualCompactUpper.heightModelWeight w X E * f E := by
    apply Finset.sum_congr rfl
    intro E hE
    rw [if_pos ((mem_nonsingularSupport w hw hX E).mp hE).2]
  rw [he] at hs
  exact hs

theorem weighted_tsum (w : 𝓢(ℝ × ℝ, ℂ))
    (hw : HasCompactSupport (w : ℝ × ℝ → ℂ)) {X : ℝ} (hX : 0 < X)
    (f : ShortModel → ℂ) :
    (∑' E : ShortModel, ActualCompactUpper.heightModelWeight w X E *
      (if E.discriminant ≠ 0 then f E else 0)) =
        ∑ E ∈ nonsingularSupport w hw X hX, ActualCompactUpper.heightModelWeight w X E * f E :=
  (weighted_hasSum w hw hX f).tsum_eq

theorem kernel_integrable (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (hw : HasCompactSupport (w : ℝ × ℝ → ℂ)) {X U : ℝ} (hX : 0 < X) (hU : 0 < U)
    (α : ℕ → ℂ) (hα : ∀ n, ‖α n‖ ≤ 1) :
    IntegrableOn (fun y : ℝ =>
      (∑' E : ShortModel, ActualCompactUpper.heightModelWeight w X E *
        (if E.discriminant ≠ 0 then formalWeightedPolynomial E.a E.b ⌊y⌋₊ α else 0)) *
          (exponentialKernel U y : ℂ)) (Ioi 1) := by
  simp_rw [weighted_tsum w hw hX]
  have hi : IntegrableOn (fun y : ℝ =>
      ∑ E ∈ nonsingularSupport w hw X hX,
        ActualCompactUpper.heightModelWeight w X E *
          (formalWeightedPolynomial E.a E.b ⌊y⌋₊ α * (exponentialKernel U y : ℂ))) (Ioi 1) :=
    integrable_finsetSum _ (fun E _ =>
      (formalPolynomial_kernel_integrable hH E.a E.b α hα hU).const_mul
        (ActualCompactUpper.heightModelWeight w X E))
  apply hi.congr
  exact Filter.Eventually.of_forall (fun y => by
    dsimp only
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro E _hE
    ring)

/-- The model sum is formed before the norm, preserving first-moment cancellation. -/
theorem smoothed_eq_kernel_integral (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (hw : HasCompactSupport (w : ℝ × ℝ → ℂ)) {X U : ℝ} (hX : 0 < X) (hU : 0 < U)
    (α : ℕ → ℂ) (hα : ∀ n, ‖α n‖ ≤ 1) :
    (∑' E : ShortModel, ActualCompactUpper.heightModelWeight w X E *
      (if E.discriminant ≠ 0 then formalSmoothedPolynomial E.a E.b α U else 0)) =
      ∫ y : ℝ in Ioi 1,
        (∑' E : ShortModel, ActualCompactUpper.heightModelWeight w X E *
          (if E.discriminant ≠ 0 then formalWeightedPolynomial E.a E.b ⌊y⌋₊ α else 0)) *
            (exponentialKernel U y : ℂ) := by
  simp_rw [weighted_tsum w hw hX]
  calc
    _ = ∑ E ∈ nonsingularSupport w hw X hX,
        ActualCompactUpper.heightModelWeight w X E *
          (∫ y : ℝ in Ioi 1,
            formalWeightedPolynomial E.a E.b ⌊y⌋₊ α * (exponentialKernel U y : ℂ)) := by
      apply Finset.sum_congr rfl
      intro E _hE
      rw [formalSmoothedPolynomial_eq_kernel_integral hH E.a E.b α hα hU]
    _ = ∫ y : ℝ in Ioi 1, ∑ E ∈ nonsingularSupport w hw X hX,
        ActualCompactUpper.heightModelWeight w X E *
          (formalWeightedPolynomial E.a E.b ⌊y⌋₊ α * (exponentialKernel U y : ℂ)) := by
      rw [integral_finsetSum _ (fun E _ =>
        (formalPolynomial_kernel_integrable hH E.a E.b α hα hU).const_mul
          (ActualCompactUpper.heightModelWeight w X E))]
      apply Finset.sum_congr rfl
      intro E _hE
      rw [integral_const_mul]
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun y => by
        dsimp only
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro E _hE
        ring)

theorem first_power_majorant_eq {X y : ℝ} (hX : 0 ≤ X) (hy : 0 < y)
    (η a b c : ℝ) :
    (X * y) ^ η * (1 + a * y + b * Real.sqrt y + c * y ^ (3 / 2 : ℝ)) =
      X ^ η * (y ^ η + a * y ^ (η + 1) + b * y ^ (η + 1 / 2) +
        c * y ^ (η + 3 / 2)) := by
  rw [Real.mul_rpow hX hy.le]
  simp only [Real.sqrt_eq_rpow, Real.rpow_add hy, Real.rpow_one]
  ring

theorem first_envelope_integrable {U η : ℝ} (hU : 0 < U) (hη : 0 < η) (a b c : ℝ) :
    IntegrableOn (fun y : ℝ => exponentialEnvelope U y *
      (y ^ η + a * y ^ (η + 1) + b * y ^ (η + 1 / 2) + c * y ^ (η + 3 / 2))) (Ioi 1) := by
  have h₀ := exponentialEnvelope_rpow_integrable_one hU hη
  have h₁ := exponentialEnvelope_rpow_integrable_one hU (by linarith : 0 < η + 1)
  have h₂ := exponentialEnvelope_rpow_integrable_one hU (by linarith : 0 < η + 1 / 2)
  have h₃ := exponentialEnvelope_rpow_integrable_one hU (by linarith : 0 < η + 3 / 2)
  apply (((h₀.add (h₁.const_mul a)).add (h₂.const_mul b)).add (h₃.const_mul c)).congr
  exact Filter.Eventually.of_forall (fun y => by simp only [Pi.add_apply]; ring)

theorem first_envelope_bound {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 0 < U →
      ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      (∫ y : ℝ in Ioi 1, exponentialEnvelope U y *
        (y ^ η + a * y ^ (η + 1) + b * y ^ (η + 1 / 2) + c * y ^ (η + 3 / 2))) ≤
          C * (U ^ η + a * U ^ (η + 1) + b * U ^ (η + 1 / 2) + c * U ^ (η + 3 / 2)) := by
  let r : Fin 4 → ℝ := ![η, η + 1, η + 1 / 2, η + 3 / 2]
  have hr : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 < r i := by
    intro i _hi
    fin_cases i <;> simp [r] <;> linarith
  obtain ⟨C, hC, hbound⟩ := exponentialEnvelope_finite_moment_bound Finset.univ r hr
  refine ⟨C, hC, ?_⟩
  intro U hU a b c ha hb hc
  have hcoeff : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      0 ≤ (![1, a, b, c] : Fin 4 → ℝ) i := by
    intro i _hi
    fin_cases i <;> simp [ha, hb, hc]
  have h := hbound U hU (![1, a, b, c] : Fin 4 → ℝ) hcoeff
  simpa [Fin.sum_univ_succ, r, add_assoc] using h

end RawSmoothedFirstMoment

/-- The nonsingular first moment for every real cutoff y >= 1, without
normalization. The natural-cutoff theorem covers floor(y)=1 as well. -/
theorem formalPolynomialNonsingularSum_height_ge_one
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) {η : ℝ} (hη : 0 < η)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ y : ℝ, 1 ≤ y →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      ‖∑' E : ShortModel, ActualCompactUpper.heightModelWeight w X E *
        (if E.discriminant ≠ 0 then formalWeightedPolynomial E.a E.b ⌊y⌋₊ α else 0)‖ ≤
        C * X ^ (5 / 6 : ℝ) * (X * y) ^ η *
          (1 + X ^ (-(2 / 3 : ℝ)) * y + X ^ (-(1 / 3 : ℝ)) * Real.sqrt y +
            X ^ (-(7 / 6 : ℝ)) * y ^ (3 / 2 : ℝ)) := by
  obtain ⟨C₀, hC₀, hfirst⟩ := formalPolynomialNonsingularAverage_height_bound poisson hMS hH hη w hw
  let k : ℝ := (4 : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt 27
  have hk : 0 < k := by dsimp only [k]; positivity
  refine ⟨C₀ / k, div_pos hC₀ hk, ?_⟩
  intro X hX y hy α hα
  have hXpos : 0 < X := by linarith
  have hy0 : 0 ≤ y := zero_le_one.trans hy
  have hN : 0 < ⌊y⌋₊ := Nat.lt_of_lt_of_le Nat.zero_lt_one ((Nat.one_le_floor_iff y).mpr hy)
  have hNy : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0
  have hpower : (X * (⌊y⌋₊ : ℝ)) ^ η ≤ (X * y) ^ η :=
    Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hNy hXpos.le) hη.le
  have hshape := PolynomialHeight.first_shape_mono hXpos.le (Nat.cast_nonneg ⌊y⌋₊) hNy
  have hb := (hfirst X hX ⌊y⌋₊ hN α hα).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hpower hC₀.le) hshape (by positivity) (by positivity))
  have hAB : 0 < (X / 4) ^ (1 / 3 : ℝ) * Real.sqrt (X / 27) := by positivity
  rw [formalPolynomialNonsingularAverage, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hAB] at hb
  have hbound := (div_le_iff₀ hAB).mp hb
  calc
    _ ≤ (C₀ * (X * y) ^ η *
        (1 + X ^ (-(2 / 3 : ℝ)) * y + X ^ (-(1 / 3 : ℝ)) * Real.sqrt y +
          X ^ (-(7 / 6 : ℝ)) * y ^ (3 / 2 : ℝ))) *
        ((X / 4) ^ (1 / 3 : ℝ) * Real.sqrt (X / 27)) := hbound
    _ = _ := by
      rw [ActualSmoothedMoment.height_normalization hXpos]
      dsimp only [k]
      ring

/-- The manuscript's eq:raw-smoothed on all nonsingular integer models.
The norm is taken after the full model sum, and C precedes X, U and alpha. -/
theorem formalSmoothedNonsingularSum_height_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) {η : ℝ} (hη : 0 < η)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ U : ℝ, 1 ≤ U →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      ‖∑' E : ShortModel, ActualCompactUpper.heightModelWeight w X E *
        (if E.discriminant ≠ 0 then formalSmoothedPolynomial E.a E.b α U else 0)‖ ≤
        C * X ^ (5 / 6 : ℝ) * (X * U) ^ η *
          (1 + X ^ (-(2 / 3 : ℝ)) * U + X ^ (-(1 / 3 : ℝ)) * Real.sqrt U +
            X ^ (-(7 / 6 : ℝ)) * U ^ (3 / 2 : ℝ)) := by
  obtain ⟨Cₚ, hCₚ, hpoly⟩ := formalPolynomialNonsingularSum_height_ge_one poisson hMS hH hη w hw
  obtain ⟨CΓ, hCΓ, hgamma⟩ := RawSmoothedFirstMoment.first_envelope_bound hη
  refine ⟨Cₚ * CΓ, mul_pos hCₚ hCΓ, ?_⟩
  intro X hX U hU α hα
  have hXpos : 0 < X := by linarith
  have hUpos : 0 < U := zero_lt_one.trans_le hU
  let Z : ℝ → ℂ := fun y =>
    ∑' E : ShortModel, ActualCompactUpper.heightModelWeight w X E *
      (if E.discriminant ≠ 0 then formalWeightedPolynomial E.a E.b ⌊y⌋₊ α else 0)
  let a : ℝ := X ^ (-(2 / 3 : ℝ))
  let b : ℝ := X ^ (-(1 / 3 : ℝ))
  let c : ℝ := X ^ (-(7 / 6 : ℝ))
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  let g : ℝ → ℝ := fun y => exponentialEnvelope U y *
    (y ^ η + a * y ^ (η + 1) + b * y ^ (η + 1 / 2) + c * y ^ (η + 3 / 2))
  let K : ℝ := Cₚ * X ^ (5 / 6 : ℝ) * X ^ η
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hF : IntegrableOn (fun y : ℝ => Z y * (exponentialKernel U y : ℂ)) (Ioi 1) :=
    RawSmoothedFirstMoment.kernel_integrable hH w hw hXpos hUpos α hα
  have hg : IntegrableOn g (Ioi 1) :=
    RawSmoothedFirstMoment.first_envelope_integrable hUpos hη a b c
  have hmono : (∫ y : ℝ in Ioi 1, ‖Z y * (exponentialKernel U y : ℂ)‖) ≤
      ∫ y : ℝ in Ioi 1, K * g y := by
    apply integral_mono_ae hF.norm (hg.const_mul K)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := zero_lt_one.trans hy
    have hp : ‖Z y‖ ≤ Cₚ * X ^ (5 / 6 : ℝ) * (X * y) ^ η *
        (1 + a * y + b * Real.sqrt y + c * y ^ (3 / 2 : ℝ)) := hpoly X hX y hy.le α hα
    have hker : exponentialKernel U y ≤ exponentialEnvelope U y :=
      exponentialKernel_le_paperEnvelope hUpos le_rfl hy0
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exponentialKernel_pos hUpos y)]
    calc
      _ ≤ (Cₚ * X ^ (5 / 6 : ℝ) * (X * y) ^ η *
          (1 + a * y + b * Real.sqrt y + c * y ^ (3 / 2 : ℝ))) * exponentialEnvelope U y :=
        mul_le_mul hp hker (exponentialKernel_nonneg hUpos y) (by positivity)
      _ = (Cₚ * X ^ (5 / 6 : ℝ)) * exponentialEnvelope U y *
          ((X * y) ^ η * (1 + a * y + b * Real.sqrt y + c * y ^ (3 / 2 : ℝ))) := by ring
      _ = K * g y := by
        rw [RawSmoothedFirstMoment.first_power_majorant_eq hXpos.le hy0 η a b c]
        dsimp only [K, g]
        ring
  rw [RawSmoothedFirstMoment.smoothed_eq_kernel_integral hH w hw hXpos hUpos α hα]
  calc
    _ ≤ ∫ y : ℝ in Ioi 1, ‖Z y * (exponentialKernel U y : ℂ)‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ y : ℝ in Ioi 1, K * g y := hmono
    _ = K * (∫ y : ℝ in Ioi 1, g y) := integral_const_mul K g
    _ ≤ K * (CΓ * (U ^ η + a * U ^ (η + 1) + b * U ^ (η + 1 / 2) + c * U ^ (η + 3 / 2))) :=
      mul_le_mul_of_nonneg_left (hgamma U hUpos a b c ha hb hc) hK
    _ = (Cₚ * CΓ) * X ^ (5 / 6 : ℝ) *
        (X ^ η * (U ^ η + a * U ^ (η + 1) + b * U ^ (η + 1 / 2) + c * U ^ (η + 3 / 2))) := by
      dsimp only [K]
      ring
    _ = _ := by
      rw [← RawSmoothedFirstMoment.first_power_majorant_eq hXpos.le hUpos η a b c]
      dsimp only [a, b, c]
      ring

#print axioms RawSmoothedFirstMoment.nonsingularSupport
#print axioms RawSmoothedFirstMoment.mem_nonsingularSupport
#print axioms RawSmoothedFirstMoment.weighted_hasSum
#print axioms RawSmoothedFirstMoment.weighted_tsum
#print axioms RawSmoothedFirstMoment.kernel_integrable
#print axioms RawSmoothedFirstMoment.smoothed_eq_kernel_integral
#print axioms RawSmoothedFirstMoment.first_power_majorant_eq
#print axioms RawSmoothedFirstMoment.first_envelope_integrable
#print axioms RawSmoothedFirstMoment.first_envelope_bound
#print axioms formalPolynomialNonsingularSum_height_ge_one
#print axioms formalSmoothedNonsingularSum_height_bound

end EllipticFirstMoment
