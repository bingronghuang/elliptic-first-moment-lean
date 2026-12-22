import EllipticFirstMoment.ActualVaryingSmoothing
import EllipticFirstMoment.PolynomialSubsetMoment
import EllipticFirstMoment.ExponentialMoments
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

/-!
# Actual polynomial moments with varying positive smoothing lengths

The finite primitive nonsingular model sum is bounded using its actual
formal-polynomial envelope. The natural-cutoff subset theorem applies to
floor(y) for every y > 1. Both sides of the ensuing integral comparison
are proved integrable. Four positive Gamma moments treat every V > 0,
including V < 1, with constants chosen before all varying data.

The square-root conclusion first uses twice the requested small exponent.
It therefore retains the full range XV < 1. No polynomial moment, kernel
estimate or integrability statement is an additional premise. The only
named classical inputs are Poisson, the Dirichlet mean square and Hasse.
The source awaits root-controlled compilation and review of the printed axioms.
-/

namespace EllipticFirstMoment

open MeasureTheory Set
open scoped BigOperators Classical SchwartzMap

namespace ActualSmoothedMoment

def modelEmbedding : ShortModel ↪ ℤ × ℤ :=
  ⟨fun E => (E.a, E.b), fun E F h =>
    ShortModel.ext (congrArg Prod.fst h) (congrArg Prod.snd h)⟩

theorem height_normalization {X : ℝ} (hX : 0 < X) :
    (X / 4) ^ (1 / 3 : ℝ) * Real.sqrt (X / 27) =
      X ^ (5 / 6 : ℝ) / ((4 : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt 27) := by
  have hproduct : X ^ (1 / 3 : ℝ) * Real.sqrt X = X ^ (5 / 6 : ℝ) := by
    rw [Real.sqrt_eq_rpow, model_scales_product hX]
  rw [Real.div_rpow hX.le (by norm_num), Real.sqrt_div hX.le,
    div_mul_div_comm, hproduct]

theorem power_majorant_eq {X y : ℝ} (hX : 0 ≤ X) (hy : 0 < y)
    (η a b c : ℝ) :
    (X * y) ^ η * (1 + a * y ^ 2 + b * y + c * y ^ 3) =
      X ^ η * (y ^ η + a * y ^ (η + 2) + b * y ^ (η + 1) + c * y ^ (η + 3)) := by
  rw [Real.mul_rpow hX hy.le]
  simp only [Real.rpow_add hy, Real.rpow_ofNat, Real.rpow_one]
  ring

theorem four_term_envelope_integrable {V η : ℝ} (hV : 0 < V) (hη : 0 < η)
    (a b c : ℝ) :
    IntegrableOn (fun y : ℝ => exponentialEnvelope V y *
      (y ^ η + a * y ^ (η + 2) + b * y ^ (η + 1) + c * y ^ (η + 3))) (Ioi 1) := by
  have h₀ := exponentialEnvelope_rpow_integrable_one hV hη
  have h₂ := exponentialEnvelope_rpow_integrable_one hV (by linarith : 0 < η + 2)
  have h₁ := exponentialEnvelope_rpow_integrable_one hV (by linarith : 0 < η + 1)
  have h₃ := exponentialEnvelope_rpow_integrable_one hV (by linarith : 0 < η + 3)
  apply (((h₀.add (h₂.const_mul a)).add (h₁.const_mul b)).add (h₃.const_mul c)).congr
  exact Filter.Eventually.of_forall (fun y => by simp only [Pi.add_apply]; ring)

/-- One constant for the four positive Gamma moments, before the length
and all nonnegative coefficients. -/
theorem four_term_envelope_bound {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ V : ℝ, 0 < V →
      ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      (∫ y : ℝ in Ioi 1, exponentialEnvelope V y *
        (y ^ η + a * y ^ (η + 2) + b * y ^ (η + 1) + c * y ^ (η + 3))) ≤
          C * (V ^ η + a * V ^ (η + 2) + b * V ^ (η + 1) + c * V ^ (η + 3)) := by
  let r : Fin 4 → ℝ := ![η, η + 2, η + 1, η + 3]
  have hr : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 < r i := by
    intro i _hi
    fin_cases i <;> simp [r] <;> linarith
  obtain ⟨C, hC, hbound⟩ := exponentialEnvelope_finite_moment_bound Finset.univ r hr
  refine ⟨C, hC, ?_⟩
  intro V hV a b c ha hb hc
  have hcoeff : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      0 ≤ (![1, a, b, c] : Fin 4 → ℝ) i := by
    intro i _hi
    fin_cases i <;> simp [ha, hb, hc]
  have h := hbound V hV (![1, a, b, c] : Fin 4 → ℝ) hcoeff
  simpa [Fin.sum_univ_succ, r, add_assoc] using h

theorem square_shape_le {X V : ℝ} (hX : 0 < X) (hV : 0 < V) :
    1 + X ^ (-(2 / 3 : ℝ)) * V ^ 2 + X ^ (-(1 / 3 : ℝ)) * V +
        X ^ (-(7 / 6 : ℝ)) * V ^ 3 ≤
      (1 + X ^ (-(1 / 3 : ℝ)) * V + X ^ (-(1 / 6 : ℝ)) * Real.sqrt V +
        X ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ)) ^ 2 := by
  have ha : 0 ≤ X ^ (-(1 / 3 : ℝ)) * V := by positivity
  have hb : 0 ≤ X ^ (-(1 / 6 : ℝ)) * Real.sqrt V := by positivity
  have hc : 0 ≤ X ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ) := by positivity
  have ha2 : (X ^ (-(1 / 3 : ℝ)) * V) ^ 2 =
      X ^ (-(2 / 3 : ℝ)) * V ^ 2 := by
    rw [mul_pow, ← Real.rpow_mul_natCast hX.le]
    norm_num
  have hb2 : (X ^ (-(1 / 6 : ℝ)) * Real.sqrt V) ^ 2 =
      X ^ (-(1 / 3 : ℝ)) * V := by
    rw [mul_pow, Real.sq_sqrt hV.le, ← Real.rpow_mul_natCast hX.le]
    norm_num
  have hc2 : (X ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ)) ^ 2 =
      X ^ (-(7 / 6 : ℝ)) * V ^ 3 := by
    rw [mul_pow, ← Real.rpow_mul_natCast hX.le, ← Real.rpow_mul_natCast hV.le]
    norm_num
  have hs : 1 + (X ^ (-(1 / 3 : ℝ)) * V) ^ 2 +
      (X ^ (-(1 / 6 : ℝ)) * Real.sqrt V) ^ 2 +
      (X ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ)) ^ 2 ≤
        (1 + X ^ (-(1 / 3 : ℝ)) * V + X ^ (-(1 / 6 : ℝ)) * Real.sqrt V +
          X ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ)) ^ 2 := by
    nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg hb hc]
  simpa only [ha2, hb2, hc2] using hs

end ActualSmoothedMoment

/-- The actual finite ShortModel square sum for every real cutoff y >= 1.
The subset and normalization are handled here, with no primitivity premise. -/
theorem formalPolynomialSquare_model_subset_height_ge_one
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) {η : ℝ} (hη : 0 < η)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ y : ℝ, 1 ≤ y →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) → ∀ S : Finset ShortModel,
      (∑ E ∈ S,
        (w ((E.a : ℝ) / ((X / 4) ^ (1 / 3 : ℝ)),
          (E.b : ℝ) / Real.sqrt (X / 27))).re *
          ‖formalWeightedPolynomial E.a E.b ⌊y⌋₊ α‖ ^ 2) ≤
        C * X ^ (5 / 6 : ℝ) * (X * y) ^ η *
          (1 + X ^ (-(2 / 3 : ℝ)) * y ^ 2 + X ^ (-(1 / 3 : ℝ)) * y +
            X ^ (-(7 / 6 : ℝ)) * y ^ 3) := by
  obtain ⟨C₀, hC₀, hsubset⟩ :=
    formalPolynomialSquareSubsetAverage_height_bound poisson hMS hH hη w hw hw0
  let k : ℝ := (4 : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt 27
  have hk : 0 < k := by dsimp only [k]; positivity
  refine ⟨C₀ / k, div_pos hC₀ hk, ?_⟩
  intro X hX y hy α hα S
  have hXpos : 0 < X := by linarith
  have hy0 : 0 ≤ y := zero_le_one.trans hy
  have hN : 0 < ⌊y⌋₊ := Nat.lt_of_lt_of_le Nat.zero_lt_one ((Nat.one_le_floor_iff y).mpr hy)
  have hNy : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0
  have hpower : (X * (⌊y⌋₊ : ℝ)) ^ η ≤ (X * y) ^ η :=
    Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hNy hXpos.le) hη.le
  have hshape := PolynomialHeight.second_shape_mono hXpos.le (Nat.cast_nonneg ⌊y⌋₊) hNy
  have hb := hsubset X hX ⌊y⌋₊ hN α hα (S.map ActualSmoothedMoment.modelEmbedding)
  simp only [Finset.sum_map, ActualSmoothedMoment.modelEmbedding] at hb
  have hnorm := hb.trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hpower hC₀.le) hshape (by positivity) (by positivity))
  have hAB : 0 < (X / 4) ^ (1 / 3 : ℝ) * Real.sqrt (X / 27) := by positivity
  have hbound := (div_le_iff₀ hAB).mp hnorm
  calc
    _ ≤ (C₀ * (X * y) ^ η *
        (1 + X ^ (-(2 / 3 : ℝ)) * y ^ 2 + X ^ (-(1 / 3 : ℝ)) * y +
          X ^ (-(7 / 6 : ℝ)) * y ^ 3)) *
        ((X / 4) ^ (1 / 3 : ℝ) * Real.sqrt (X / 27)) := hbound
    _ = _ := by
      rw [ActualSmoothedMoment.height_normalization hXpos]
      dsimp only [k]
      ring

/-- The actual varying-length square moment, uniform for all V > 0.
The four Gamma moments and both integrability conditions are discharged. -/
theorem actual_varyingLength_square_height_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) {η : ℝ} (hη : 0 < η)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ V : ℝ, 0 < V →
      ∀ S : Finset ShortModel, (∀ E ∈ S, E.Primitive ∧ E.discriminant ≠ 0) →
      ∀ T : ShortModel → ℝ, (∀ E ∈ S, 0 < T E) → (∀ E ∈ S, T E ≤ V) →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      (∑ E ∈ S,
        (w ((E.a : ℝ) / ((X / 4) ^ (1 / 3 : ℝ)),
          (E.b : ℝ) / Real.sqrt (X / 27))).re *
          ‖actualSmoothedPolynomial E α (T E)‖ ^ 2) ≤
        C * X ^ (5 / 6 : ℝ) * (X * V) ^ η *
          (1 + X ^ (-(2 / 3 : ℝ)) * V ^ 2 + X ^ (-(1 / 3 : ℝ)) * V +
            X ^ (-(7 / 6 : ℝ)) * V ^ 3) := by
  obtain ⟨Cₚ, hCₚ, hpoly⟩ :=
    formalPolynomialSquare_model_subset_height_ge_one poisson hMS hH hη w hw hw0
  obtain ⟨CΓ, hCΓ, hgamma⟩ := ActualSmoothedMoment.four_term_envelope_bound hη
  refine ⟨Cₚ * CΓ, mul_pos hCₚ hCΓ, ?_⟩
  intro X hX V hV S hS T hT hTV α hα
  have hXpos : 0 < X := by linarith
  let W : ShortModel → ℝ := fun E =>
    (w ((E.a : ℝ) / ((X / 4) ^ (1 / 3 : ℝ)),
      (E.b : ℝ) / Real.sqrt (X / 27))).re
  let Z : ℝ → ℝ := fun y =>
    ∑ E ∈ S, W E * ‖formalWeightedPolynomial E.a E.b ⌊y⌋₊ α‖ ^ 2
  let a : ℝ := X ^ (-(2 / 3 : ℝ))
  let b : ℝ := X ^ (-(1 / 3 : ℝ))
  let c : ℝ := X ^ (-(7 / 6 : ℝ))
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  let g : ℝ → ℝ := fun y => exponentialEnvelope V y *
    (y ^ η + a * y ^ (η + 2) + b * y ^ (η + 1) + c * y ^ (η + 3))
  let K : ℝ := Cₚ * X ^ (5 / 6 : ℝ) * X ^ η
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hf : IntegrableOn (fun y => exponentialEnvelope V y * Z y) (Ioi 1) :=
    formalPolynomial_finite_envelope_integrable hH S W α hα hV
  have hg : IntegrableOn g (Ioi 1) :=
    ActualSmoothedMoment.four_term_envelope_integrable hV hη a b c
  have hmono : (∫ y : ℝ in Ioi 1, exponentialEnvelope V y * Z y) ≤
      ∫ y : ℝ in Ioi 1, K * g y := by
    apply integral_mono_ae hf (hg.const_mul K)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := zero_lt_one.trans hy
    have hEnv : 0 ≤ exponentialEnvelope V y := by unfold exponentialEnvelope; positivity
    have hp : Z y ≤ Cₚ * X ^ (5 / 6 : ℝ) * (X * y) ^ η *
        (1 + a * y ^ 2 + b * y + c * y ^ 3) := hpoly X hX y hy.le α hα S
    calc
      _ ≤ exponentialEnvelope V y * (Cₚ * X ^ (5 / 6 : ℝ) * (X * y) ^ η *
          (1 + a * y ^ 2 + b * y + c * y ^ 3)) := mul_le_mul_of_nonneg_left hp hEnv
      _ = (Cₚ * X ^ (5 / 6 : ℝ)) * exponentialEnvelope V y *
          ((X * y) ^ η * (1 + a * y ^ 2 + b * y + c * y ^ 3)) := by ring
      _ = K * g y := by
        rw [ActualSmoothedMoment.power_majorant_eq hXpos.le hy0 η a b c]
        dsimp only [K, g]
        ring
  calc
    _ ≤ ∫ y : ℝ in Ioi 1, exponentialEnvelope V y * Z y :=
      actual_varyingLength_sum_sq_le_formal_envelope hH S hS α hα T W hT hTV
        (fun E _hE => hw0 _)
    _ ≤ ∫ y : ℝ in Ioi 1, K * g y := hmono
    _ = K * (∫ y : ℝ in Ioi 1, g y) := integral_const_mul K g
    _ ≤ K * (CΓ * (V ^ η + a * V ^ (η + 2) + b * V ^ (η + 1) + c * V ^ (η + 3))) :=
      mul_le_mul_of_nonneg_left (hgamma V hV a b c ha hb hc) hK
    _ = (Cₚ * CΓ) * X ^ (5 / 6 : ℝ) *
        (X ^ η * (V ^ η + a * V ^ (η + 2) + b * V ^ (η + 1) + c * V ^ (η + 3))) := by
      dsimp only [K]
      ring
    _ = _ := by
      rw [← ActualSmoothedMoment.power_majorant_eq hXpos.le hV η a b c]
      dsimp only [a, b, c]
      ring

/-- The stronger square-root estimate with (XV)^eta. Applying the square
bound at 2 eta is necessary to retain the range XV < 1. -/
theorem actual_varyingLength_sqrt_height_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) {η : ℝ} (hη : 0 < η)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ V : ℝ, 0 < V →
      ∀ S : Finset ShortModel, (∀ E ∈ S, E.Primitive ∧ E.discriminant ≠ 0) →
      ∀ T : ShortModel → ℝ, (∀ E ∈ S, 0 < T E) → (∀ E ∈ S, T E ≤ V) →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      Real.sqrt (∑ E ∈ S,
        (w ((E.a : ℝ) / ((X / 4) ^ (1 / 3 : ℝ)),
          (E.b : ℝ) / Real.sqrt (X / 27))).re *
          ‖actualSmoothedPolynomial E α (T E)‖ ^ 2) ≤
        C * X ^ (5 / 12 : ℝ) * (X * V) ^ η *
          (1 + X ^ (-(1 / 3 : ℝ)) * V + X ^ (-(1 / 6 : ℝ)) * Real.sqrt V +
            X ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := actual_varyingLength_square_height_bound
    poisson hMS hH (by positivity : 0 < 2 * η) w hw hw0
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, ?_⟩
  intro X hX V hV S hS T hT hTV α hα
  have hXpos : 0 < X := by linarith
  have hbase := hbound X hX V hV S hS T hT hTV α hα
  have hshape := ActualSmoothedMoment.square_shape_le hXpos hV
  have hheight : (X ^ (5 / 12 : ℝ)) ^ 2 = X ^ (5 / 6 : ℝ) := by
    rw [← Real.rpow_mul_natCast hXpos.le]
    norm_num
  have hpower : ((X * V) ^ η) ^ 2 = (X * V) ^ (2 * η) := by
    rw [← Real.rpow_mul_natCast (mul_pos hXpos hV).le]
    norm_num only [Nat.cast_ofNat]
    congr 1 <;> ring
  have hfactor : (Real.sqrt C * X ^ (5 / 12 : ℝ) * (X * V) ^ η) ^ 2 =
      C * X ^ (5 / 6 : ℝ) * (X * V) ^ (2 * η) := by
    simp only [mul_pow, Real.sq_sqrt hC.le, hheight, hpower]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, hfactor]
  exact hbase.trans (mul_le_mul_of_nonneg_left hshape (by positivity))

/-- The finite-family form of the manuscript's eq:variable-tail. Every
constant is fixed before X, V, the family, its varying lengths and alpha. -/
theorem actual_varyingLength_sqrt_height_bound_one_add
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) {η : ℝ} (hη : 0 < η)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ V : ℝ, 0 < V →
      ∀ S : Finset ShortModel, (∀ E ∈ S, E.Primitive ∧ E.discriminant ≠ 0) →
      ∀ T : ShortModel → ℝ, (∀ E ∈ S, 0 < T E) → (∀ E ∈ S, T E ≤ V) →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      Real.sqrt (∑ E ∈ S,
        (w ((E.a : ℝ) / ((X / 4) ^ (1 / 3 : ℝ)),
          (E.b : ℝ) / Real.sqrt (X / 27))).re *
          ‖actualSmoothedPolynomial E α (T E)‖ ^ 2) ≤
        C * X ^ (5 / 12 : ℝ) * (X * (1 + V)) ^ η *
          (1 + X ^ (-(1 / 3 : ℝ)) * V + X ^ (-(1 / 6 : ℝ)) * Real.sqrt V +
            X ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := actual_varyingLength_sqrt_height_bound poisson hMS hH hη w hw hw0
  refine ⟨C, hC, ?_⟩
  intro X hX V hV S hS T hT hTV α hα
  have hXpos : 0 < X := by linarith
  have hpower : (X * V) ^ η ≤ (X * (1 + V)) ^ η :=
    Real.rpow_le_rpow (mul_pos hXpos hV).le
      (mul_le_mul_of_nonneg_left (by linarith : V ≤ 1 + V) hXpos.le) hη.le
  exact (hbound X hX V hV S hS T hT hTV α hα).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpower (by positivity)) (by positivity))

#print axioms ActualSmoothedMoment.modelEmbedding
#print axioms ActualSmoothedMoment.height_normalization
#print axioms ActualSmoothedMoment.power_majorant_eq
#print axioms ActualSmoothedMoment.four_term_envelope_integrable
#print axioms ActualSmoothedMoment.four_term_envelope_bound
#print axioms ActualSmoothedMoment.square_shape_le
#print axioms formalPolynomialSquare_model_subset_height_ge_one
#print axioms actual_varyingLength_square_height_bound
#print axioms actual_varyingLength_sqrt_height_bound
#print axioms actual_varyingLength_sqrt_height_bound_one_add

end EllipticFirstMoment
