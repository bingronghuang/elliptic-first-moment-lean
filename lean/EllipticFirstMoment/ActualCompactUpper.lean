import EllipticFirstMoment.ActualSmoothedMoment
import EllipticFirstMoment.PolynomialNonsingularMoment

set_option autoImplicit false

/-!
# Varying-length moments on the actual compactly weighted primitive family

The original height weight has finite support by its exact fixed rescaling
to CompactModelWeight. The sum over every primitive nonsingular short model
is therefore an actual finite sum, for any model-dependent second factor.
The varying-length square and square-root bounds are then applied to this
precise support. All scales are the manuscript's (X/4)^(1/3), sqrt(X/27).

This file proves the compact-family specialization of eq:variable-tail
for X >= 2 and every V > 0. It does not assert an approximate functional
equation or the final central L-value upper bound. Compilation and review
of the printed axioms remain under root control.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

namespace ActualCompactUpper

/-- The actual manuscript weight, with the constants 4 and 27 retained. -/
noncomputable def heightModelWeight (w : 𝓢(ℝ × ℝ, ℂ)) (X : ℝ)
    (E : ShortModel) : ℂ :=
  w ((E.a : ℝ) / ((X / 4) ^ (1 / 3 : ℝ)), (E.b : ℝ) / Real.sqrt (X / 27))

theorem heightModelWeight_eq_scaled (w : 𝓢(ℝ × ℝ, ℂ)) {X : ℝ} (hX : 0 < X) :
    heightModelWeight w X =
      scaledModelWeight (scaledSchwartzTwo w
        ((4 : ℝ) ^ (1 / 3 : ℝ)) (Real.sqrt 27) (by positivity) (by positivity)) X := by
  funext E
  simp only [heightModelWeight, scaledModelWeight, scaledSchwartzTwo_apply]
  apply congrArg (w : ℝ × ℝ → ℂ)
  apply Prod.ext
  · dsimp only
    rw [Real.div_rpow hX.le (by norm_num), div_div_eq_mul_div]
    ring
  · dsimp only
    rw [Real.sqrt_div hX.le, Real.sqrt_eq_rpow, div_div_eq_mul_div]
    ring

theorem heightModelWeight_support_finite (w : 𝓢(ℝ × ℝ, ℂ))
    (hw : HasCompactSupport (w : ℝ × ℝ → ℂ)) {X : ℝ} (hX : 0 < X) :
    (Function.support (heightModelWeight w X)).Finite := by
  rw [heightModelWeight_eq_scaled w hX]
  exact scaledModelWeight_support_finite
    (PolynomialNonsingular.scaledSchwartzTwo_hasCompactSupport w hw
      ((4 : ℝ) ^ (1 / 3 : ℝ)) (Real.sqrt 27) (by positivity) (by positivity)) hX

/-- The exact nonzero-weight primitive nonsingular family. -/
noncomputable def compactPrimitiveModels (w : 𝓢(ℝ × ℝ, ℂ))
    (hw : HasCompactSupport (w : ℝ × ℝ → ℂ)) (X : ℝ) (hX : 0 < X) : Finset ShortModel :=
  (heightModelWeight_support_finite w hw hX).toFinset.filter
    (fun E => E.Primitive ∧ E.discriminant ≠ 0)

theorem mem_compactPrimitiveModels (w : 𝓢(ℝ × ℝ, ℂ))
    (hw : HasCompactSupport (w : ℝ × ℝ → ℂ)) {X : ℝ} (hX : 0 < X) (E : ShortModel) :
    E ∈ compactPrimitiveModels w hw X hX ↔
      heightModelWeight w X E ≠ 0 ∧ E.Primitive ∧ E.discriminant ≠ 0 := by
  rw [compactPrimitiveModels, Finset.mem_filter]
  exact and_congr (heightModelWeight_support_finite w hw hX).mem_toFinset Iff.rfl

/-- Finiteness gives a genuine HasSum for every weighted model function.
No bound or summability assumption on the second factor is required. -/
theorem compact_primitive_weighted_hasSum (w : 𝓢(ℝ × ℝ, ℂ))
    (hw : HasCompactSupport (w : ℝ × ℝ → ℂ)) {X : ℝ} (hX : 0 < X)
    (f : ShortModel → ℝ) :
    HasSum (fun E : ShortModel => if E.Primitive ∧ E.discriminant ≠ 0 then
      (heightModelWeight w X E).re * f E else 0)
      (∑ E ∈ compactPrimitiveModels w hw X hX, (heightModelWeight w X E).re * f E) := by
  let S := compactPrimitiveModels w hw X hX
  have hs : HasSum (fun E : ShortModel => if E.Primitive ∧ E.discriminant ≠ 0 then
      (heightModelWeight w X E).re * f E else 0)
      (∑ E ∈ S, if E.Primitive ∧ E.discriminant ≠ 0 then
        (heightModelWeight w X E).re * f E else 0) := by
    apply hasSum_sum_of_ne_finset_zero
    intro E hE
    by_cases hgood : E.Primitive ∧ E.discriminant ≠ 0
    · have hz : heightModelWeight w X E = 0 := by
        by_contra hne
        exact hE ((mem_compactPrimitiveModels w hw hX E).mpr ⟨hne, hgood⟩)
      simp only [hgood, ite_true, hz, Complex.zero_re, zero_mul, ite_self]
    · simp only [hgood, ite_false]
  have he : (∑ E ∈ S, if E.Primitive ∧ E.discriminant ≠ 0 then
      (heightModelWeight w X E).re * f E else 0) =
        ∑ E ∈ S, (heightModelWeight w X E).re * f E := by
    apply Finset.sum_congr rfl
    intro E hE
    rw [if_pos ((mem_compactPrimitiveModels w hw hX E).mp hE).2]
  rw [he] at hs
  exact hs

theorem compact_primitive_weighted_tsum (w : 𝓢(ℝ × ℝ, ℂ))
    (hw : HasCompactSupport (w : ℝ × ℝ → ℂ)) {X : ℝ} (hX : 0 < X)
    (f : ShortModel → ℝ) :
    (∑' E : ShortModel, if E.Primitive ∧ E.discriminant ≠ 0 then
      (heightModelWeight w X E).re * f E else 0) =
        ∑ E ∈ compactPrimitiveModels w hw X hX, (heightModelWeight w X E).re * f E :=
  (compact_primitive_weighted_hasSum w hw hX f).tsum_eq

end ActualCompactUpper

/-- The actual compactly supported full primitive family, with every
varying positive length at most V. The stronger (XV)^eta is retained. -/
theorem compact_actual_varyingLength_square_height_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) {η : ℝ} (hη : 0 < η)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ V : ℝ, 0 < V →
      ∀ T : ShortModel → ℝ,
        (∀ E : ShortModel, E.Primitive → E.discriminant ≠ 0 →
          ActualCompactUpper.heightModelWeight w X E ≠ 0 → 0 < T E) →
        (∀ E : ShortModel, E.Primitive → E.discriminant ≠ 0 →
          ActualCompactUpper.heightModelWeight w X E ≠ 0 → T E ≤ V) →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      (∑' E : ShortModel, if E.Primitive ∧ E.discriminant ≠ 0 then
        (ActualCompactUpper.heightModelWeight w X E).re *
          ‖actualSmoothedPolynomial E α (T E)‖ ^ 2 else 0) ≤
        C * X ^ (5 / 6 : ℝ) * (X * V) ^ η *
          (1 + X ^ (-(2 / 3 : ℝ)) * V ^ 2 + X ^ (-(1 / 3 : ℝ)) * V +
            X ^ (-(7 / 6 : ℝ)) * V ^ 3) := by
  obtain ⟨C, hC, hbound⟩ := actual_varyingLength_square_height_bound poisson hMS hH hη w hw hw0
  refine ⟨C, hC, ?_⟩
  intro X hX V hV T hT hTV α hα
  have hXpos : 0 < X := by linarith
  let S := ActualCompactUpper.compactPrimitiveModels w hc X hXpos
  have hS : ∀ E ∈ S, E.Primitive ∧ E.discriminant ≠ 0 :=
    fun E hE => ((ActualCompactUpper.mem_compactPrimitiveModels w hc hXpos E).mp hE).2
  have hW : ∀ E ∈ S, ActualCompactUpper.heightModelWeight w X E ≠ 0 :=
    fun E hE => ((ActualCompactUpper.mem_compactPrimitiveModels w hc hXpos E).mp hE).1
  rw [ActualCompactUpper.compact_primitive_weighted_tsum w hc hXpos]
  exact hbound X hX V hV S hS T
    (fun E hE => hT E (hS E hE).1 (hS E hE).2 (hW E hE))
    (fun E hE => hTV E (hS E hE).1 (hS E hE).2 (hW E hE)) α hα

/-- The full compact-family form of eq:variable-tail, including V < 1.
The support is proved finite and the constant precedes X, V, T and alpha. -/
theorem compact_actual_varyingLength_sqrt_height_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) {η : ℝ} (hη : 0 < η)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ V : ℝ, 0 < V →
      ∀ T : ShortModel → ℝ,
        (∀ E : ShortModel, E.Primitive → E.discriminant ≠ 0 →
          ActualCompactUpper.heightModelWeight w X E ≠ 0 → 0 < T E) →
        (∀ E : ShortModel, E.Primitive → E.discriminant ≠ 0 →
          ActualCompactUpper.heightModelWeight w X E ≠ 0 → T E ≤ V) →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      Real.sqrt (∑' E : ShortModel, if E.Primitive ∧ E.discriminant ≠ 0 then
        (ActualCompactUpper.heightModelWeight w X E).re *
          ‖actualSmoothedPolynomial E α (T E)‖ ^ 2 else 0) ≤
        C * X ^ (5 / 12 : ℝ) * (X * (1 + V)) ^ η *
          (1 + X ^ (-(1 / 3 : ℝ)) * V + X ^ (-(1 / 6 : ℝ)) * Real.sqrt V +
            X ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ :=
    actual_varyingLength_sqrt_height_bound_one_add poisson hMS hH hη w hw hw0
  refine ⟨C, hC, ?_⟩
  intro X hX V hV T hT hTV α hα
  have hXpos : 0 < X := by linarith
  let S := ActualCompactUpper.compactPrimitiveModels w hc X hXpos
  have hS : ∀ E ∈ S, E.Primitive ∧ E.discriminant ≠ 0 :=
    fun E hE => ((ActualCompactUpper.mem_compactPrimitiveModels w hc hXpos E).mp hE).2
  have hW : ∀ E ∈ S, ActualCompactUpper.heightModelWeight w X E ≠ 0 :=
    fun E hE => ((ActualCompactUpper.mem_compactPrimitiveModels w hc hXpos E).mp hE).1
  rw [ActualCompactUpper.compact_primitive_weighted_tsum w hc hXpos]
  exact hbound X hX V hV S hS T
    (fun E hE => hT E (hS E hE).1 (hS E hE).2 (hW E hE))
    (fun E hE => hTV E (hS E hE).1 (hS E hE).2 (hW E hE)) α hα

#print axioms ActualCompactUpper.heightModelWeight
#print axioms ActualCompactUpper.heightModelWeight_eq_scaled
#print axioms ActualCompactUpper.heightModelWeight_support_finite
#print axioms ActualCompactUpper.compactPrimitiveModels
#print axioms ActualCompactUpper.mem_compactPrimitiveModels
#print axioms ActualCompactUpper.compact_primitive_weighted_hasSum
#print axioms ActualCompactUpper.compact_primitive_weighted_tsum
#print axioms compact_actual_varyingLength_square_height_bound
#print axioms compact_actual_varyingLength_sqrt_height_bound

end EllipticFirstMoment
