import EllipticFirstMoment.ActualExponentialTruncation
import EllipticFirstMoment.PartialSumComplexIntegrability
import EllipticFirstMoment.PolynomialSquareReindex
import EllipticFirstMoment.CompactModelWeight

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Actual elliptic coefficients in varying-length smoothing

The cumulative sums are identified with the manuscript's actual formal
polynomials, including the positive-index cutoff floor(y). The actual
Euler coefficients agree on primitive nonsingular models. Their proved
coefficient bound supplies all summability and integrability hypotheses
in partial summation and weighted Cauchy.

The final compact-weight inequality is eq:variable-tail-integral before
inserting the polynomial second moment. It enlarges the primitive family
to all integral short models. Only the classical Hasse point-count input
is retained; no polynomial moment or analytic integrability is assumed.

New source awaiting root-controlled compilation and axiom audit.
-/

namespace EllipticFirstMoment

open MeasureTheory Set
open scoped BigOperators Classical

/-- The exact positive-index reindexing used by cumulative sums. -/
theorem sum_range_succ_eq_sum_Icc_one {R : Type*} [AddCommMonoid R]
    (f : ℕ → R) (N : ℕ) :
    (∑ n ∈ Finset.range N, f (n + 1)) = ∑ n ∈ Finset.Icc 1 N, f n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega), ih]

theorem formalCentralCumulative_eq_polynomial (a b : ℤ) (α : ℕ → ℂ) (y : ℝ) :
    complexCumulativeSum (fun n => formalTwistedCentralCoefficient a b α (n + 1)) y =
      formalWeightedPolynomial a b ⌊y⌋₊ α := by
  rw [complexCumulativeSum, sum_range_succ_eq_sum_Icc_one]
  unfold formalWeightedPolynomial
  apply Finset.sum_congr rfl
  intro n hn
  unfold formalTwistedCentralCoefficient
  ring

theorem formalCentralCoefficient_succ_norm_bound (hH : PrimeCubicHasseInput)
    (a b : ℤ) (α : ℕ → ℂ) (hα : ∀ n, ‖α n‖ ≤ 1) (n : ℕ) :
    ‖formalTwistedCentralCoefficient a b α (n + 1)‖ ≤
      (1 : ℝ) * ((n : ℝ) + 1) ^ (1 : ℕ) := by
  simpa only [Nat.cast_add, Nat.cast_one, pow_one, one_mul] using
    formalTwistedCentralCoefficient_norm_le hH a b α hα (n + 1)

noncomputable def formalSmoothedPolynomial (a b : ℤ) (α : ℕ → ℂ) (T : ℝ) : ℂ :=
  ∑' n : ℕ, formalTwistedCentralCoefficient a b α n *
    (Real.exp (-(2 * Real.pi * (n : ℝ) / T)) : ℂ)

noncomputable def actualSmoothedPolynomial (E : ShortModel) (α : ℕ → ℂ) (T : ℝ) : ℂ :=
  ∑' n : ℕ, ((E.curve.LFunction n : ℂ) / (n : ℂ)) * α n *
    (Real.exp (-(2 * Real.pi * (n : ℝ) / T)) : ℂ)

theorem formalSmoothedPolynomial_eq_actual (E : ShortModel)
    (hE : E.Primitive) (hΔ : E.discriminant ≠ 0) (α : ℕ → ℂ) (T : ℝ) :
    formalSmoothedPolynomial E.a E.b α T = actualSmoothedPolynomial E α T := by
  simp only [formalSmoothedPolynomial, actualSmoothedPolynomial,
    formalTwistedCentralCoefficient_eq_actual E hE hΔ]

/-- Summability is proved before removing the zero term. -/
theorem formalSmoothedPolynomial_eq_succ_tsum (hH : PrimeCubicHasseInput)
    (a b : ℤ) (α : ℕ → ℂ) (hα : ∀ n, ‖α n‖ ≤ 1) {T : ℝ} (hT : 0 < T) :
    formalSmoothedPolynomial a b α T =
      ∑' n : ℕ, formalTwistedCentralCoefficient a b α (n + 1) *
        (Real.exp (-(2 * Real.pi * ((n : ℝ) + 1) / T)) : ℂ) := by
  have hs := summable_complex_exponential_of_polynomial_bound hT
    (fun n => formalTwistedCentralCoefficient a b α (n + 1)) 1 1
    (formalCentralCoefficient_succ_norm_bound hH a b α hα)
  have hs' : Summable (fun n : ℕ => formalTwistedCentralCoefficient a b α (n + 1) *
      (Real.exp (-(2 * Real.pi * ((n + 1 : ℕ) : ℝ) / T)) : ℂ)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hs
  unfold formalSmoothedPolynomial
  rw [tsum_eq_zero_add' hs', formalTwistedCentralCoefficient_zero, zero_mul, zero_add]
  simp only [Nat.cast_add, Nat.cast_one]

theorem formalPolynomial_kernel_integrable (hH : PrimeCubicHasseInput)
    (a b : ℤ) (α : ℕ → ℂ) (hα : ∀ n, ‖α n‖ ≤ 1) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun y : ℝ =>
      formalWeightedPolynomial a b ⌊y⌋₊ α * (exponentialKernel T y : ℂ)) (Ioi 1) := by
  simpa only [formalCentralCumulative_eq_polynomial] using
    complexCumulativeSum_kernel_integrable_of_polynomial_bound hT
      (fun n => formalTwistedCentralCoefficient a b α (n + 1)) 1 1
      (formalCentralCoefficient_succ_norm_bound hH a b α hα)

theorem formalPolynomial_norm_sq_envelope_integrable (hH : PrimeCubicHasseInput)
    (a b : ℤ) (α : ℕ → ℂ) (hα : ∀ n, ‖α n‖ ≤ 1) {V : ℝ} (hV : 0 < V) :
    IntegrableOn (fun y : ℝ =>
      ‖formalWeightedPolynomial a b ⌊y⌋₊ α‖ ^ 2 * exponentialEnvelope V y) (Ioi 1) := by
  simpa only [formalCentralCumulative_eq_polynomial] using
    complexCumulativeSum_norm_sq_envelope_integrable_of_polynomial_bound hV
      (fun n => formalTwistedCentralCoefficient a b α (n + 1)) 1 1
      (formalCentralCoefficient_succ_norm_bound hH a b α hα)

/-- The manuscript's actual formal partial-summation identity. -/
theorem formalSmoothedPolynomial_eq_kernel_integral (hH : PrimeCubicHasseInput)
    (a b : ℤ) (α : ℕ → ℂ) (hα : ∀ n, ‖α n‖ ≤ 1) {T : ℝ} (hT : 0 < T) :
    formalSmoothedPolynomial a b α T =
      ∫ y : ℝ in Ioi 1,
        formalWeightedPolynomial a b ⌊y⌋₊ α * (exponentialKernel T y : ℂ) := by
  rw [formalSmoothedPolynomial_eq_succ_tsum hH a b α hα hT]
  simpa only [formalCentralCumulative_eq_polynomial] using
    complex_exponential_tsum_eq_integral_of_polynomial_bound hT
      (fun n => formalTwistedCentralCoefficient a b α (n + 1)) 1 1
      (formalCentralCoefficient_succ_norm_bound hH a b α hα)

theorem actualSmoothedPolynomial_eq_formal_kernel_integral (hH : PrimeCubicHasseInput)
    (E : ShortModel) (hE : E.Primitive) (hΔ : E.discriminant ≠ 0)
    (α : ℕ → ℂ) (hα : ∀ n, ‖α n‖ ≤ 1) {T : ℝ} (hT : 0 < T) :
    actualSmoothedPolynomial E α T =
      ∫ y : ℝ in Ioi 1,
        formalWeightedPolynomial E.a E.b ⌊y⌋₊ α * (exponentialKernel T y : ℂ) := by
  rw [← formalSmoothedPolynomial_eq_actual E hE hΔ]
  exact formalSmoothedPolynomial_eq_kernel_integral hH E.a E.b α hα hT

theorem formalSmoothedPolynomial_norm_sq_le_envelope (hH : PrimeCubicHasseInput)
    (a b : ℤ) (α : ℕ → ℂ) (hα : ∀ n, ‖α n‖ ≤ 1)
    {T V : ℝ} (hT : 0 < T) (hTV : T ≤ V) :
    ‖formalSmoothedPolynomial a b α T‖ ^ 2 ≤
      ∫ y : ℝ in Ioi 1,
        ‖formalWeightedPolynomial a b ⌊y⌋₊ α‖ ^ 2 * exponentialEnvelope V y := by
  rw [formalSmoothedPolynomial_eq_succ_tsum hH a b α hα hT]
  simpa only [formalCentralCumulative_eq_polynomial] using
    complex_exponential_tsum_norm_sq_le_envelope_of_polynomial_bound hT hTV
      (fun n => formalTwistedCentralCoefficient a b α (n + 1)) 1 1
      (formalCentralCoefficient_succ_norm_bound hH a b α hα)

theorem actual_varyingLength_sum_sq_le_formal_envelope (hH : PrimeCubicHasseInput)
    (S : Finset ShortModel)
    (hS : ∀ E ∈ S, E.Primitive ∧ E.discriminant ≠ 0)
    (α : ℕ → ℂ) (hα : ∀ n, ‖α n‖ ≤ 1)
    (T W : ShortModel → ℝ) {V : ℝ}
    (hT : ∀ E ∈ S, 0 < T E) (hTV : ∀ E ∈ S, T E ≤ V)
    (hW : ∀ E ∈ S, 0 ≤ W E) :
    (∑ E ∈ S, W E * ‖actualSmoothedPolynomial E α (T E)‖ ^ 2) ≤
      ∫ y : ℝ in Ioi 1, exponentialEnvelope V y *
        (∑ E ∈ S, W E * ‖formalWeightedPolynomial E.a E.b ⌊y⌋₊ α‖ ^ 2) := by
  have hEnv (E : ShortModel) (hE : E ∈ S) :=
    formalPolynomial_norm_sq_envelope_integrable hH E.a E.b α hα
      ((hT E hE).trans_le (hTV E hE))
  calc
    _ ≤ ∑ E ∈ S, W E * (∫ y : ℝ in Ioi 1,
        ‖formalWeightedPolynomial E.a E.b ⌊y⌋₊ α‖ ^ 2 * exponentialEnvelope V y) := by
      apply Finset.sum_le_sum
      intro E hE
      rw [← formalSmoothedPolynomial_eq_actual E (hS E hE).1 (hS E hE).2]
      exact mul_le_mul_of_nonneg_left
        (formalSmoothedPolynomial_norm_sq_le_envelope hH E.a E.b α hα
          (hT E hE) (hTV E hE)) (hW E hE)
    _ = ∫ y : ℝ in Ioi 1, ∑ E ∈ S, W E *
        (‖formalWeightedPolynomial E.a E.b ⌊y⌋₊ α‖ ^ 2 * exponentialEnvelope V y) := by
      rw [integral_finsetSum S (fun E hE => (hEnv E hE).const_mul (W E))]
      apply Finset.sum_congr rfl
      intro E hE
      rw [integral_const_mul]
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun y => by
        dsimp only
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro E hE
        ring)

theorem formalPolynomial_finite_envelope_integrable (hH : PrimeCubicHasseInput)
    (F : Finset ShortModel) (W : ShortModel → ℝ)
    (α : ℕ → ℂ) (hα : ∀ n, ‖α n‖ ≤ 1) {V : ℝ} (hV : 0 < V) :
    IntegrableOn (fun y : ℝ => exponentialEnvelope V y *
      (∑ E ∈ F, W E * ‖formalWeightedPolynomial E.a E.b ⌊y⌋₊ α‖ ^ 2)) (Ioi 1) := by
  have hint : IntegrableOn (fun y : ℝ => ∑ E ∈ F, W E *
      (‖formalWeightedPolynomial E.a E.b ⌊y⌋₊ α‖ ^ 2 * exponentialEnvelope V y)) (Ioi 1) :=
    integrable_finsetSum _ (fun E _ =>
      (formalPolynomial_norm_sq_envelope_integrable hH E.a E.b α hα hV).const_mul (W E))
  apply hint.congr
  exact Filter.Eventually.of_forall (fun y => by
    dsimp only
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro E hE
    ring)

/-- The exact enlargement step. All analytic hypotheses have been
proved for the actual formal coefficients, including singular models. -/
theorem actual_varyingLength_sum_sq_le_all_model_envelope (hH : PrimeCubicHasseInput)
    (S F : Finset ShortModel) (hSF : S ⊆ F)
    (hS : ∀ E ∈ S, E.Primitive ∧ E.discriminant ≠ 0)
    (α : ℕ → ℂ) (hα : ∀ n, ‖α n‖ ≤ 1)
    (T W : ShortModel → ℝ) {V : ℝ} (hV : 0 < V)
    (hT : ∀ E ∈ S, 0 < T E) (hTV : ∀ E ∈ S, T E ≤ V)
    (hW : ∀ E ∈ F, 0 ≤ W E) :
    (∑ E ∈ S, W E * ‖actualSmoothedPolynomial E α (T E)‖ ^ 2) ≤
      ∫ y : ℝ in Ioi 1, exponentialEnvelope V y *
        (∑ E ∈ F, W E * ‖formalWeightedPolynomial E.a E.b ⌊y⌋₊ α‖ ^ 2) := by
  refine (actual_varyingLength_sum_sq_le_formal_envelope hH S hS α hα T W
    hT hTV (fun E hE => hW E (hSF hE))).trans ?_
  apply integral_mono_ae
    (formalPolynomial_finite_envelope_integrable hH S W α hα hV)
    (formalPolynomial_finite_envelope_integrable hH F W α hα hV)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hEnv : 0 ≤ exponentialEnvelope V y := by
    unfold exponentialEnvelope
    have hy0 : 0 < y := zero_lt_one.trans hy
    positivity
  apply mul_le_mul_of_nonneg_left _ hEnv
  exact Finset.sum_le_sum_of_subset_of_nonneg hSF
    (fun E hEF _ => mul_nonneg (hW E hEF) (sq_nonneg _))

/-- Compact support supplies the actual finite model set, and the right
side is the full all-model sum in eq:variable-tail-integral. The paper's
nonnegative real weight is represented by the real part of its complex
Schwartz-weight convention. No regularity of the choice T(E) is needed. -/
theorem compact_actual_varyingLength_sq_le_all_model_envelope
    (hH : PrimeCubicHasseInput) {w : ℝ × ℝ → ℂ} (hc : HasCompactSupport w)
    (hw : ∀ z, 0 ≤ (w z).re) {X : ℝ} (hX : 0 < X)
    (α : ℕ → ℂ) (hα : ∀ n, ‖α n‖ ≤ 1)
    (T : ShortModel → ℝ) {V : ℝ} (hV : 0 < V)
    (hT : ∀ E ∈ scaledModelWeightSupport w hc X hX,
      E.Primitive → E.discriminant ≠ 0 → 0 < T E)
    (hTV : ∀ E ∈ scaledModelWeightSupport w hc X hX,
      E.Primitive → E.discriminant ≠ 0 → T E ≤ V) :
    (∑ E ∈ (scaledModelWeightSupport w hc X hX).filter
        (fun E => E.Primitive ∧ E.discriminant ≠ 0),
      (scaledModelWeight w X E).re * ‖actualSmoothedPolynomial E α (T E)‖ ^ 2) ≤
      ∫ y : ℝ in Ioi 1, exponentialEnvelope V y *
        (∑' E : ShortModel, (scaledModelWeight w X E).re *
          ‖formalWeightedPolynomial E.a E.b ⌊y⌋₊ α‖ ^ 2) := by
  let F := scaledModelWeightSupport w hc X hX
  let S := F.filter (fun E => E.Primitive ∧ E.discriminant ≠ 0)
  have hS : ∀ E ∈ S, E.Primitive ∧ E.discriminant ≠ 0 :=
    fun E hE => (Finset.mem_filter.mp hE).2
  have hSF : S ⊆ F := Finset.filter_subset _ _
  have hfinite (y : ℝ) :
      (∑' E : ShortModel, (scaledModelWeight w X E).re *
        ‖formalWeightedPolynomial E.a E.b ⌊y⌋₊ α‖ ^ 2) =
      ∑ E ∈ F, (scaledModelWeight w X E).re *
        ‖formalWeightedPolynomial E.a E.b ⌊y⌋₊ α‖ ^ 2 := by
    apply tsum_eq_sum
    intro E hE
    rw [scaledModelWeight_zero_of_not_mem hc hX hE, Complex.zero_re, zero_mul]
  simp_rw [hfinite]
  exact actual_varyingLength_sum_sq_le_all_model_envelope hH S F hSF hS α hα
    T (fun E => (scaledModelWeight w X E).re) hV
    (fun E hE => hT E (hSF hE) (hS E hE).1 (hS E hE).2)
    (fun E hE => hTV E (hSF hE) (hS E hE).1 (hS E hE).2)
    (fun E _ => hw _)

#print axioms sum_range_succ_eq_sum_Icc_one
#print axioms formalCentralCumulative_eq_polynomial
#print axioms formalCentralCoefficient_succ_norm_bound
#print axioms formalSmoothedPolynomial
#print axioms actualSmoothedPolynomial
#print axioms formalSmoothedPolynomial_eq_actual
#print axioms formalSmoothedPolynomial_eq_succ_tsum
#print axioms formalPolynomial_kernel_integrable
#print axioms formalPolynomial_norm_sq_envelope_integrable
#print axioms formalSmoothedPolynomial_eq_kernel_integral
#print axioms actualSmoothedPolynomial_eq_formal_kernel_integral
#print axioms formalSmoothedPolynomial_norm_sq_le_envelope
#print axioms actual_varyingLength_sum_sq_le_formal_envelope
#print axioms formalPolynomial_finite_envelope_integrable
#print axioms actual_varyingLength_sum_sq_le_all_model_envelope
#print axioms compact_actual_varyingLength_sq_le_all_model_envelope

end EllipticFirstMoment
