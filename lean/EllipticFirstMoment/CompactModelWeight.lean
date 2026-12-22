import EllipticFirstMoment.Family
import EllipticFirstMoment.IntegerBox
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# Compact weights on the actual integral short models

For a fixed continuous compactly supported weight w, the sampled weight
w(a/X^(1/3), b/X^(1/2)) has finite support on ShortModel for every X>0.
Its norm has a uniform bound and its nonzero models have height at most
K*X. Both constants are chosen before X. These facts use compactness and
the actual height definition, without a coefficient or moment estimate.

The exact finite support is also provided as a Finset, together with
HasSum and tsum identities for arbitrary weighted model functions.
New module awaiting root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators

noncomputable def scaledModelWeight (w : ℝ × ℝ → ℂ) (X : ℝ)
    (E : ShortModel) : ℂ :=
  w ((E.a : ℝ) / X ^ (1 / 3 : ℝ), (E.b : ℝ) / X ^ (1 / 2 : ℝ))

theorem model_scale_cube {X : ℝ} (hX : 0 ≤ X) :
    (X ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = X := by
  convert Real.rpow_inv_natCast_pow (x := X) (n := 3) hX (by decide) using 1 <;>
    norm_num [one_div]

theorem model_scale_square {X : ℝ} (hX : 0 ≤ X) :
    (X ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = X := by
  convert Real.rpow_inv_natCast_pow (x := X) (n := 2) hX (by decide) using 1 <;>
    norm_num [one_div]

theorem model_scales_product {X : ℝ} (hX : 0 < X) :
    X ^ (1 / 3 : ℝ) * X ^ (1 / 2 : ℝ) = X ^ (5 / 6 : ℝ) := by
  rw [← Real.rpow_add hX]
  congr 1
  norm_num

namespace ShortModel

theorem finite_of_coordinate_bounds {S : Set ShortModel} {A B : ℝ}
    (hS : ∀ E ∈ S, |(E.a : ℝ)| ≤ A ∧ |(E.b : ℝ)| ≤ B) : S.Finite := by
  let box : Finset (ℤ × ℤ) :=
    (Finset.Icc (-⌊A⌋) ⌊A⌋).product (Finset.Icc (-⌊B⌋) ⌊B⌋)
  have hinj : Function.Injective (fun E : ShortModel => (E.a, E.b)) := by
    intro E F h
    exact ShortModel.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  apply (box.finite_toSet.preimage hinj.injOn).subset
  intro E hE
  exact Finset.mem_product.mpr
    ⟨int_mem_centered_interval (hS E hE).1, int_mem_centered_interval (hS E hE).2⟩

/-- The integer height is bounded using its original constants 4 and 27.
The support constant is a sum so that no maximum enters the real casts. -/
theorem height_le_of_scaled_coordinate_bounds {R X : ℝ} (hR : 0 ≤ R) (hX : 0 < X)
    (E : ShortModel)
    (ha : |(E.a : ℝ)| ≤ R * X ^ (1 / 3 : ℝ))
    (hb : |(E.b : ℝ)| ≤ R * X ^ (1 / 2 : ℝ)) :
    (E.height : ℝ) ≤ (4 * R ^ 3 + 27 * R ^ 2) * X := by
  have ha3 : |(E.a : ℝ)| ^ 3 ≤ R ^ 3 * X := by
    have h := pow_le_pow_left₀ (abs_nonneg (E.a : ℝ)) ha 3
    simpa only [mul_pow, model_scale_cube hX.le] using h
  have hb2 : (E.b : ℝ) ^ 2 ≤ R ^ 2 * X := by
    have h := pow_le_pow_left₀ (abs_nonneg (E.b : ℝ)) hb 2
    simpa only [sq_abs, mul_pow, model_scale_square hX.le] using h
  have ha' := mul_le_mul_of_nonneg_left ha3 (by norm_num : (0 : ℝ) ≤ 4)
  have hb' := mul_le_mul_of_nonneg_left hb2 (by norm_num : (0 : ℝ) ≤ 27)
  simp only [height, Int.cast_max, Int.cast_mul, Int.cast_ofNat,
    Int.cast_pow, Int.cast_abs]
  apply max_le
  · nlinarith [mul_nonneg (sq_nonneg R) hX.le]
  · nlinarith [mul_nonneg (pow_nonneg hR 3) hX.le]

end ShortModel

/-- Only compact support is needed to bound the normalized coordinates.
The radius is selected before the scale and the model. -/
theorem compact_scaledModelWeight_coordinate_bounds
    {w : ℝ × ℝ → ℂ} (hc : HasCompactSupport w) :
    ∃ R : ℝ, 0 < R ∧ ∀ X : ℝ, 0 < X → ∀ E : ShortModel,
      scaledModelWeight w X E ≠ 0 →
        |(E.a : ℝ)| ≤ R * X ^ (1 / 3 : ℝ) ∧
          |(E.b : ℝ)| ≤ R * X ^ (1 / 2 : ℝ) := by
  obtain ⟨R, hR, hbound⟩ := hc.isBounded.exists_pos_norm_le
  refine ⟨R, hR, ?_⟩
  intro X hX E hE
  let z : ℝ × ℝ :=
    ((E.a : ℝ) / X ^ (1 / 3 : ℝ), (E.b : ℝ) / X ^ (1 / 2 : ℝ))
  have hz : z ∈ tsupport w := subset_closure hE
  have hnorm : ‖z‖ ≤ R := hbound z hz
  have ha : |(E.a : ℝ) / X ^ (1 / 3 : ℝ)| ≤ R := by
    simpa only [z, Real.norm_eq_abs] using (norm_fst_le z).trans hnorm
  have hb : |(E.b : ℝ) / X ^ (1 / 2 : ℝ)| ≤ R := by
    simpa only [z, Real.norm_eq_abs] using (norm_snd_le z).trans hnorm
  have hA : 0 < X ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hX _
  have hB : 0 < X ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hX _
  rw [abs_div, abs_of_pos hA] at ha
  rw [abs_div, abs_of_pos hB] at hb
  exact ⟨(div_le_iff₀ hA).mp ha, (div_le_iff₀ hB).mp hb⟩

theorem scaledModelWeight_support_finite {w : ℝ × ℝ → ℂ}
    (hc : HasCompactSupport w) {X : ℝ} (hX : 0 < X) :
    (Function.support (scaledModelWeight w X)).Finite := by
  obtain ⟨R, _, hbound⟩ := compact_scaledModelWeight_coordinate_bounds hc
  exact ShortModel.finite_of_coordinate_bounds (fun E hE => hbound X hX E hE)

theorem compact_scaledModelWeight_norm_bound {w : ℝ × ℝ → ℂ}
    (hw : Continuous w) (hc : HasCompactSupport w) :
    ∃ W₀ : ℝ, 0 < W₀ ∧ ∀ X : ℝ, ∀ E : ShortModel,
      ‖scaledModelWeight w X E‖ ≤ W₀ := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hw
  refine ⟨|C| + 1, by positivity, ?_⟩
  intro X E
  exact (hC _).trans (by linarith [le_abs_self C])

/-- Both constants are fixed before X. Finiteness, the weight bound and
the actual height bound are conclusions of compactness. -/
theorem compact_scaledModelWeight_control {w : ℝ × ℝ → ℂ}
    (hw : Continuous w) (hc : HasCompactSupport w) :
    ∃ K W₀ : ℝ, 0 < K ∧ 0 < W₀ ∧ ∀ X : ℝ, 0 < X →
      (Function.support (scaledModelWeight w X)).Finite ∧
        (∀ E : ShortModel, ‖scaledModelWeight w X E‖ ≤ W₀) ∧
          (∀ E : ShortModel, scaledModelWeight w X E ≠ 0 →
            (E.height : ℝ) ≤ K * X) := by
  obtain ⟨R, hR, hcoord⟩ := compact_scaledModelWeight_coordinate_bounds hc
  obtain ⟨W₀, hW₀, hweight⟩ := compact_scaledModelWeight_norm_bound hw hc
  refine ⟨4 * R ^ 3 + 27 * R ^ 2, W₀, by positivity, hW₀, ?_⟩
  intro X hX
  refine ⟨scaledModelWeight_support_finite hc hX, hweight X, ?_⟩
  intro E hE
  obtain ⟨ha, hb⟩ := hcoord X hX E hE
  exact E.height_le_of_scaled_coordinate_bounds hR.le hX ha hb

/-- The exact finite set where the scaled weight is nonzero, rather than
an arbitrary finite set assumed to contain the weighted models. -/
noncomputable def scaledModelWeightSupport (w : ℝ × ℝ → ℂ)
    (hc : HasCompactSupport w) (X : ℝ) (hX : 0 < X) : Finset ShortModel :=
  (scaledModelWeight_support_finite hc hX).toFinset

theorem mem_scaledModelWeightSupport {w : ℝ × ℝ → ℂ}
    (hc : HasCompactSupport w) {X : ℝ} (hX : 0 < X) (E : ShortModel) :
    E ∈ scaledModelWeightSupport w hc X hX ↔ scaledModelWeight w X E ≠ 0 := by
  change E ∈ (scaledModelWeight_support_finite hc hX).toFinset ↔
    E ∈ Function.support (scaledModelWeight w X)
  exact (scaledModelWeight_support_finite hc hX).mem_toFinset

theorem scaledModelWeight_zero_of_not_mem {w : ℝ × ℝ → ℂ}
    (hc : HasCompactSupport w) {X : ℝ} (hX : 0 < X) {E : ShortModel}
    (hE : E ∉ scaledModelWeightSupport w hc X hX) : scaledModelWeight w X E = 0 := by
  by_contra hne
  exact hE ((mem_scaledModelWeightSupport hc hX E).mpr hne)

theorem compact_scaledModelWeightSupport_control {w : ℝ × ℝ → ℂ}
    (hw : Continuous w) (hc : HasCompactSupport w) :
    ∃ K W₀ : ℝ, 0 < K ∧ 0 < W₀ ∧ ∀ (X : ℝ) (hX : 0 < X),
      (∀ E : ShortModel, ‖scaledModelWeight w X E‖ ≤ W₀) ∧
        (∀ E ∈ scaledModelWeightSupport w hc X hX, (E.height : ℝ) ≤ K * X) := by
  obtain ⟨K, W₀, hK, hW₀, hcontrol⟩ := compact_scaledModelWeight_control hw hc
  refine ⟨K, W₀, hK, hW₀, ?_⟩
  intro X hX
  refine ⟨(hcontrol X hX).2.1, ?_⟩
  intro E hE
  exact (hcontrol X hX).2.2 E ((mem_scaledModelWeightSupport hc hX E).mp hE)

/-- Every weighted model sum is an actual finite sum. No bound or
summability assumption is needed for the second factor. -/
theorem scaledModelWeight_mul_hasSum {w : ℝ × ℝ → ℂ}
    (hc : HasCompactSupport w) {X : ℝ} (hX : 0 < X) (f : ShortModel → ℂ) :
    HasSum (fun E : ShortModel => scaledModelWeight w X E * f E)
      (∑ E ∈ scaledModelWeightSupport w hc X hX, scaledModelWeight w X E * f E) := by
  apply hasSum_sum_of_ne_finset_zero
  intro E hE
  rw [scaledModelWeight_zero_of_not_mem hc hX hE, zero_mul]

theorem scaledModelWeight_mul_norm_summable {w : ℝ × ℝ → ℂ}
    (hc : HasCompactSupport w) {X : ℝ} (hX : 0 < X) (f : ShortModel → ℂ) :
    Summable (fun E : ShortModel => ‖scaledModelWeight w X E * f E‖) := by
  have hs : HasSum (fun E : ShortModel => ‖scaledModelWeight w X E * f E‖)
      (∑ E ∈ scaledModelWeightSupport w hc X hX, ‖scaledModelWeight w X E * f E‖) := by
    apply hasSum_sum_of_ne_finset_zero
    intro E hE
    rw [scaledModelWeight_zero_of_not_mem hc hX hE, zero_mul, norm_zero]
  exact hs.summable

theorem scaledModelWeight_mul_tsum {w : ℝ × ℝ → ℂ}
    (hc : HasCompactSupport w) {X : ℝ} (hX : 0 < X) (f : ShortModel → ℂ) :
    (∑' E : ShortModel, scaledModelWeight w X E * f E) =
      ∑ E ∈ scaledModelWeightSupport w hc X hX, scaledModelWeight w X E * f E :=
  (scaledModelWeight_mul_hasSum hc hX f).tsum_eq

#print axioms scaledModelWeight
#print axioms model_scale_cube
#print axioms model_scale_square
#print axioms model_scales_product
#print axioms ShortModel.finite_of_coordinate_bounds
#print axioms ShortModel.height_le_of_scaled_coordinate_bounds
#print axioms compact_scaledModelWeight_coordinate_bounds
#print axioms scaledModelWeight_support_finite
#print axioms compact_scaledModelWeight_norm_bound
#print axioms compact_scaledModelWeight_control
#print axioms scaledModelWeightSupport
#print axioms mem_scaledModelWeightSupport
#print axioms scaledModelWeight_zero_of_not_mem
#print axioms compact_scaledModelWeightSupport_control
#print axioms scaledModelWeight_mul_hasSum
#print axioms scaledModelWeight_mul_norm_summable
#print axioms scaledModelWeight_mul_tsum

end EllipticFirstMoment
