import EllipticFirstMoment.ActualPrimitiveTransfer
import EllipticFirstMoment.PrimeProgressionDyadic

set_option autoImplicit false

/-!
# The actual finite support in the primitive transfer

The raw models are exactly the nonzero values of the compact sampled
weight, restricted by nonsingularity and the original small-prime mask.
The prime twists are exactly D<d<=2D, d=1 mod 24, with d prime to the
raw discriminant. The canonical scale is restricted by v<=V.

This instantiates the proved transfer with that constructed finite set;
it retains no arbitrary source set, height-map bound, or multiplicity
assumption. The lower bound for this total remains to be proved using
the long mean and signed dual estimates.

Source awaiting compilation and printed-axiom review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

noncomputable def rawTwistModels (w : ℝ × ℝ → ℂ) (hc : HasCompactSupport w)
    (Y : ℝ) (hY : 0 < Y) : Finset {E : ShortModel // E.discriminant ≠ 0} :=
  ((scaledModelWeightSupport w hc Y hY).filter
    (fun E => E.PrimitiveAtTwoThree)).subtype (fun E => E.discriminant ≠ 0)

theorem mem_rawTwistModels (w : ℝ × ℝ → ℂ) (hc : HasCompactSupport w)
    (Y : ℝ) (hY : 0 < Y) (E : {E : ShortModel // E.discriminant ≠ 0}) :
    E ∈ rawTwistModels w hc Y hY ↔
      scaledModelWeight w Y E.val ≠ 0 ∧ E.val.PrimitiveAtTwoThree := by
  simp only [rawTwistModels, Finset.mem_subtype, Finset.mem_filter,
    mem_scaledModelWeightSupport hc hY]

noncomputable def smallScalingRawTwistInputs (w : ℝ × ℝ → ℂ)
    (hc : HasCompactSupport w) (Y : ℝ) (hY : 0 < Y) (D : ℝ) (V : ℕ) :
    Finset RawTwistInput :=
  ((rawTwistModels w hc Y hY).product (primesOneModTwentyFourDyadic D)).filter
    (fun x => ¬ (x.2 : ℤ) ∣ x.1.val.discriminant ∧ x.representation.v ≤ V)

theorem mem_smallScalingRawTwistInputs (w : ℝ × ℝ → ℂ)
    (hc : HasCompactSupport w) (Y : ℝ) (hY : 0 < Y) {D : ℝ}
    (hD : 0 ≤ D) (V : ℕ) (x : RawTwistInput) :
    x ∈ smallScalingRawTwistInputs w hc Y hY D V ↔
      (scaledModelWeight w Y x.1.val ≠ 0 ∧ x.1.val.PrimitiveAtTwoThree) ∧
      (x.2.Prime ∧ x.2 % 24 = 1 ∧ D < (x.2 : ℝ) ∧ (x.2 : ℝ) ≤ 2 * D) ∧
      (¬ (x.2 : ℤ) ∣ x.1.val.discriminant ∧ x.representation.v ≤ V) := by
  simp only [smallScalingRawTwistInputs, Finset.product_eq_sprod, Finset.mem_filter,
    Finset.mem_product, mem_rawTwistModels, mem_primesOneModTwentyFourDyadic hD]
  tauto

noncomputable def smallScalingRawTwistCentralTotal (w : ℝ × ℝ → ℂ)
    (hc : HasCompactSupport w) (Y : ℝ) (hY : 0 < Y) (D : ℝ) (V : ℕ) : ℝ :=
  rawTwistCentralTotal w Y (smallScalingRawTwistInputs w hc Y hY D V)

theorem smallScalingRawTwistCentralTotal_nonneg (hH : PrimeCubicHasseInput)
    (hN : EllipticCentralNonnegativityInput) (w : ℝ × ℝ → ℂ)
    (hc : HasCompactSupport w) (hw0 : ∀ z, 0 ≤ (w z).re)
    (Y : ℝ) (hY : 0 < Y) {D : ℝ} (hD : 0 ≤ D) (V : ℕ) :
    0 ≤ smallScalingRawTwistCentralTotal w hc Y hY D V := by
  apply rawTwistCentralTotal_nonneg hH hN w hw0
  · intro x hx
    exact ((mem_smallScalingRawTwistInputs w hc Y hY hD V x).mp hx).2.1.1
  · intro x hx
    exact ((mem_smallScalingRawTwistInputs w hc Y hY hD V x).mp hx).1.2

/-- bridge:primitive-transfer for the constructed raw total. A positive
first coordinate on the support supplies the nonzero coefficient needed
for the actual divisor multiplicity. No source lower bound is hidden. -/
theorem actual_smallScaling_raw_twist_transfer (hH : PrimeCubicHasseInput)
    (hN : EllipticCentralNonnegativityInput) (w : ℝ × ℝ → ℂ)
    (hw : Continuous w) (hc : HasCompactSupport w)
    (hwa : ∀ z, w z ≠ 0 → 0 < z.1) {η : ℝ} (hη : 0 < η) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧
      ∀ (Y : ℝ) (hY : 0 < Y) (D X : ℝ), 0 ≤ D → 1 ≤ X →
      K * Y * (2 * D) ^ 6 ≤ X → ∀ V : ℕ, 1 ≤ V →
      smallScalingRawTwistCentralTotal w hc Y hY D V ≤
        C * X ^ η * (V : ℝ) ^ (1 + η) * centralMoment ellipticCentralValue X := by
  obtain ⟨K, C, hK, hC, hbound⟩ := actual_rawTwist_primitive_transfer hH hN w hw hc hη
  refine ⟨K, C, hK, hC, ?_⟩
  intro Y hY D X hD hX hheight V hV
  let s := smallScalingRawTwistInputs w hc Y hY D V
  have hmem (x : RawTwistInput) (hx : x ∈ s) :=
    (mem_smallScalingRawTwistInputs w hc Y hY hD V x).mp hx
  apply hbound Y D X hY hD hX hheight V hV s
  · exact fun x hx => (hmem x hx).1.1
  · intro x hx ha
    have hpos := hwa _ (hmem x hx).1.1
    simpa only [ha, Int.cast_zero, zero_div, lt_self_iff_false] using hpos
  · exact fun x hx => (hmem x hx).1.2
  · exact fun x hx => (hmem x hx).2.1.1
  · exact fun x hx => (hmem x hx).2.2.1
  · exact fun x hx => (hmem x hx).2.1.2.2.2
  · exact fun x hx => (hmem x hx).2.2.2

#print axioms rawTwistModels
#print axioms mem_rawTwistModels
#print axioms smallScalingRawTwistInputs
#print axioms mem_smallScalingRawTwistInputs
#print axioms smallScalingRawTwistCentralTotal
#print axioms smallScalingRawTwistCentralTotal_nonneg
#print axioms actual_smallScaling_raw_twist_transfer

end EllipticFirstMoment
