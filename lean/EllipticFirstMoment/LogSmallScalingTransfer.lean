import EllipticFirstMoment.LogPrimitiveTransfer
import EllipticFirstMoment.RawTwistCentralSupport

set_option autoImplicit false

/-! The logarithmic transfer specialized to the actual compact raw
family and its canonical small-scale cutoff. Awaiting compilation. -/

namespace EllipticFirstMoment
open scoped BigOperators Classical

theorem actual_smallScaling_raw_twist_transfer_logarithmic
    (hH : PrimeCubicHasseInput) (hN : EllipticCentralNonnegativityInput)
    (hMean : ClassicalPrimeProductMeanInput) (w : ℝ × ℝ → ℂ)
    (hw : Continuous w) (hc : HasCompactSupport w)
    (hwa : ∀ z, w z ≠ 0 → 0 < z.1) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧
      ∀ (Y : ℝ) (hY : 0 < Y) (D X : ℝ), 1 < D → 1 ≤ X →
      K * Y * (2 * D) ^ 6 ≤ X → ∀ V : ℕ, 1 ≤ V →
      smallScalingRawTwistCentralTotal w hc Y hY D V ≤
        C * (V : ℝ) * (Real.log X / Real.log D) * centralMoment ellipticCentralValue X := by
  obtain ⟨K, C, hK, hC, hb⟩ := actual_rawTwist_primitive_transfer_logarithmic
    hH hN hMean w hw hc
  refine ⟨K, C, hK, hC, ?_⟩
  intro Y hY D X hD hX hheight V hV
  let s := smallScalingRawTwistInputs w hc Y hY D V
  have hD0 : 0 ≤ D := by linarith
  have hmem (x : RawTwistInput) (hx : x ∈ s) :=
    (mem_smallScalingRawTwistInputs w hc Y hY hD0 V x).mp hx
  apply hb Y D X hY hD hX hheight V hV s
  · exact fun x hx => (hmem x hx).1.1
  · intro x hx ha
    have hpos := hwa _ (hmem x hx).1.1
    simpa only [ha, Int.cast_zero, zero_div, lt_self_iff_false] using hpos
  · exact fun x hx => (hmem x hx).1.2
  · exact fun x hx => (hmem x hx).2.1.1
  · exact fun x hx => (hmem x hx).2.2.1
  · exact fun x hx => ⟨(hmem x hx).2.1.2.2.1.le, (hmem x hx).2.1.2.2.2⟩
  · exact fun x hx => (hmem x hx).2.2.2

#print axioms actual_smallScaling_raw_twist_transfer_logarithmic

end EllipticFirstMoment
