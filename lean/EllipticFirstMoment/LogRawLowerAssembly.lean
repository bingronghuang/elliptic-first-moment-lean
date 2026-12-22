import EllipticFirstMoment.ActualRawTwistAFE
import EllipticFirstMoment.LogUnsignedPrimeSum
import EllipticFirstMoment.LogCentralTailParameters

set_option autoImplicit false
set_option maxHeartbeats 600000

/-! Assembly of the actual unsigned mean, exact AFE, and large central
tail.  The signed-dual negligibility premise is an explicit intermediate
paper obligation.  It must be supplied by the separate signed-dual proof;
this conditional lemma is not the final lower endpoint. -/

namespace EllipticFirstMoment
open scoped BigOperators SchwartzMap

theorem actual_smallScaling_raw_lower_logarithmic_of_dual
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hLS : GallagherHybridLargeSieveInput) (hOLS : GallagherOrdinaryLargeSieveInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (hGamma : ClassicalGammaVerticalLogInput) (hcond : EllipticArithmeticConductorInput)
    (hAFE : EllipticAsymmetricAFEInput) (hFE : EllipticFunctionalEquationInput)
    (hTw : EllipticPrimeQuadraticTwistInput) (hN : EllipticCentralNonnegativityInput)
    (hMean : ClassicalPrimeProductMeanInput) (hAbel : ClassicalPositiveAbelTailInput)
    (hPNT : FixedModTwentyFourPNTInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ))
    (hwa : ∀ z, w z ≠ 0 → 0 < z.1) (hwint : 0 < (fourierTwo w 0 0).re)
    {δ : ℝ} (hδ : 0 < δ)
    (hdual : ∀ ε : ℝ, 0 < ε → ∃ Y₀ : ℝ, 4 ≤ Y₀ ∧
      ∀ (Y : ℝ) (hY : 0 < Y), Y₀ ≤ Y →
        ‖rawTwistDualTotal w hc Y hY ((Real.log Y) ^ (1 + δ))
            (Y ^ (2 / 3 + 1 / 1000 : ℝ))‖ ≤
          ε * Y ^ (5 / 6 : ℝ) *
            (primesOneModTwentyFourDyadic ((Real.log Y) ^ (1 + δ))).card) :
    ∃ c Y₀ : ℝ, 0 < c ∧ 4 ≤ Y₀ ∧ ∀ (Y : ℝ) (hY : 0 < Y), Y₀ ≤ Y →
      c * Y ^ (5 / 6 : ℝ) *
          (primesOneModTwentyFourDyadic ((Real.log Y) ^ (1 + δ))).card ≤
        smallScalingRawTwistCentralTotal w hc Y hY ((Real.log Y) ^ (1 + δ))
          ⌊(Real.log Y) ^ (11 / 18 + δ / 2 : ℝ)⌋₊ := by
  obtain ⟨c, Y₁, hcpos, hY₁, hunsigned⟩ := actual_rawTwist_unsigned_logarithmic
    poisson hMS hLS hOLS hH w hc hwint δ
  obtain ⟨Y₂, hY₂, hd⟩ := hdual (c / 4) (by positivity)
  obtain ⟨Y₃, hY₃, ht⟩ := actual_largeScaling_raw_central_log_negligible
    poisson hMS hLS hOLS hH hMertens hGamma hcond hAFE hFE hN hMean hAbel hPNT
    w w.continuous hc hwa hδ (show 0 < c / 4 by positivity)
  refine ⟨c / 2, max Y₂ (max Y₁ Y₃), by positivity, hY₂.trans (le_max_left _ _), ?_⟩
  intro Y hY hlarge
  have hY4 : 4 ≤ Y := hY₂.trans ((le_max_left _ _).trans hlarge)
  have hlogY : 0 < Real.log Y := Real.log_pos (by linarith only [hY4])
  have hm := hunsigned Y (((le_max_left _ _).trans (le_max_right _ _)).trans hlarge)
  have hd' := hd Y hY ((le_max_left _ _).trans hlarge)
  have ht' := ht Y hY (((le_max_right _ _).trans (le_max_right _ _)).trans hlarge)
  let D : ℝ := (Real.log Y) ^ (1 + δ)
  let U : ℝ := Y ^ (2 / 3 + 1 / 1000 : ℝ)
  let V : ℕ := ⌊(Real.log Y) ^ (11 / 18 + δ / 2 : ℝ)⌋₊
  have hs := RawTwistedCanonicalSum.raw_total_split w Y
    (RawTwistedCanonicalSum.inputs (rawTwistModels w hc Y hY)
      (primesOneModTwentyFourDyadic D)) V
  rw [RawTwistedCanonicalSum.inputs_small_scaling] at hs
  rw [actual_full_raw_twist_AFE hAFE hFE hH hTw w hw hc hwa hY
    (U := U) (by dsimp only [D]; positivity) (by dsimp only [U]; positivity)] at hs
  change (∑ d ∈ primesOneModTwentyFourDyadic D, rawTwistFormalMean w Y d U).re +
      (rawTwistDualTotal w hc Y hY D U).re =
    smallScalingRawTwistCentralTotal w hc Y hY D V +
      rawTwistCentralTotal w Y
        ((RawTwistedCanonicalSum.inputs (rawTwistModels w hc Y hY)
          (primesOneModTwentyFourDyadic D)).filter
            (fun x => V < x.representation.v)) at hs
  have hre := Complex.abs_re_le_norm (rawTwistDualTotal w hc Y hY D U)
  have hneg := neg_abs_le (rawTwistDualTotal w hc Y hY D U).re
  change c * Y ^ (5 / 6 : ℝ) * (primesOneModTwentyFourDyadic D).card ≤
    (∑ d ∈ primesOneModTwentyFourDyadic D, rawTwistFormalMean w Y d U).re at hm
  change ‖rawTwistDualTotal w hc Y hY D U‖ ≤
    (c / 4) * Y ^ (5 / 6 : ℝ) * (primesOneModTwentyFourDyadic D).card at hd'
  change rawTwistCentralTotal w Y
      ((RawTwistedCanonicalSum.inputs (rawTwistModels w hc Y hY)
        (primesOneModTwentyFourDyadic D)).filter (fun x => V < x.representation.v)) ≤
    (c / 4) * Y ^ (5 / 6 : ℝ) * (primesOneModTwentyFourDyadic D).card at ht'
  change (c / 2) * Y ^ (5 / 6 : ℝ) * (primesOneModTwentyFourDyadic D).card ≤
    smallScalingRawTwistCentralTotal w hc Y hY D V
  linarith only [hm, hd', ht', hre, hneg, hs]

#print axioms actual_smallScaling_raw_lower_logarithmic_of_dual

end EllipticFirstMoment
