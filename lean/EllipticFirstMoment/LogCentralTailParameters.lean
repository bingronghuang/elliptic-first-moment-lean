import EllipticFirstMoment.LogLargeCentralTail
import EllipticFirstMoment.LogLowerParameters
import EllipticFirstMoment.RawTwistedCanonicalSum

set_option autoImplicit false
set_option maxHeartbeats 2400000

/-! Substitution of the logarithmic twist and canonical-scale cutoffs
into the actual central tail. Source awaiting coordinated compilation. -/

namespace EllipticFirstMoment
open scoped BigOperators Classical

namespace LogLowerParameters

theorem central_tail_shape_negligible {K C δ ε : ℝ}
    (hK : 1 ≤ K) (hC : 0 < C) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, 3 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
      let D := (Real.log Y) ^ (1 + δ)
      let W := (Real.log Y) ^ (11 / 18 + δ / 2 : ℝ)
      let X := K * Y * (2 * D) ^ 6
      1 < D ∧ 1 ≤ W ∧ 2 ≤ X ∧
        C * X ^ (5 / 6 : ℝ) * (Real.log X / Real.log D) * logUpperLoss X * W ^ (-9 : ℝ) ≤
          ε * Y ^ (5 / 6 : ℝ) * D / Real.log D := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  let A := C * (64 * K) ^ (5 / 6 : ℝ) * (8 * Real.sqrt 3)
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨Y₁, hY₁, hheight⟩ := log_power_mul_rpow_neg_eventually_le (6 * (1 + δ))
    (c := 1) (C := 64 * K) (ε := 1) (by norm_num) (by positivity) (by norm_num)
  obtain ⟨L₀, hL₀, hsmall⟩ := log_power_mul_rpow_neg_eventually_le 1
    (c := δ / 2) (C := A) (ε := ε) (by positivity) hA hε
  refine ⟨max (max 3 Y₁) (Real.exp (max L₀ (Real.exp 1))),
    (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  intro Y hYt
  have hY3 : 3 ≤ Y := ((le_max_left _ _).trans (le_max_left _ _)).trans hYt
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  let L := Real.log Y
  let D := L ^ (1 + δ)
  let W := L ^ (11 / 18 + δ / 2 : ℝ)
  let X := K * Y * (2 * D) ^ 6
  have hLmax : max L₀ (Real.exp 1) ≤ L :=
    (Real.le_log_iff_exp_le hY0).mpr ((le_max_right _ _).trans hYt)
  have hLlarge : L₀ ≤ L := (le_max_left _ _).trans hLmax
  have hLexp : Real.exp 1 ≤ L := (le_max_right _ _).trans hLmax
  have hL2 : 2 ≤ L :=
    (show (2 : ℝ) ≤ Real.exp 1 by have := Real.add_one_le_exp (1 : ℝ); linarith).trans hLexp
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hll1 : 1 ≤ Real.log L := (Real.le_log_iff_exp_le hL0).mpr hLexp
  have hD1 : 1 < D := Real.one_lt_rpow (by linarith) (by linarith)
  have hD0 : 0 < D := zero_lt_one.trans hD1
  have hW1 : 1 ≤ W := Real.one_le_rpow hL1 (by linarith)
  have hYleX : Y ≤ X := by
    calc
      Y = 1 * Y * 1 := by ring
      _ ≤ K * Y * (2 * D) ^ 6 := mul_le_mul
        (mul_le_mul_of_nonneg_right hK hY0.le)
        (one_le_pow₀ (by linarith : (1 : ℝ) ≤ 2 * D)) zero_le_one (by positivity)
  have hX2 : 2 ≤ X := (by linarith : (2 : ℝ) ≤ Y).trans hYleX
  have hX0 : 0 < X := by linarith
  have hD6 : D ^ (6 : ℕ) = L ^ (6 * (1 + δ)) := by
    dsimp only [D]
    rw [← Real.rpow_mul_natCast hL0.le]
    congr 1
    ring
  have hden : 64 * K * L ^ (6 * (1 + δ)) ≤ Y := by
    have hb := hheight Y (((le_max_right _ _).trans (le_max_left _ _)).trans hYt)
    have hh : (64 * K * L ^ (6 * (1 + δ))) / Y ≤ 1 := by
      simpa only [Real.rpow_neg_one, div_eq_mul_inv] using hb
    simpa only [one_mul] using (div_le_iff₀ hY0).mp hh
  have hXsq : X ≤ Y ^ (2 : ℕ) := by
    calc
      X = Y * (64 * K * L ^ (6 * (1 + δ))) := by rw [← hD6]; dsimp only [X]; ring
      _ ≤ Y * Y := mul_le_mul_of_nonneg_left hden hY0.le
      _ = _ := by ring
  have hlogX : Real.log X ≤ 2 * L := by
    have hb := Real.log_le_log hX0 hXsq
    simpa only [Real.log_pow, Nat.cast_ofNat] using hb
  have hlog2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
  have hlog2X : Real.log (2 * X) ≤ 3 * L := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hX0.ne']
    linarith
  have hroot : Real.sqrt (Real.log (2 * X)) ≤ Real.sqrt 3 * Real.sqrt L := by
    calc
      _ ≤ Real.sqrt (3 * L) := Real.sqrt_le_sqrt hlog2X
      _ = _ := Real.sqrt_mul (by norm_num) _
  have hJ : 1 + Real.log (Real.log (2 * X)) ≤ 4 * Real.log L := by
    have hb := Real.log_le_log (zero_lt_one.trans_le (logUpper_log_ge_one hX2)) hlog2X
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hL0.ne'] at hb
    have hlog3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    linarith
  have hJ0 : 0 ≤ 1 + Real.log (Real.log (2 * X)) := by
    have := Real.log_nonneg (logUpper_log_ge_one hX2)
    linarith
  have hloss : logUpperLoss X ≤ (4 * Real.sqrt 3) * Real.sqrt L * Real.log L :=
    (mul_le_mul hroot hJ hJ0 (by positivity)).trans_eq (by ring)
  have hlogD : 0 < Real.log D := Real.log_pos hD1
  have hXp : X ^ (5 / 6 : ℝ) = (64 * K) ^ (5 / 6 : ℝ) * Y ^ (5 / 6 : ℝ) * D ^ (5 : ℕ) := by
    have he : X = (64 * K) * Y * D ^ (6 : ℕ) := by dsimp only [X]; ring
    rw [he, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hY0.le, ← Real.rpow_natCast_mul hD0.le]
    norm_num
  have hbalance : D ^ (4 : ℕ) * L * Real.sqrt L * W ^ (-9 : ℝ) = L ^ (-δ / 2) := by
    have he : L * Real.sqrt L = L ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      calc
        _ = L ^ (1 : ℝ) * L ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hL0]; norm_num
    calc
      _ = D ^ (4 : ℕ) * (L * Real.sqrt L) * W ^ (-9 : ℝ) := by ring
      _ = D ^ (4 : ℕ) * L ^ (3 / 2 : ℝ) * W ^ (-9 : ℝ) := by rw [he]
      _ = _ := central_tail_balance hL0
  have hsmall' : A * L ^ (-δ / 2) * Real.log L ≤ ε := by
    simpa only [Real.rpow_one, neg_div, mul_comm, mul_left_comm, mul_assoc] using hsmall L hLlarge
  refine ⟨hD1, hW1, hX2, ?_⟩
  change C * X ^ (5 / 6 : ℝ) * (Real.log X / Real.log D) * logUpperLoss X * W ^ (-9 : ℝ) ≤ _
  calc
    _ ≤ C * X ^ (5 / 6 : ℝ) * ((2 * L) / Real.log D) *
        ((4 * Real.sqrt 3) * Real.sqrt L * Real.log L) * W ^ (-9 : ℝ) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlogX hlogD.le) (by positivity))
          hloss (logUpperLoss_nonneg hX2) (by positivity)) (by positivity)
    _ = (Y ^ (5 / 6 : ℝ) * D / Real.log D) * (A * L ^ (-δ / 2) * Real.log L) := by
      rw [hXp, ← hbalance]
      dsimp only [A]
      ring
    _ ≤ (Y ^ (5 / 6 : ℝ) * D / Real.log D) * ε :=
      mul_le_mul_of_nonneg_left hsmall' (by positivity)
    _ = _ := by ring

end LogLowerParameters

/-- The literal large-scale complement is negligible relative to the
number of twisting primes. Only the fixed-modulus PNT is additionally
needed to express the result using the actual cardinality. -/
theorem actual_largeScaling_raw_central_log_negligible
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hLS : GallagherHybridLargeSieveInput) (hOLS : GallagherOrdinaryLargeSieveInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (hGamma : ClassicalGammaVerticalLogInput) (hcond : EllipticArithmeticConductorInput)
    (hAFE : EllipticAsymmetricAFEInput) (hFE : EllipticFunctionalEquationInput)
    (hN : EllipticCentralNonnegativityInput) (hMean : ClassicalPrimeProductMeanInput)
    (hAbel : ClassicalPositiveAbelTailInput) (hPNT : FixedModTwentyFourPNTInput)
    (w : ℝ × ℝ → ℂ) (hw : Continuous w) (hc : HasCompactSupport w)
    (hwa : ∀ z, w z ≠ 0 → 0 < z.1) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, 3 ≤ Y₀ ∧ ∀ (Y : ℝ) (hY : 0 < Y), Y₀ ≤ Y →
      rawTwistCentralTotal w Y
        ((RawTwistedCanonicalSum.inputs (rawTwistModels w hc Y hY)
          (primesOneModTwentyFourDyadic ((Real.log Y) ^ (1 + δ)))).filter
            (fun x => ⌊(Real.log Y) ^ (11 / 18 + δ / 2 : ℝ)⌋₊ < x.representation.v)) ≤
        ε * Y ^ (5 / 6 : ℝ) *
          (primesOneModTwentyFourDyadic ((Real.log Y) ^ (1 + δ))).card := by
  obtain ⟨K₀, C, hK₀, hC, hbound⟩ := actual_largeScaling_raw_central_logarithmic_bound
    poisson hMS hLS hOLS hH hMertens hGamma hcond hAFE hFE hN hMean hAbel w hw hc
  let K := max K₀ 1
  have hK : 1 ≤ K := le_max_right _ _
  obtain ⟨Y₁, hY₁, hshape⟩ := LogLowerParameters.central_tail_shape_negligible
    hK hC hδ (show 0 < ε / 32 by positivity)
  obtain ⟨Y₂, hY₂, hprimes⟩ := primesOneModTwentyFourDyadic_log_power_lower hPNT
    (show 0 < 1 + δ by linarith)
  refine ⟨max Y₁ Y₂, hY₁.trans (le_max_left _ _), ?_⟩
  intro Y hY hYt
  let D := (Real.log Y) ^ (1 + δ)
  let W := (Real.log Y) ^ (11 / 18 + δ / 2 : ℝ)
  let X := K * Y * (2 * D) ^ 6
  let s := (RawTwistedCanonicalSum.inputs (rawTwistModels w hc Y hY)
    (primesOneModTwentyFourDyadic D)).filter (fun x => ⌊W⌋₊ < x.representation.v)
  obtain ⟨hD, hW, hX, hnegligible⟩ := hshape Y ((le_max_left _ _).trans hYt)
  have hY3 : 3 ≤ Y := hY₁.trans ((le_max_left _ _).trans hYt)
  have hlogY : 0 < Real.log Y := Real.log_pos (by linarith)
  have hheight : K₀ * Y * (2 * D) ^ 6 ≤ X :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left K₀ 1) hY.le) (by positivity)
  have hmem (x : RawTwistInput) (hx : x ∈ s) :=
    (RawTwistedCanonicalSum.mem_inputs (rawTwistModels w hc Y hY)
      (primesOneModTwentyFourDyadic D) x).mp (Finset.mem_filter.mp hx).1
  have hmodels (x : RawTwistInput) (hx : x ∈ s) :=
    (mem_rawTwistModels w hc Y hY x.1).mp (hmem x hx).1
  have hlarge (x : RawTwistInput) (hx : x ∈ s) : W < (x.representation.v : ℝ) :=
    (Nat.floor_lt (zero_le_one.trans hW)).mp (Finset.mem_filter.mp hx).2
  have hb := hbound Y D X W hY hD hX hW hheight s
    (fun x hx => (hmodels x hx).1)
    (by
      intro x hx ha
      have hp := hwa _ (hmodels x hx).1
      simpa only [ha, Int.cast_zero, zero_div, lt_self_iff_false] using hp)
    (fun x hx => (hmodels x hx).2) (fun x hx => (hmem x hx).2.1)
    (fun x hx => (hmem x hx).2.2) hlarge
  have hp : (1 / 32 : ℝ) * D / Real.log D ≤
      (primesOneModTwentyFourDyadic D).card := by
    dsimp only [D]
    simpa only [Real.log_rpow hlogY] using hprimes Y ((le_max_right _ _).trans hYt)
  calc
    _ ≤ C * X ^ (5 / 6 : ℝ) * (Real.log X / Real.log D) * logUpperLoss X * W ^ (-9 : ℝ) := hb
    _ ≤ (ε / 32) * Y ^ (5 / 6 : ℝ) * D / Real.log D := hnegligible
    _ = (ε * Y ^ (5 / 6 : ℝ)) * ((1 / 32 : ℝ) * D / Real.log D) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

#print axioms LogLowerParameters.central_tail_shape_negligible
#print axioms actual_largeScaling_raw_central_log_negligible

end EllipticFirstMoment
