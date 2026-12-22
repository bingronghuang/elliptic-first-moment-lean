import EllipticFirstMoment.LogUpperAllHeights
import EllipticFirstMoment.LogPrimitiveTransfer
import EllipticFirstMoment.ActualCentralAllHeights
import EllipticFirstMoment.RawTwistCentralSupport

set_option autoImplicit false
set_option maxHeartbeats 2400000

/-! Large canonical scales in the actual central total. At each scale
the output fibers are controlled by the proved logarithmic prime-twist
multiplicity. The exact deletion factor is retained until Abel summation.
This source awaits coordinated compilation and printed-axiom review. -/

namespace EllipticFirstMoment
open scoped BigOperators Classical

theorem logUpperLoss_mono {X Y : ℝ} (hX : 2 ≤ X) (hXY : X ≤ Y) :
    logUpperLoss X ≤ logUpperLoss Y := by
  have hl : Real.log (2 * X) ≤ Real.log (2 * Y) :=
    Real.log_le_log (by linarith) (by linarith)
  have hll := Real.log_le_log (zero_lt_one.trans_le (logUpper_log_ge_one hX)) hl
  have hJ : 0 ≤ 1 + Real.log (Real.log (2 * X)) := by
    have := Real.log_nonneg (logUpper_log_ge_one hX)
    linarith
  exact mul_le_mul (Real.sqrt_le_sqrt hl) (add_le_add le_rfl hll) hJ (Real.sqrt_nonneg _)

/-- The upper theorem is used at the true scaled height; the family is
empty if that height is below two. Only the outer logarithm is enlarged. -/
theorem scaled_actual_central_log_upper
    (hupper : ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
      centralMoment ellipticCentralValue X ≤ C * X ^ (5 / 6 : ℝ) * logUpperLoss X) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ v : ℕ, 0 < v →
      centralMoment ellipticCentralValue (X / (v : ℝ) ^ 12) ≤
        C * X ^ (5 / 6 : ℝ) * logUpperLoss X / (v : ℝ) ^ 10 := by
  obtain ⟨C, hC, hb⟩ := hupper
  refine ⟨C, hC, ?_⟩
  intro X hX v hv
  have hX0 : 0 < X := by linarith
  have hv0 : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hscale : X / (v : ℝ) ^ 12 ≤ X := div_le_self hX0.le (one_le_pow₀ hv1)
  have hshape : (X / (v : ℝ) ^ 12) ^ (5 / 6 : ℝ) =
      X ^ (5 / 6 : ℝ) / (v : ℝ) ^ 10 := by
    rw [Real.div_rpow hX0.le (by positivity), ← Real.rpow_natCast_mul hv0.le]
    norm_num
  by_cases hsmall : 2 ≤ X / (v : ℝ) ^ 12
  · calc
      _ ≤ C * (X / (v : ℝ) ^ 12) ^ (5 / 6 : ℝ) *
          logUpperLoss (X / (v : ℝ) ^ 12) := hb _ hsmall
      _ ≤ C * (X / (v : ℝ) ^ 12) ^ (5 / 6 : ℝ) * logUpperLoss X :=
        mul_le_mul_of_nonneg_left (logUpperLoss_mono hsmall hscale) (by positivity)
      _ = _ := by rw [hshape]; ring
  · rw [actualCentralMoment_zero_of_lt_four (by linarith)]
    exact div_nonneg (mul_nonneg (by positivity) (logUpperLoss_nonneg hX)) (by positivity)

namespace RawTwistInput

theorem fixed_scale_weighted_sum_log_le (s : Finset RawTwistInput) (t : Finset ShortModel)
    (v : ℕ) (weight : RawTwistInput → ℝ) (value : ShortModel → ℝ)
    {B D X : ℝ} (hB : 0 ≤ B) (hD : 1 < D) (hX : 1 ≤ X)
    (hmap : ∀ x ∈ s, x.output ∈ t)
    (hd : ∀ x ∈ s, x.2.Prime) (hDP : ∀ x ∈ s, D ≤ (x.2 : ℝ))
    (hv : ∀ x ∈ s, x.representation.v = v)
    (ha : ∀ F ∈ t, F.a ≠ 0) (hax : ∀ F ∈ t, (F.a.natAbs : ℝ) ≤ X)
    (hweight : ∀ x ∈ s, weight x ≤ B)
    (hvalue : ∀ F ∈ t, 0 ≤ value F) :
    (∑ x ∈ s, weight x * value x.output) ≤
      (B * (Real.log X / (2 * Real.log D))) * ∑ F ∈ t, value F := by
  have hden : 0 < 2 * Real.log D := by have := Real.log_pos hD; positivity
  have hfiber (F : ShortModel) (hF : F ∈ t) :
      ((s.filter (fun x => x.output = F)).card : ℝ) ≤ Real.log X / (2 * Real.log D) := by
    have he : s.filter (fun x => x.output = F) =
        s.filter (fun x => x.output = F ∧ x.representation.v = v) := by
      apply Finset.filter_congr
      intro x hx
      simp [hv x hx]
    rw [he]
    exact (fixed_scale_fiber_card_log_le s F (ha F hF) v hD hd hDP).trans
      (div_le_div_of_nonneg_right
        (Real.log_le_log (Nat.cast_pos.mpr (Int.natAbs_pos.mpr (ha F hF))) (hax F hF)) hden.le)
  calc
    _ ≤ B * ∑ x ∈ s, value x.output := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun x hx =>
        mul_le_mul_of_nonneg_right (hweight x hx) (hvalue _ (hmap x hx)))
    _ = B * ∑ F ∈ t, ((s.filter (fun x => x.output = F)).card : ℝ) * value F := by
      rw [sum_comp_eq_sum_fiber_card s t RawTwistInput.output value hmap]
    _ ≤ B * ∑ F ∈ t, (Real.log X / (2 * Real.log D)) * value F :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun F hF =>
        mul_le_mul_of_nonneg_right (hfiber F hF) (hvalue F hF))) hB
    _ = _ := by rw [← Finset.mul_sum]; ring

end RawTwistInput

/-- The actual large-scale central tail with logarithmic twist
multiplicity. No first moment, fiber bound, or deletion estimate is an
extra paper-specific hypothesis. The independent upper theorem is used. -/
theorem actual_largeScaling_raw_central_logarithmic_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hLS : GallagherHybridLargeSieveInput) (hOLS : GallagherOrdinaryLargeSieveInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (hGamma : ClassicalGammaVerticalLogInput) (hcond : EllipticArithmeticConductorInput)
    (hAFE : EllipticAsymmetricAFEInput) (hFE : EllipticFunctionalEquationInput)
    (hN : EllipticCentralNonnegativityInput) (hMean : ClassicalPrimeProductMeanInput)
    (hAbel : ClassicalPositiveAbelTailInput) (w : ℝ × ℝ → ℂ)
    (hw : Continuous w) (hc : HasCompactSupport w) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧
      ∀ Y D X Z : ℝ, 0 < Y → 1 < D → 2 ≤ X → 1 ≤ Z →
      K * Y * (2 * D) ^ 6 ≤ X → ∀ s : Finset RawTwistInput,
      (∀ x ∈ s, scaledModelWeight w Y x.1.val ≠ 0) →
      (∀ x ∈ s, x.1.val.a ≠ 0) →
      (∀ x ∈ s, x.1.val.PrimitiveAtTwoThree) →
      (∀ x ∈ s, x.2 ∈ primesOneModTwentyFourDyadic D) →
      (∀ x ∈ s, ¬ (x.2 : ℤ) ∣ x.1.val.discriminant) →
      (∀ x ∈ s, Z < (x.representation.v : ℝ)) →
      rawTwistCentralTotal w Y s ≤
        C * X ^ (5 / 6 : ℝ) * (Real.log X / Real.log D) * logUpperLoss X * Z ^ (-9 : ℝ) := by
  obtain ⟨K, W, hK, hW, hweight⟩ := compact_scaledModelWeight_control hw hc
  obtain ⟨Cu, hCu, hupper⟩ := scaled_actual_central_log_upper
    (actual_first_moment_logarithmic_upper_all_ge_two
      poisson hMS hLS hOLS hH hMertens hGamma hcond hAFE hFE hN)
  obtain ⟨Ct, hCt, htail⟩ := deletionWeightProduct_tail_ten hMean hAbel
  refine ⟨K, W * Cu * Ct / 2, hK, by positivity, ?_⟩
  intro Y D X Z hY hD hX hZ hheight s hs ha h23 hd hgood hlarge
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hD0 : 0 ≤ D := by linarith
  have hlogX := Real.log_nonneg hX1
  have hlogD := Real.log_pos hD
  have hloss := logUpperLoss_nonneg hX
  let L := Real.log X / (2 * Real.log D)
  have hL : 0 ≤ L := div_nonneg hlogX (by positivity)
  let R := s.image (fun x => x.representation.v)
  have hdP (x : RawTwistInput) (hx : x ∈ s) :=
    (mem_primesOneModTwentyFourDyadic hD0 x.2).mp (hd x hx)
  have hR (v : ℕ) (hv : v ∈ R) : 0 < v ∧ Z < (v : ℝ) := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨ShortModel.primitiveScale_pos x.1, hlarge x hx⟩
  have hmap (x : RawTwistInput) (hx : x ∈ s) :
      x.output ∈ heightFamily (X / (x.representation.v : ℝ) ^ 12) := by
    apply (mem_heightFamily _ x.output).mpr
    have hvpos : (0 : ℝ) < x.representation.v :=
      Nat.cast_pos.mpr (ShortModel.primitiveScale_pos x.1)
    apply x.output_inFamily (hdP x hx).1 (hgood x hx)
    have hraw := (hweight Y hY).2.2 _ (hs x hx)
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg x.2) (hdP x hx).2.2.2 6
    calc
      _ ≤ (2 * D) ^ 6 * (x.1.val.height : ℝ) := mul_le_mul_of_nonneg_right hpow
        (by exact_mod_cast x.1.val.height_nonneg)
      _ ≤ (2 * D) ^ 6 * (K * Y) := mul_le_mul_of_nonneg_left hraw (by positivity)
      _ ≤ X := by simpa only [mul_comm] using hheight
      _ = (x.representation.v : ℝ) ^ 12 * (X / (x.representation.v : ℝ) ^ 12) := by
        field_simp [ne_of_gt hvpos]
  have hWbound (x : RawTwistInput) (hx : x ∈ s) :
      rawTwistCentralWeight w Y x ≤ W * deletionWeightProduct x.representation.v := by
    have hv6 := ShortModel.primitiveScale_coprime_six x.1 (h23 x hx)
    have hwr : (scaledModelWeight w Y x.1.val).re ≤ W :=
      (Complex.re_le_norm _).trans ((hweight Y hY).2.1 _)
    have hcenter := (le_abs_self (modelDeletionCenter x.output x.representation.v)).trans
      (modelDeletionCenter_abs_le_deletionWeightProduct hH x.output _ hv6)
    exact mul_le_mul hwr hcenter (modelDeletionCenter_pos hH x.output hv6).le hW.le
  have hfixed (v : ℕ) (hv : v ∈ R) :
      (∑ x ∈ s.filter (fun x => x.representation.v = v),
        rawTwistCentralWeight w Y x * ellipticCentralValue x.output.curve) ≤
      (W * deletionWeightProduct v * L) *
        centralMoment ellipticCentralValue (X / (v : ℝ) ^ 12) := by
    let sv := s.filter (fun x => x.representation.v = v)
    let t := (heightFamily (X / (v : ℝ) ^ 12)).filter (fun F => F.a ≠ 0)
    have hvalue (F : ShortModel) (hF : F ∈ heightFamily (X / (v : ℝ) ^ 12)) :
        0 ≤ ellipticCentralValue F.curve :=
      hN _ (F.curve_isElliptic ((mem_heightFamily _ F).mp hF).1)
    have hvt : (0 : ℝ) < v := Nat.cast_pos.mpr (hR v hv).1
    have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast (hR v hv).1
    have hscale : X / (v : ℝ) ^ 12 ≤ X := div_le_self hX0.le (one_le_pow₀ hv1)
    have hmapv (x : RawTwistInput) (hx : x ∈ sv) : x.output ∈ t := by
      obtain ⟨hxs, hxv⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨?_, x.output_a_ne_zero (hdP x hxs).1 (ha x hxs)⟩
      simpa only [hxv] using hmap x hxs
    have hax (F : ShortModel) (hF : F ∈ t) : (F.a.natAbs : ℝ) ≤ X := by
      have hint : (F.a.natAbs : ℤ) ≤ F.height := by
        simpa only [Int.natCast_natAbs] using F.abs_a_le_height
      have hcast : ((F.a.natAbs : ℤ) : ℝ) ≤ (F.height : ℝ) := (Int.cast_le).mpr hint
      have hreal : (F.a.natAbs : ℝ) ≤ (F.height : ℝ) := by
        simpa only [Int.cast_natCast] using hcast
      exact (hreal.trans ((mem_heightFamily _ F).mp (Finset.mem_filter.mp hF).1).2.2).trans hscale
    have hb := RawTwistInput.fixed_scale_weighted_sum_log_le sv t v
      (rawTwistCentralWeight w Y) (fun F => ellipticCentralValue F.curve)
      (mul_nonneg hW.le (deletionWeightProduct_nonneg v)) hD hX1 hmapv
      (fun x hx => (hdP x (Finset.mem_filter.mp hx).1).1)
      (fun x hx => (hdP x (Finset.mem_filter.mp hx).1).2.2.1.le)
      (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun F hF => (Finset.mem_filter.mp hF).2) hax
      (by
        intro x hx
        obtain ⟨hxs, hxv⟩ := Finset.mem_filter.mp hx
        simpa only [hxv] using hWbound x hxs)
      (fun F hF => hvalue F (Finset.mem_filter.mp hF).1)
    have hsum : (∑ F ∈ t, ellipticCentralValue F.curve) ≤
        centralMoment ellipticCentralValue (X / (v : ℝ) ^ 12) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun F hF _ => hvalue F hF)
    exact hb.trans (mul_le_mul_of_nonneg_left hsum
      (mul_nonneg (mul_nonneg hW.le (deletionWeightProduct_nonneg v)) hL))
  have hgroup : rawTwistCentralTotal w Y s ≤
      ∑ v ∈ R, (W * deletionWeightProduct v * L) *
        centralMoment ellipticCentralValue (X / (v : ℝ) ^ 12) := by
    calc
      _ = ∑ v ∈ R, ∑ x ∈ s.filter (fun x => x.representation.v = v),
          rawTwistCentralWeight w Y x * ellipticCentralValue x.output.curve :=
        (Finset.sum_fiberwise_of_maps_to
          (show ∀ x ∈ s, x.representation.v ∈ R from
            fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩)
          (fun x => rawTwistCentralWeight w Y x * ellipticCentralValue x.output.curve)).symm
      _ ≤ _ := Finset.sum_le_sum hfixed
  have ht := htail Z hZ R (fun v hv => (hR v hv).2)
  calc
    _ ≤ ∑ v ∈ R, (W * deletionWeightProduct v * L) *
        centralMoment ellipticCentralValue (X / (v : ℝ) ^ 12) := hgroup
    _ ≤ ∑ v ∈ R, (W * deletionWeightProduct v * L) *
        (Cu * X ^ (5 / 6 : ℝ) * logUpperLoss X / (v : ℝ) ^ 10) :=
      Finset.sum_le_sum (fun v hv => mul_le_mul_of_nonneg_left
        (hupper X hX v (hR v hv).1)
        (mul_nonneg (mul_nonneg hW.le (deletionWeightProduct_nonneg v)) hL))
    _ = (W * L * Cu * X ^ (5 / 6 : ℝ) * logUpperLoss X) *
        ∑ v ∈ R, deletionWeightProduct v / (v : ℝ) ^ 10 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ ≤ (W * L * Cu * X ^ (5 / 6 : ℝ) * logUpperLoss X) * (Ct * Z ^ (-9 : ℝ)) :=
      mul_le_mul_of_nonneg_left ht (mul_nonneg (by positivity) hloss)
    _ = _ := by dsimp only [L]; field_simp [hlogD.ne'] <;> ring

#print axioms logUpperLoss_mono
#print axioms scaled_actual_central_log_upper
#print axioms RawTwistInput.fixed_scale_weighted_sum_log_le
#print axioms actual_largeScaling_raw_central_logarithmic_bound

end EllipticFirstMoment
