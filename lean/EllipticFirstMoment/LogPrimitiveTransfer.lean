import EllipticFirstMoment.LogTwistMultiplicity
import EllipticFirstMoment.LogDeletionAverage

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-! The actual primitive transfer with logarithmic twist multiplicity.
The source is the canonical raw-model map, and the scale weights are the
actual finite Euler deletion products. Awaiting coordinated compilation. -/

namespace EllipticFirstMoment

open scoped BigOperators Classical

theorem modelDeletionCenter_abs_le_deletionWeightProduct (hH : PrimeCubicHasseInput)
    (E : ShortModel) (v : ℕ) (hv6 : v.Coprime 6) :
    |modelDeletionCenter E v| ≤ deletionWeightProduct v := by
  have hlocal (p : EulerDeletion.DeletionPrime v) :
      |primeCubicCoeff p.val E.a E.b 1| ≤ 2 := by
    letI : Fact p.val.Prime := ⟨EulerDeletion.primeLabel_prime v p⟩
    have hp : 3 < p.val := lt_trans (by decide : 3 < 4)
      (EulerDeletion.primeLabel_four_lt hv6 p)
    simpa only [Nat.cast_one, one_add_one_eq_two] using
      primeCubicCoeff_abs_le_succ hH hp E.a E.b 1
  unfold modelDeletionCenter
  rw [EulerDeletion.deletionCenter_eq_coeff_sum, deletionWeightProduct_eq]
  calc
    _ ≤ ∑ d ∈ EulerDeletion.deletionIndices (EulerDeletion.primeLabel v),
        |EulerDeletion.deletionCoeff (EulerDeletion.primeLabel v)
          (fun p => primeCubicCoeff p.val E.a E.b 1)
          (fun p => primeCubicGood p.val E.a E.b) d / Real.sqrt d| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ d ∈ EulerDeletion.deletionIndices (EulerDeletion.primeLabel v),
        |EulerDeletion.deletionCoeff (EulerDeletion.primeLabel v)
          (fun p => primeCubicCoeff p.val E.a E.b 1)
          (fun p => primeCubicGood p.val E.a E.b) d| / Real.sqrt d := by
      apply Finset.sum_congr rfl
      intro d _
      rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg (d : ℝ))]
    _ ≤ _ := EulerDeletion.deletionCoeff_weighted_abs_sum_le _ _ _ hlocal

namespace RawTwistInput

/-- Finite weighted transfer retaining the sum of scale weights. The
logarithmic fiber bound is proved from the actual twisting coefficients. -/
theorem weighted_sum_log_le (s : Finset RawTwistInput) (t : Finset ShortModel)
    (V : ℕ) (f : ℕ → ℝ) (weight : RawTwistInput → ℝ) (value : ShortModel → ℝ)
    {W D X : ℝ} (hW : 0 ≤ W) (hD : 1 < D) (hX : 1 ≤ X)
    (hf : ∀ v, 0 ≤ f v)
    (hmap : ∀ x ∈ s, x.output ∈ t)
    (hd : ∀ x ∈ s, x.2.Prime) (hDP : ∀ x ∈ s, D ≤ (x.2 : ℝ))
    (hv : ∀ x ∈ s, x.representation.v ≤ V)
    (ha : ∀ F ∈ t, F.a ≠ 0) (hax : ∀ F ∈ t, (F.a.natAbs : ℝ) ≤ X)
    (hweight : ∀ x ∈ s, weight x ≤ W * f x.representation.v)
    (hvalue : ∀ F ∈ t, 0 ≤ value F) :
    (∑ x ∈ s, weight x * value x.output) ≤
      (W * (Real.log X / (2 * Real.log D)) * (∑ v ∈ Finset.Icc 1 V, f v)) *
        ∑ F ∈ t, value F := by
  have hden : 0 < 2 * Real.log D := by have := Real.log_pos hD; positivity
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg hX
  have hfiber (F : ShortModel) (hF : F ∈ t) :
      (∑ x ∈ s.filter (fun x => x.output = F), f x.representation.v) ≤
        (Real.log X / (2 * Real.log D)) * ∑ v ∈ Finset.Icc 1 V, f v := by
    have hlog : Real.log F.a.natAbs ≤ Real.log X :=
      Real.log_le_log (Nat.cast_pos.mpr (Int.natAbs_pos.mpr (ha F hF))) (hax F hF)
    exact (weighted_fiber_log_le s F (ha F hF) V f hf hD hd hDP hv).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlog hden.le)
        (Finset.sum_nonneg (fun v _ => hf v)))
  calc
    _ ≤ ∑ x ∈ s, (W * f x.representation.v) * value x.output :=
      Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_right
        (hweight x hx) (hvalue _ (hmap x hx)))
    _ = ∑ F ∈ t, ∑ x ∈ s.filter (fun x => x.output = F),
        (W * f x.representation.v) * value x.output :=
      (Finset.sum_fiberwise_of_maps_to hmap
        (fun x => (W * f x.representation.v) * value x.output)).symm
    _ = ∑ F ∈ t, W *
        (∑ x ∈ s.filter (fun x => x.output = F), f x.representation.v) * value F := by
      apply Finset.sum_congr rfl
      intro F hF
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    _ ≤ ∑ F ∈ t, W *
        ((Real.log X / (2 * Real.log D)) * (∑ v ∈ Finset.Icc 1 V, f v)) * value F :=
      Finset.sum_le_sum (fun F hF => mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hfiber F hF) hW) (hvalue F hF))
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      ring

end RawTwistInput

/-- The small-scaling transfer on actual primitive output curves. The
only extra classical input is the generic nonnegative prime-product mean;
neither a multiplicity bound nor a manuscript estimate is assumed. -/
theorem actual_rawTwist_primitive_transfer_logarithmic
    (hH : PrimeCubicHasseInput) (hN : EllipticCentralNonnegativityInput)
    (hMean : ClassicalPrimeProductMeanInput) (w : ℝ × ℝ → ℂ)
    (hw : Continuous w) (hc : HasCompactSupport w) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧
      ∀ Y D X : ℝ, 0 < Y → 1 < D → 1 ≤ X → K * Y * (2 * D) ^ 6 ≤ X →
      ∀ V : ℕ, 1 ≤ V → ∀ s : Finset RawTwistInput,
      (∀ x ∈ s, scaledModelWeight w Y x.1.val ≠ 0) →
      (∀ x ∈ s, x.1.val.a ≠ 0) →
      (∀ x ∈ s, x.1.val.PrimitiveAtTwoThree) →
      (∀ x ∈ s, x.2.Prime) →
      (∀ x ∈ s, ¬ (x.2 : ℤ) ∣ x.1.val.discriminant) →
      (∀ x ∈ s, D ≤ (x.2 : ℝ) ∧ (x.2 : ℝ) ≤ 2 * D) →
      (∀ x ∈ s, x.representation.v ≤ V) →
      rawTwistCentralTotal w Y s ≤
        C * (V : ℝ) * (Real.log X / Real.log D) * centralMoment ellipticCentralValue X := by
  obtain ⟨K, W, hK, hW, hweight⟩ := compact_scaledModelWeight_control hw hc
  obtain ⟨C₀, hC₀, hmean⟩ := deletionWeightProduct_mean hMean
  refine ⟨K, W * C₀ / 2, hK, by positivity, ?_⟩
  intro Y D X hY hD hX hheight V hV s hs ha h23 hd hgood hdD hv
  let t := (heightFamily X).filter (fun F => F.a ≠ 0)
  have hmap (x : RawTwistInput) (hx : x ∈ s) : x.output ∈ t := by
    apply Finset.mem_filter.mpr
    refine ⟨(mem_heightFamily X x.output).mpr ?_, x.output_a_ne_zero (hd x hx) (ha x hx)⟩
    exact x.output_inFamily_of_support_bound (by linarith) (by linarith)
      (hd x hx) (hgood x hx) (hdD x hx).2 ((hweight Y hY).2.2 _ (hs x hx)) hheight
  have hvalue (F : ShortModel) (hF : F ∈ heightFamily X) :
      0 ≤ ellipticCentralValue F.curve :=
    hN _ (F.curve_isElliptic ((mem_heightFamily X F).mp hF).1)
  have hWbound (x : RawTwistInput) (hx : x ∈ s) :
      rawTwistCentralWeight w Y x ≤ W * deletionWeightProduct x.representation.v := by
    have hv6 := ShortModel.primitiveScale_coprime_six x.1 (h23 x hx)
    have hwr : (scaledModelWeight w Y x.1.val).re ≤ W :=
      (Complex.re_le_norm _).trans ((hweight Y hY).2.1 _)
    have hcenter := (le_abs_self (modelDeletionCenter x.output x.representation.v)).trans
      (modelDeletionCenter_abs_le_deletionWeightProduct hH x.output _ hv6)
    exact mul_le_mul hwr hcenter (modelDeletionCenter_pos hH x.output hv6).le hW.le
  have hax (F : ShortModel) (hF : F ∈ t) : (F.a.natAbs : ℝ) ≤ X := by
    have hcast : (F.a.natAbs : ℝ) ≤ (F.height : ℝ) := by
      have hint : (F.a.natAbs : ℤ) ≤ F.height := by
        simpa only [Int.natCast_natAbs] using F.abs_a_le_height
      have hreal : ((F.a.natAbs : ℤ) : ℝ) ≤ (F.height : ℝ) :=
        (Int.cast_le).mpr hint
      simpa only [Int.cast_natCast] using hreal
    exact hcast.trans ((mem_heightFamily X F).mp (Finset.mem_filter.mp hF).1).2.2
  have htransfer := RawTwistInput.weighted_sum_log_le s t V deletionWeightProduct
    (rawTwistCentralWeight w Y) (fun F => ellipticCentralValue F.curve)
    hW.le hD hX deletionWeightProduct_nonneg hmap hd (fun x hx => (hdD x hx).1) hv
    (fun F hF => (Finset.mem_filter.mp hF).2) hax hWbound
    (fun F hF => hvalue F (Finset.mem_filter.mp hF).1)
  have hVreal : (1 : ℝ) ≤ V := by exact_mod_cast hV
  have hmeanV := hmean (V : ℝ) hVreal (Finset.Icc 1 V) (fun v hv =>
    ⟨(Finset.mem_Icc.mp hv).1, by exact_mod_cast (Finset.mem_Icc.mp hv).2⟩)
  have hsum : (∑ F ∈ t, ellipticCentralValue F.curve) ≤ centralMoment ellipticCentralValue X :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun F hF _ => hvalue F hF)
  have hsum0 : 0 ≤ ∑ F ∈ t, ellipticCentralValue F.curve :=
    Finset.sum_nonneg (fun F hF => hvalue F (Finset.mem_filter.mp hF).1)
  have hlogX := Real.log_nonneg hX
  have hlogD := Real.log_pos hD
  calc
    _ ≤ (W * (Real.log X / (2 * Real.log D)) *
        (∑ v ∈ Finset.Icc 1 V, deletionWeightProduct v)) *
          ∑ F ∈ t, ellipticCentralValue F.curve := htransfer
    _ ≤ (W * (Real.log X / (2 * Real.log D)) * (C₀ * V)) *
        centralMoment ellipticCentralValue X :=
      mul_le_mul (mul_le_mul_of_nonneg_left hmeanV (by positivity)) hsum hsum0 (by positivity)
    _ = _ := by field_simp [hlogD.ne'] <;> ring

#print axioms modelDeletionCenter_abs_le_deletionWeightProduct
#print axioms RawTwistInput.weighted_sum_log_le
#print axioms actual_rawTwist_primitive_transfer_logarithmic

end EllipticFirstMoment
