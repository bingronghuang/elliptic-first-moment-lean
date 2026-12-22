import EllipticFirstMoment.RawTransfer
import EllipticFirstMoment.FormalCentralValue
import EllipticFirstMoment.CompactModelWeight
import EllipticFirstMoment.DivisorGrowth

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Transfer of the actual deleted central values to the height family

The source consists of actual nonsingular raw models and prime twists.
Its output is the twist of the proved canonical primitive normalization.
The smooth weight and the deleted reciprocal Euler product are explicit.
Their bounds, the divisor multiplicity, the height map, and central
nonnegativity give the finite transfer used in bridge:primitive-transfer.

The constant is selected before the height, twist interval, scaling
cutoff, and finite source subset. The source lower bound and the removal
of large scaling factors are not assumed to be proved by this file.
Only Hasse and central nonnegativity are classical inputs.

Development source awaiting compilation and printed-axiom review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

theorem modelDeletionCenter_abs_subpolynomial (hH : PrimeCubicHasseInput)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : ShortModel) (v : ℕ), 0 < v → v.Coprime 6 →
      |modelDeletionCenter E v| ≤ C * (v : ℝ) ^ η := by
  obtain ⟨C, hC, hprod⟩ := EulerDeletion.primeDeletion_product_subpolynomial hη
  refine ⟨C, hC, ?_⟩
  intro E v hv hv6
  have hlocal (p : EulerDeletion.DeletionPrime v) :
      |primeCubicCoeff p.val E.a E.b 1| ≤ 2 := by
    letI : Fact p.val.Prime := ⟨EulerDeletion.primeLabel_prime v p⟩
    have hp : 3 < p.val := lt_trans (by decide : 3 < 4)
      (EulerDeletion.primeLabel_four_lt hv6 p)
    simpa only [Nat.cast_one, one_add_one_eq_two] using
      primeCubicCoeff_abs_le_succ hH hp E.a E.b 1
  unfold modelDeletionCenter
  rw [EulerDeletion.deletionCenter_eq_coeff_sum]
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
    _ ≤ ∏ p : EulerDeletion.DeletionPrime v,
        (1 + 2 / Real.sqrt (EulerDeletion.primeLabel v p) +
          1 / (EulerDeletion.primeLabel v p : ℝ)) :=
      EulerDeletion.deletionCoeff_weighted_abs_sum_le _ _ _ hlocal
    _ ≤ _ := hprod v hv

noncomputable def rawTwistCentralWeight (w : ℝ × ℝ → ℂ) (Y : ℝ)
    (x : RawTwistInput) : ℝ :=
  (scaledModelWeight w Y x.1.val).re *
    modelDeletionCenter x.output x.representation.v

noncomputable def rawTwistCentralTotal (w : ℝ × ℝ → ℂ) (Y : ℝ)
    (s : Finset RawTwistInput) : ℝ :=
  ∑ x ∈ s, rawTwistCentralWeight w Y x * ellipticCentralValue x.output.curve

/-- The precise height bound of the actual twisting map follows from
the support height and d<=2D; no height-map hypothesis is retained. -/
theorem RawTwistInput.output_inFamily_of_support_bound (x : RawTwistInput)
    {K Y D X : ℝ} (hD : 0 ≤ D) (hX : 0 ≤ X)
    (hd : x.2.Prime) (hgood : ¬ (x.2 : ℤ) ∣ x.1.val.discriminant)
    (hdD : (x.2 : ℝ) ≤ 2 * D) (hraw : (x.1.val.height : ℝ) ≤ K * Y)
    (hheight : K * Y * (2 * D) ^ 6 ≤ X) : x.output.InFamily X := by
  have hv1 : (1 : ℝ) ≤ x.representation.v := by
    exact_mod_cast ShortModel.primitiveScale_pos x.1
  have hv12 : 1 ≤ (x.representation.v : ℝ) ^ 12 := one_le_pow₀ hv1
  apply x.output_inFamily hd hgood
  calc
    _ ≤ (2 * D) ^ 6 * (x.1.val.height : ℝ) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hdD 6)
        (by exact_mod_cast x.1.val.height_nonneg)
    _ ≤ (2 * D) ^ 6 * (K * Y) :=
      mul_le_mul_of_nonneg_left hraw (pow_nonneg (by positivity) _)
    _ ≤ X := by simpa only [mul_comm] using hheight
    _ ≤ (x.representation.v : ℝ) ^ 12 * X :=
      le_mul_of_one_le_left hX hv12

/-- Actual nonnegative deleted central values, with the original raw
weight and canonical output curve. -/
theorem rawTwistCentralTotal_nonneg (hH : PrimeCubicHasseInput)
    (hN : EllipticCentralNonnegativityInput) (w : ℝ × ℝ → ℂ)
    (hw0 : ∀ z, 0 ≤ (w z).re) (Y : ℝ) (s : Finset RawTwistInput)
    (hd : ∀ x ∈ s, x.2.Prime)
    (h23 : ∀ x ∈ s, x.1.val.PrimitiveAtTwoThree) :
    0 ≤ rawTwistCentralTotal w Y s := by
  apply Finset.sum_nonneg
  intro x hx
  have hspec := ShortModel.primitiveModel_spec x.1
  have hΔ : x.output.discriminant ≠ 0 :=
    (x.representation.model).discriminant_twist_ne_zero hspec.2.1 x.2
      (by exact_mod_cast (hd x hx).ne_zero)
  exact mul_nonneg
    (mul_nonneg (hw0 _)
      (modelDeletionCenter_pos hH x.output
        (ShortModel.primitiveScale_coprime_six x.1 (h23 x hx))).le)
    (hN _ (x.output.curve_isElliptic hΔ))

/-- The finite primitive-transfer estimate for the manuscript's actual
central values. All source and target objects are integral short models.
The divisor count and the deletion loss are proved within the project.
The sum may be any finite subset satisfying the displayed support and
local restrictions, in particular the small-scaling part of the raw total. -/
theorem actual_rawTwist_primitive_transfer (hH : PrimeCubicHasseInput)
    (hN : EllipticCentralNonnegativityInput) (w : ℝ × ℝ → ℂ)
    (hw : Continuous w) (hc : HasCompactSupport w) {η : ℝ} (hη : 0 < η) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧
      ∀ Y D X : ℝ, 0 < Y → 0 ≤ D → 1 ≤ X → K * Y * (2 * D) ^ 6 ≤ X →
      ∀ V : ℕ, 1 ≤ V → ∀ s : Finset RawTwistInput,
      (∀ x ∈ s, scaledModelWeight w Y x.1.val ≠ 0) →
      (∀ x ∈ s, x.1.val.a ≠ 0) →
      (∀ x ∈ s, x.1.val.PrimitiveAtTwoThree) →
      (∀ x ∈ s, x.2.Prime) →
      (∀ x ∈ s, ¬ (x.2 : ℤ) ∣ x.1.val.discriminant) →
      (∀ x ∈ s, (x.2 : ℝ) ≤ 2 * D) →
      (∀ x ∈ s, x.representation.v ≤ V) →
      rawTwistCentralTotal w Y s ≤
        C * X ^ η * (V : ℝ) ^ (1 + η) * centralMoment ellipticCentralValue X := by
  obtain ⟨K, W, hK, hW, hweight⟩ := compact_scaledModelWeight_control hw hc
  obtain ⟨Cρ, hCρ, hρ⟩ := modelDeletionCenter_abs_subpolynomial hH hη
  obtain ⟨Cτ, hCτ, hτ⟩ := card_divisors_subpolynomial hη
  refine ⟨K, W * Cρ * Cτ, hK, mul_pos (mul_pos hW hCρ) hCτ, ?_⟩
  intro Y D X hY hD hX hheight V hV s hs ha h23 hd hgood hdD hv
  let t := (heightFamily X).filter (fun F => F.a ≠ 0)
  have hmap (x : RawTwistInput) (hx : x ∈ s) : x.output ∈ t := by
    apply Finset.mem_filter.mpr
    refine ⟨(mem_heightFamily X x.output).mpr ?_, x.output_a_ne_zero (hd x hx) (ha x hx)⟩
    exact x.output_inFamily_of_support_bound hD (zero_le_one.trans hX) (hd x hx)
      (hgood x hx) (hdD x hx) ((hweight Y hY).2.2 _ (hs x hx)) hheight
  have hvalue (F : ShortModel) (hF : F ∈ heightFamily X) :
      0 ≤ ellipticCentralValue F.curve :=
    hN _ (F.curve_isElliptic ((mem_heightFamily X F).mp hF).1)
  have hWbound (x : RawTwistInput) (hx : x ∈ s) :
      rawTwistCentralWeight w Y x ≤ W * Cρ * (V : ℝ) ^ η := by
    have hvpos : 0 < x.representation.v := ShortModel.primitiveScale_pos x.1
    have hv6 := ShortModel.primitiveScale_coprime_six x.1 (h23 x hx)
    have hwr : (scaledModelWeight w Y x.1.val).re ≤ W :=
      (Complex.re_le_norm _).trans ((hweight Y hY).2.1 _)
    have hcenter : modelDeletionCenter x.output x.representation.v ≤ Cρ * (V : ℝ) ^ η :=
      (le_abs_self _).trans ((hρ x.output _ hvpos hv6).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hv x hx) hη.le) hCρ.le))
    exact (mul_le_mul hwr hcenter (modelDeletionCenter_pos hH x.output hv6).le hW.le).trans_eq
      (by ring)
  have hτX (F : ShortModel) (hF : F ∈ t) :
      (F.a.natAbs.divisors.card : ℝ) ≤ Cτ * X ^ η := by
    obtain ⟨hFX, haF⟩ := Finset.mem_filter.mp hF
    have hnat : 0 < F.a.natAbs := Int.natAbs_pos.mpr haF
    have hbound : (F.a.natAbs : ℝ) ≤ X := by
      have hcast : (F.a.natAbs : ℝ) ≤ (F.height : ℝ) := by
        have hint : (F.a.natAbs : ℤ) ≤ F.height := by
          simpa only [Int.natCast_natAbs] using F.abs_a_le_height
        have hreal : ((F.a.natAbs : ℤ) : ℝ) ≤ (F.height : ℝ) :=
          (Int.cast_le).mpr hint
        simpa only [Int.cast_natCast] using hreal
      exact hcast.trans ((mem_heightFamily X F).mp hFX).2.2
    exact (hτ F.a.natAbs hnat).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hbound hη.le) hCτ.le)
  have hsum : (∑ F ∈ t, (F.a.natAbs.divisors.card : ℝ) * ellipticCentralValue F.curve) ≤
      (Cτ * X ^ η) * centralMoment ellipticCentralValue X := by
    calc
      _ ≤ ∑ F ∈ t, (Cτ * X ^ η) * ellipticCentralValue F.curve :=
        Finset.sum_le_sum (fun F hF => mul_le_mul_of_nonneg_right (hτX F hF)
          (hvalue F (Finset.mem_filter.mp hF).1))
      _ = (Cτ * X ^ η) * ∑ F ∈ t, ellipticCentralValue F.curve :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun F hF _ => hvalue F hF)) (by positivity)
  have htransfer := RawTwistInput.weighted_sum_le s t V (rawTwistCentralWeight w Y)
    (fun F => ellipticCentralValue F.curve) (W * Cρ * (V : ℝ) ^ η) hmap hd hv
    (fun F hF => (Finset.mem_filter.mp hF).2) (by positivity) hWbound
    (fun F hF => hvalue F (Finset.mem_filter.mp hF).1)
  have hVpos : (0 : ℝ) < V := Nat.cast_pos.mpr (by omega)
  have hVpow : (V : ℝ) ^ (1 + η) = (V : ℝ) * (V : ℝ) ^ η := by
    rw [Real.rpow_add hVpos, Real.rpow_one]
  calc
    _ ≤ (W * Cρ * (V : ℝ) ^ η) * V *
        ∑ F ∈ t, (F.a.natAbs.divisors.card : ℝ) * ellipticCentralValue F.curve := htransfer
    _ ≤ (W * Cρ * (V : ℝ) ^ η) * V *
        ((Cτ * X ^ η) * centralMoment ellipticCentralValue X) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by rw [hVpow]; ring

#print axioms modelDeletionCenter_abs_subpolynomial
#print axioms rawTwistCentralWeight
#print axioms rawTwistCentralTotal
#print axioms RawTwistInput.output_inFamily_of_support_bound
#print axioms rawTwistCentralTotal_nonneg
#print axioms actual_rawTwist_primitive_transfer

end EllipticFirstMoment
