import EllipticFirstMoment.RawTwistCentralSupport
import EllipticFirstMoment.ActualCentralAllHeights
import EllipticFirstMoment.ReciprocalSquareTail

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Removing large scaling factors from the actual central total

For fixed canonical scale and prime twist the output map is injective.
The finite sum is therefore enlarged to the actual height family at
X/v^12. The independently proved upper bound applies at every positive
height, including empty terminal families. The elementary v tail uses
the existing inverse-square tail estimate.

The lower bound for the raw total is not an input or a conclusion here.
All central values, deleted products, heights and prime sets are actual
objects. Source awaiting compilation and printed-axiom review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

theorem sum_large_scaling_rpow_le {η Z : ℝ} (hη : η ≤ 1) (hZ : 1 ≤ Z)
    (R : Finset ℕ) (hR : ∀ v ∈ R, Z < (v : ℝ)) :
    (∑ v ∈ R, (v : ℝ) ^ (-10 + η)) ≤ 2 * Z ^ (-9 + η) := by
  have hZpos : 0 < Z := zero_lt_one.trans_le hZ
  have hpoint (v : ℕ) (hv : v ∈ R) :
      (v : ℝ) ^ (-10 + η) ≤ Z ^ (-8 + η) * ((v : ℝ) ^ 2)⁻¹ := by
    have hvpos : (0 : ℝ) < v := hZpos.trans (hR v hv)
    have hp : (v : ℝ) ^ (-10 + η) = (v : ℝ) ^ (-8 + η) * ((v : ℝ) ^ 2)⁻¹ := by
      rw [show (-10 + η : ℝ) = (-8 + η) + (-2) by ring, Real.rpow_add hvpos,
        Real.rpow_neg hvpos.le, Real.rpow_two]
    rw [hp]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hZpos (hR v hv).le (by linarith)) (by positivity)
  have hp : Z ^ (-8 + η) / Z = Z ^ (-9 + η) := by
    calc
      _ = Z ^ (-8 + η) / Z ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = Z ^ ((-8 + η) - 1) := (Real.rpow_sub hZpos _ _).symm
      _ = _ := by congr 1; ring
  calc
    _ ≤ ∑ v ∈ R, Z ^ (-8 + η) * ((v : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum hpoint
    _ = Z ^ (-8 + η) * ∑ v ∈ R, ((v : ℝ) ^ 2)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ Z ^ (-8 + η) * (2 / Z) :=
      mul_le_mul_of_nonneg_left (sum_reciprocal_square_tail_le R hZ hR) (by positivity)
    _ = 2 * (Z ^ (-8 + η) / Z) := by ring
    _ = _ := by rw [hp]

namespace RawTwistInput

noncomputable def scalingTwistLabel (x : RawTwistInput) : Σ _ : ℕ × ℕ, ShortModel :=
  ⟨(x.representation.v, x.2), x.output⟩

theorem scalingTwistLabel_injOn (s : Finset RawTwistInput)
    (hd : ∀ x ∈ s, x.2.Prime) : Set.InjOn scalingTwistLabel (↑s : Set RawTwistInput) := by
  intro x hx y hy he
  have hvd := congrArg Sigma.fst he
  have hv : x.representation.v = y.representation.v := congrArg Prod.fst hvd
  have hdd : x.2 = y.2 := congrArg (fun vd : ℕ × ℕ => vd.2) hvd
  have ho : x.output = y.output := congrArg (fun z : Σ _ : ℕ × ℕ, ShortModel => z.2) he
  apply representation_injective
  apply TwistRepresentation.ext hdd hv
  apply ShortModel.twist_injective x.2 (by exact_mod_cast (hd x hx).ne_zero)
  change x.representation.model.twist x.2 = y.representation.model.twist y.2 at ho
  simpa only [← hdd] using ho

end RawTwistInput

/-- The central-moment upper bound is applied to the actual output family
at height X/v^12. The extra v-power in its epsilon loss only improves
the summable tail, so it is safely discarded for v>=1. -/
theorem scaled_central_upper_shape {η X : ℝ} (hη : 0 ≤ η) (hX : 0 < X)
    {v : ℕ} (hv : 0 < v) :
    (v : ℝ) ^ η * (X / (v : ℝ) ^ 12) ^ (5 / 6 + η : ℝ) ≤
      X ^ (5 / 6 + η : ℝ) * (v : ℝ) ^ (-10 + η) := by
  have hvpos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hp : (v : ℝ) ^ η * ((v : ℝ) ^ (12 * (5 / 6 + η)))⁻¹ =
      (v : ℝ) ^ (-10 - 11 * η) := by
    rw [← Real.rpow_neg hvpos.le, ← Real.rpow_add hvpos]
    congr 1
    ring
  calc
    _ = X ^ (5 / 6 + η : ℝ) *
        ((v : ℝ) ^ η * ((v : ℝ) ^ (12 * (5 / 6 + η)))⁻¹) := by
      rw [Real.div_rpow hX.le (by positivity), ← Real.rpow_natCast_mul hvpos.le]
      push_cast
      ring
    _ = X ^ (5 / 6 + η : ℝ) * (v : ℝ) ^ (-10 - 11 * η) := by rw [hp]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hv1 (by linarith)) (by positivity)

/-- bridge:large-v-central before choosing D=Y^delta and Z=Y^delta.
This proves the actual large-scaling estimate from the independent
upper theorem, rather than taking a family estimate as a hypothesis. -/
theorem actual_largeScaling_raw_central_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hcond : EllipticArithmeticConductorInput)
    (hAFE : EllipticAsymmetricAFEInput) (hFE : EllipticFunctionalEquationInput)
    (hN : EllipticCentralNonnegativityInput) (w : ℝ × ℝ → ℂ)
    (hw : Continuous w) (hc : HasCompactSupport w) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧
      ∀ Y D X Z : ℝ, 0 < Y → 0 ≤ D → 0 < X → 1 ≤ Z →
      K * Y * (2 * D) ^ 6 ≤ X → ∀ s : Finset RawTwistInput,
      (∀ x ∈ s, scaledModelWeight w Y x.1.val ≠ 0) →
      (∀ x ∈ s, x.1.val.PrimitiveAtTwoThree) →
      (∀ x ∈ s, x.2 ∈ primesOneModTwentyFourDyadic D) →
      (∀ x ∈ s, ¬ (x.2 : ℤ) ∣ x.1.val.discriminant) →
      (∀ x ∈ s, Z < (x.representation.v : ℝ)) →
      rawTwistCentralTotal w Y s ≤ C * D * X ^ (5 / 6 + η : ℝ) * Z ^ (-9 + η) := by
  obtain ⟨K, W, hK, hW, hweight⟩ := compact_scaledModelWeight_control hw hc
  obtain ⟨Cρ, hCρ, hρ⟩ := modelDeletionCenter_abs_subpolynomial hH hη
  obtain ⟨Cu, hCu, hupper⟩ := actual_first_moment_upper_bound_all_positive_heights
    poisson hMS hH hcond hAFE hFE hN hη
  refine ⟨K, 4 * W * Cρ * Cu, hK, by positivity, ?_⟩
  intro Y D X Z hY hD hX hZ hheight s hs h23 hd hgood hlarge
  let P := primesOneModTwentyFourDyadic D
  let R := s.image (fun x => x.representation.v)
  let T : Finset (Σ _ : ℕ × ℕ, ShortModel) :=
    (R.product P).sigma (fun vd => heightFamily (X / (vd.1 : ℝ) ^ 12))
  have hdP (x : RawTwistInput) (hx : x ∈ s) :=
    (mem_primesOneModTwentyFourDyadic hD x.2).mp (hd x hx)
  have hR (v : ℕ) (hv : v ∈ R) : 0 < v ∧ Z < (v : ℝ) := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨ShortModel.primitiveScale_pos x.1, hlarge x hx⟩
  have hmap (x : RawTwistInput) (hx : x ∈ s) : x.scalingTwistLabel ∈ T := by
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨x, hx, rfl⟩, hd x hx⟩,
      (mem_heightFamily _ x.output).mpr ?_⟩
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
  have hvalue (z : Σ _ : ℕ × ℕ, ShortModel) (hz : z ∈ T) :
      0 ≤ ellipticCentralValue z.2.curve := by
    have hzF := (Finset.mem_sigma.mp hz).2
    exact hN _ (z.2.curve_isElliptic ((mem_heightFamily _ z.2).mp hzF).1)
  have hpoint (x : RawTwistInput) (hx : x ∈ s) :
      rawTwistCentralWeight w Y x * ellipticCentralValue x.output.curve ≤
        (W * Cρ * (x.representation.v : ℝ) ^ η) * ellipticCentralValue x.output.curve := by
    have hvpos := ShortModel.primitiveScale_pos x.1
    have hv6 := ShortModel.primitiveScale_coprime_six x.1 (h23 x hx)
    have hwr := (Complex.re_le_norm (scaledModelWeight w Y x.1.val)).trans
      ((hweight Y hY).2.1 _)
    have hp := (le_abs_self (modelDeletionCenter x.output x.representation.v)).trans
      (hρ x.output _ hvpos hv6)
    apply mul_le_mul_of_nonneg_right _ (hvalue x.scalingTwistLabel (hmap x hx))
    exact (mul_le_mul hwr hp (modelDeletionCenter_pos hH x.output hv6).le hW.le).trans_eq
      (by ring)
  have hgroup : rawTwistCentralTotal w Y s ≤
      W * Cρ * (P.card : ℝ) *
        ∑ v ∈ R, (v : ℝ) ^ η * centralMoment ellipticCentralValue (X / (v : ℝ) ^ 12) := by
    calc
      _ ≤ ∑ z ∈ T, (W * Cρ * (z.1.1 : ℝ) ^ η) * ellipticCentralValue z.2.curve := by
        apply Finset.sum_le_sum_of_injOn RawTwistInput.scalingTwistLabel
          (RawTwistInput.scalingTwistLabel_injOn s (fun x hx => (hdP x hx).1))
          (by
            intro z hz
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
            exact hmap x hx)
        · exact hpoint
        · intro z hz _
          exact mul_nonneg (by positivity) (hvalue z hz)
      _ = _ := by
        simp only [T, Finset.sum_sigma, Finset.product_eq_sprod, Finset.sum_product,
          ← Finset.mul_sum, centralMoment]
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        ring
  have hscale (v : ℕ) (hv : v ∈ R) :
      (v : ℝ) ^ η * centralMoment ellipticCentralValue (X / (v : ℝ) ^ 12) ≤
        Cu * X ^ (5 / 6 + η : ℝ) * (v : ℝ) ^ (-10 + η) := by
    have hvpos : (0 : ℝ) < v := Nat.cast_pos.mpr (hR v hv).1
    calc
      _ ≤ (v : ℝ) ^ η * (Cu * (X / (v : ℝ) ^ 12) ^ (5 / 6 + η : ℝ)) :=
        mul_le_mul_of_nonneg_left (hupper _ (by positivity)) (by positivity)
      _ = Cu * ((v : ℝ) ^ η * (X / (v : ℝ) ^ 12) ^ (5 / 6 + η : ℝ)) := by ring
      _ ≤ _ := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
          (scaled_central_upper_shape hη.le hX (hR v hv).1) hCu.le
  have hPcard : (P.card : ℝ) ≤ 2 * D :=
    nat_positive_interval_card_le P (by positivity)
      (fun d hd => ((mem_primesOneModTwentyFourDyadic hD d).mp hd).1.pos)
      (fun d hd => ((mem_primesOneModTwentyFourDyadic hD d).mp hd).2.2.2)
  have htail := sum_large_scaling_rpow_le hη1 hZ R (fun v hv => (hR v hv).2)
  calc
    _ ≤ W * Cρ * (P.card : ℝ) *
        ∑ v ∈ R, (v : ℝ) ^ η * centralMoment ellipticCentralValue (X / (v : ℝ) ^ 12) := hgroup
    _ ≤ W * Cρ * (P.card : ℝ) *
        ∑ v ∈ R, Cu * X ^ (5 / 6 + η : ℝ) * (v : ℝ) ^ (-10 + η) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hscale) (by positivity)
    _ = W * Cρ * (P.card : ℝ) * (Cu * X ^ (5 / 6 + η : ℝ) *
        ∑ v ∈ R, (v : ℝ) ^ (-10 + η)) := by rw [← Finset.mul_sum]
    _ ≤ W * Cρ * (P.card : ℝ) * (Cu * X ^ (5 / 6 + η : ℝ) * (2 * Z ^ (-9 + η))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htail (by positivity)) (by positivity)
    _ ≤ W * Cρ * (2 * D) * (Cu * X ^ (5 / 6 + η : ℝ) * (2 * Z ^ (-9 + η))) := by
      gcongr
    _ = _ := by ring

#print axioms sum_large_scaling_rpow_le
#print axioms RawTwistInput.scalingTwistLabel
#print axioms RawTwistInput.scalingTwistLabel_injOn
#print axioms scaled_central_upper_shape
#print axioms actual_largeScaling_raw_central_bound

end EllipticFirstMoment
