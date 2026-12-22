import EllipticFirstMoment.ActualSignedDualSmoothing
import EllipticFirstMoment.ActualConductorDualSum

set_option autoImplicit false

/-!
# Actual support geometry for the signed dual

Compact support gives the height bound at Y/v^12. The actual arithmetic
conductor is at most 32 times that height, and k divides rad(v)^2.
These proved facts give the common v^(-10) scale for the covariance
smoothing. The positive first-coordinate support also supplies the
negative discriminant used in the root correction, including after
canonical primitive normalization.
Development source awaiting root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

theorem scaledModelWeight_discriminant_neg (w : ℝ × ℝ → ℂ)
    (hwa : ∀ z, w z ≠ 0 → 0 < z.1) {Y : ℝ} (hY : 0 < Y)
    (E : ShortModel) (hweight : scaledModelWeight w Y E ≠ 0) :
    E.discriminant < 0 := by
  have hcoord := hwa _ hweight
  change 0 < (E.a : ℝ) / Y ^ (1 / 3 : ℝ) at hcoord
  have hapos : 0 < (E.a : ℝ) :=
    (div_pos_iff_of_pos_right (by positivity : 0 < Y ^ (1 / 3 : ℝ))).mp hcoord
  have ha : (0 : ℤ) < E.a := by exact_mod_cast hapos
  have ha3 : 0 < E.a ^ 3 := pow_pos ha _
  change -16 * (4 * E.a ^ 3 + 27 * E.b ^ 2) < 0
  nlinarith [sq_nonneg E.b]

theorem RawTwistInput.primitive_discriminant_neg_of_support
    (x : RawTwistInput) (w : ℝ × ℝ → ℂ)
    (hwa : ∀ z, w z ≠ 0 → 0 < z.1) {Y : ℝ} (hY : 0 < Y)
    (hweight : scaledModelWeight w Y x.1.val ≠ 0) :
    x.representation.model.discriminant < 0 := by
  have hraw := scaledModelWeight_discriminant_neg w hwa hY x.1.val hweight
  have hv : (0 : ℤ) < x.representation.v := by
    exact_mod_cast ShortModel.primitiveScale_pos x.1
  have heq := congrArg ShortModel.discriminant x.raw_eq_scale
  rw [ShortModel.discriminant_scale] at heq
  by_contra h
  have hp := mul_nonneg (pow_nonneg hv.le 12) (le_of_not_gt h)
  rw [← heq] at hp
  exact (not_le_of_gt hraw) hp

/-- The constant is fixed before Y,U,v,k and the primitive model.
The support uses the original manuscript weight scaled by Y/v^12. -/
theorem actualDeletedCovarianceScale_on_support
    (hcond : EllipticArithmeticConductorInput) (w : ℝ × ℝ → ℂ)
    (hw : Continuous w) (hc : HasCompactSupport w) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y U : ℝ, 0 < Y → 0 < U →
      ∀ v : ℕ, 0 < v → ∀ k ∈ (EulerDeletion.radical v ^ 2).divisors,
      ∀ E : ShortModel, E.discriminant ≠ 0 →
        scaledModelWeight w (Y / (v : ℝ) ^ 12) E ≠ 0 →
          0 < actualDeletedCovarianceScale E k U ∧
          actualDeletedCovarianceScale E k U ≤ (C * Y / U) / (v : ℝ) ^ 10 := by
  obtain ⟨K, W, hK, _hW, hcontrol⟩ := compact_scaledModelWeight_control hw hc
  refine ⟨32 * K, by positivity, ?_⟩
  intro Y U hY hU v hv k hk E hΔ hweight
  have hvpos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hk)
  have hN := ActualConductorDualSum.conductor_pos_and_le_height hcond E hΔ
  have hNpos := hN.1
  have hheight := (hcontrol (Y / (v : ℝ) ^ 12) (by positivity)).2.2 E hweight
  have hNY : (ellipticFEConductor E.curve : ℝ) ≤ ((32 * K) * Y) / (v : ℝ) ^ 12 := by
    calc
      _ ≤ 32 * (E.height : ℝ) := hN.2
      _ ≤ 32 * (K * (Y / (v : ℝ) ^ 12)) :=
        mul_le_mul_of_nonneg_left hheight (by norm_num)
      _ = _ := by ring
  have hbase := EulerDeletion.prime_deleted_dual_length_bound hv hk
    (by positivity : 0 ≤ (32 * K) * Y) hU hNY
  have hpi : 1 ≤ 2 * Real.pi := by nlinarith [Real.pi_gt_three]
  refine ⟨by unfold actualDeletedCovarianceScale; positivity, ?_⟩
  calc
    _ = ((ellipticFEConductor E.curve : ℝ) * k / U) / (2 * Real.pi) := by
      unfold actualDeletedCovarianceScale
      ring
    _ ≤ (ellipticFEConductor E.curve : ℝ) * k / U :=
      div_le_self (by positivity) hpi
    _ ≤ _ := by simpa only [div_div] using hbase

/-- d<=2D gives the genuine common exponential scale C*Y*D^2/(U*v^10).
Its positivity and bound are conclusions, not smoothing hypotheses. -/
theorem actualDeletedCovarianceTwistScale_on_support
    (hcond : EllipticArithmeticConductorInput) (w : ℝ × ℝ → ℂ)
    (hw : Continuous w) (hc : HasCompactSupport w) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y U D : ℝ, 0 < Y → 0 < U → 0 < D →
      ∀ v : ℕ, 0 < v → ∀ k ∈ (EulerDeletion.radical v ^ 2).divisors,
      ∀ d : ℕ, 0 < d → (d : ℝ) ≤ 2 * D →
      ∀ E : ShortModel, E.discriminant ≠ 0 →
        scaledModelWeight w (Y / (v : ℝ) ^ 12) E ≠ 0 →
          0 < actualDeletedCovarianceScale E k U * (d : ℝ) ^ 2 ∧
          actualDeletedCovarianceScale E k U * (d : ℝ) ^ 2 ≤
            (C * Y * D ^ 2 / U) / (v : ℝ) ^ 10 := by
  obtain ⟨C, hC, hscale⟩ := actualDeletedCovarianceScale_on_support hcond w hw hc
  refine ⟨4 * C, by positivity, ?_⟩
  intro Y U D hY hU hD v hv k hk d hd hdD E hΔ hweight
  have hs := hscale Y U hY hU v hv k hk E hΔ hweight
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  refine ⟨mul_pos hs.1 (pow_pos hdpos _), ?_⟩
  calc
    _ ≤ ((C * Y / U) / (v : ℝ) ^ 10) * (2 * D) ^ 2 :=
      mul_le_mul hs.2 (pow_le_pow_left₀ hdpos.le hdD 2) (sq_nonneg _) (by positivity)
    _ = _ := by ring

#print axioms scaledModelWeight_discriminant_neg
#print axioms RawTwistInput.primitive_discriminant_neg_of_support
#print axioms actualDeletedCovarianceScale_on_support
#print axioms actualDeletedCovarianceTwistScale_on_support

end EllipticFirstMoment
