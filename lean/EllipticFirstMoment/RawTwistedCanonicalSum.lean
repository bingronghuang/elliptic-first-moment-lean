import EllipticFirstMoment.RawTwistCentralSupport
import EllipticFirstMoment.ActualTwistedCovarianceSum
import EllipticFirstMoment.RawCanonicalDualSum

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-!
# Exact canonical reindexing of the original twisted raw total

The finite raw support determines both the scaling set and each primitive
model fiber. Reindexing preserves the signed sum: no enlargement or
pointwise absolute value is used. The original discriminant restriction
becomes exactly coprimality with the scale and with the primitive
discriminant. The weight is evaluated at Y/v^12.

Development source awaiting compilation and independent review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

theorem scaledModelWeight_scale (w : ℝ × ℝ → ℂ) {Y : ℝ} (hY : 0 < Y)
    (E : ShortModel) {v : ℕ} (hv : 0 < v) :
    scaledModelWeight w Y (E.scale v) =
      scaledModelWeight w (Y / (v : ℝ) ^ 12) E := by
  have hvR : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hthird : ((v : ℝ) ^ 12) ^ (1 / 3 : ℝ) = (v : ℝ) ^ 4 := by
    rw [← Real.rpow_natCast_mul hvR.le]
    norm_num
  have hhalf : ((v : ℝ) ^ 12) ^ (1 / 2 : ℝ) = (v : ℝ) ^ 6 := by
    rw [← Real.rpow_natCast_mul hvR.le]
    norm_num
  unfold scaledModelWeight
  apply congrArg w
  apply Prod.ext
  · simp only [ShortModel.scale, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    rw [Real.div_rpow hY.le (by positivity), hthird]
    simp only [div_div_eq_mul_div]
    ring
  · simp only [ShortModel.scale, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    rw [Real.div_rpow hY.le (by positivity), hhalf]
    simp only [div_div_eq_mul_div]
    ring

namespace RawTwistedCanonicalSum

noncomputable def scaleSet (R : Finset {E : ShortModel // E.discriminant ≠ 0}) :
    Finset ℕ := R.image ShortModel.primitiveScale

noncomputable def modelFiber (R : Finset {E : ShortModel // E.discriminant ≠ 0})
    (v : ℕ) : Finset ShortModel :=
  (R.filter (fun F => ShortModel.primitiveScale F = v)).image ShortModel.primitiveModel

theorem scaleSet_spec (R : Finset {E : ShortModel // E.discriminant ≠ 0})
    (h23 : ∀ F ∈ R, F.val.PrimitiveAtTwoThree) {v : ℕ} (hv : v ∈ scaleSet R) :
    0 < v ∧ v.Coprime 6 := by
  obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hv
  exact ⟨ShortModel.primitiveScale_pos F,
    ShortModel.primitiveScale_coprime_six F (h23 F hF)⟩

theorem modelFiber_spec (R : Finset {E : ShortModel // E.discriminant ≠ 0})
    {v : ℕ} {E : ShortModel} (hE : E ∈ modelFiber R v) :
    E.Primitive ∧ E.discriminant ≠ 0 ∧
      ∃ F ∈ R, ShortModel.primitiveScale F = v ∧ ShortModel.primitiveModel F = E := by
  obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hE
  obtain ⟨hFR, hv⟩ := Finset.mem_filter.mp hF
  exact ⟨(ShortModel.primitiveModel_spec F).1,
    (ShortModel.primitiveModel_spec F).2.1, F, hFR, hv, rfl⟩

theorem modelFiber_weight_ne_zero (w : ℝ × ℝ → ℂ) {Y : ℝ} (hY : 0 < Y)
    (R : Finset {E : ShortModel // E.discriminant ≠ 0})
    (hweight : ∀ F ∈ R, scaledModelWeight w Y F.val ≠ 0)
    {v : ℕ} {E : ShortModel} (hE : E ∈ modelFiber R v) :
    scaledModelWeight w (Y / (v : ℝ) ^ 12) E ≠ 0 := by
  obtain ⟨_, _, F, hFR, hv, hmodel⟩ := modelFiber_spec R hE
  have he : scaledModelWeight w Y F.val =
      scaledModelWeight w (Y / (v : ℝ) ^ 12) E := by
    rw [(ShortModel.primitiveModel_spec F).2.2,
      scaledModelWeight_scale w hY _ (ShortModel.primitiveScale_pos F), hv, hmodel]
  exact he ▸ hweight F hFR

/-- Finite fiber reindexing for an arbitrary signed complex summand. -/
theorem sum_canonical_fibers (R : Finset {E : ShortModel // E.discriminant ≠ 0})
    (f : ℕ → ShortModel → ℂ) :
    (∑ F ∈ R, f (ShortModel.primitiveScale F) (ShortModel.primitiveModel F)) =
      ∑ v ∈ scaleSet R, ∑ E ∈ modelFiber R v, f v E := by
  have hfiber (v : ℕ) :
      (∑ E ∈ modelFiber R v, f v E) =
        ∑ F ∈ R.filter (fun F => ShortModel.primitiveScale F = v),
          f (ShortModel.primitiveScale F) (ShortModel.primitiveModel F) := by
    rw [modelFiber, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro F hF
      rw [(Finset.mem_filter.mp hF).2]
    · intro F hF G hG hmodel
      apply RawCanonicalDualSum.canonicalLabel_injective
      exact Prod.ext ((Finset.mem_filter.mp hF).2.trans
        (Finset.mem_filter.mp hG).2.symm) hmodel
  simp_rw [hfiber]
  symm
  exact Finset.sum_fiberwise_of_maps_to
    (fun F hF => Finset.mem_image.mpr ⟨F, hF, rfl⟩)
    (fun F => f (ShortModel.primitiveScale F) (ShortModel.primitiveModel F))

/-- The actual raw models paired with good prime twists. -/
noncomputable def inputs (R : Finset {E : ShortModel // E.discriminant ≠ 0})
    (P : Finset ℕ) : Finset RawTwistInput :=
  (R.product P).filter (fun x => ¬ (x.2 : ℤ) ∣ x.1.val.discriminant)

theorem mem_inputs (R : Finset {E : ShortModel // E.discriminant ≠ 0})
    (P : Finset ℕ) (x : RawTwistInput) :
    x ∈ inputs R P ↔ x.1 ∈ R ∧ x.2 ∈ P ∧ ¬ (x.2 : ℤ) ∣ x.1.val.discriminant := by
  simp only [inputs, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]
  tauto

/-- The signed dual is reindexed exactly, with its original weights and
all good-twist restrictions. No moment or dual bound is a premise. -/
theorem actual_dual_sum_eq_canonical (w : ℝ × ℝ → ℂ) {Y : ℝ} (hY : 0 < Y)
    (R : Finset {E : ShortModel // E.discriminant ≠ 0}) (P : Finset ℕ)
    (hP : ∀ d ∈ P, d.Prime) (U : ℝ) :
    (∑ x ∈ inputs R P, ((scaledModelWeight w Y x.1.val).re : ℂ) *
      actualTwistedDeletedDual x.representation.model x.2 x.representation.v U) =
      ∑ v ∈ scaleSet R, ∑ E ∈ modelFiber R v,
        ((scaledModelWeight w (Y / (v : ℝ) ^ 12) E).re : ℂ) *
          ∑ d ∈ P.filter (fun d => v.Coprime d ∧ ¬ (d : ℤ) ∣ E.discriminant),
            actualTwistedDeletedDual E d v U := by
  let f : ℕ → ShortModel → ℂ := fun v E =>
    ((scaledModelWeight w (Y / (v : ℝ) ^ 12) E).re : ℂ) *
      ∑ d ∈ P.filter (fun d => v.Coprime d ∧ ¬ (d : ℤ) ∣ E.discriminant),
        actualTwistedDeletedDual E d v U
  have hpoint (F : {E : ShortModel // E.discriminant ≠ 0}) :
      ((scaledModelWeight w Y F.val).re : ℂ) *
        (∑ d ∈ P.filter (fun d : ℕ => ¬ (d : ℤ) ∣ F.val.discriminant),
          actualTwistedDeletedDual (ShortModel.primitiveModel F) d
            (ShortModel.primitiveScale F) U) =
      f (ShortModel.primitiveScale F) (ShortModel.primitiveModel F) := by
    have hfilter : P.filter (fun d : ℕ => ¬ (d : ℤ) ∣ F.val.discriminant) =
        P.filter (fun d => (ShortModel.primitiveScale F).Coprime d ∧
          ¬ (d : ℤ) ∣ (ShortModel.primitiveModel F).discriminant) := by
      apply Finset.filter_congr
      intro d hd
      rw [(ShortModel.primitiveModel_spec F).2.2,
        prime_good_scaled_model_iff _ _ (hP d hd)]
    rw [hfilter]
    unfold f
    congr 2
    rw [(ShortModel.primitiveModel_spec F).2.2,
      scaledModelWeight_scale w hY _ (ShortModel.primitiveScale_pos F)]
  calc
    _ = ∑ F ∈ R, ((scaledModelWeight w Y F.val).re : ℂ) *
        ∑ d ∈ P.filter (fun d : ℕ => ¬ (d : ℤ) ∣ F.val.discriminant),
          actualTwistedDeletedDual (ShortModel.primitiveModel F) d
            (ShortModel.primitiveScale F) U := by
      rw [inputs, Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product]
      simp only [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero,
        RawTwistInput.representation]
    _ = ∑ F ∈ R, f (ShortModel.primitiveScale F) (ShortModel.primitiveModel F) :=
      Finset.sum_congr rfl (fun F _ => hpoint F)
    _ = _ := sum_canonical_fibers R f

/-- The cutoff used by the primitive transfer is the literal filter of
the full raw twist family. -/
theorem inputs_small_scaling (w : ℝ × ℝ → ℂ) (hc : HasCompactSupport w)
    (Y : ℝ) (hY : 0 < Y) (D : ℝ) (V : ℕ) :
    (inputs (rawTwistModels w hc Y hY) (primesOneModTwentyFourDyadic D)).filter
        (fun x => x.representation.v ≤ V) =
      smallScalingRawTwistInputs w hc Y hY D V := by
  ext x
  simp only [inputs, smallScalingRawTwistInputs, Finset.mem_filter]
  tauto

theorem raw_total_split (w : ℝ × ℝ → ℂ) (Y : ℝ)
    (s : Finset RawTwistInput) (V : ℕ) :
    rawTwistCentralTotal w Y s =
      rawTwistCentralTotal w Y (s.filter (fun x => x.representation.v ≤ V)) +
      rawTwistCentralTotal w Y (s.filter (fun x => V < x.representation.v)) := by
  unfold rawTwistCentralTotal
  symm
  simpa only [not_le] using Finset.sum_filter_add_sum_filter_not s
    (fun x => x.representation.v ≤ V)
    (fun x => rawTwistCentralWeight w Y x * ellipticCentralValue x.output.curve)

end RawTwistedCanonicalSum

#print axioms scaledModelWeight_scale
#print axioms RawTwistedCanonicalSum.scaleSet
#print axioms RawTwistedCanonicalSum.modelFiber
#print axioms RawTwistedCanonicalSum.scaleSet_spec
#print axioms RawTwistedCanonicalSum.modelFiber_spec
#print axioms RawTwistedCanonicalSum.modelFiber_weight_ne_zero
#print axioms RawTwistedCanonicalSum.sum_canonical_fibers
#print axioms RawTwistedCanonicalSum.inputs
#print axioms RawTwistedCanonicalSum.mem_inputs
#print axioms RawTwistedCanonicalSum.actual_dual_sum_eq_canonical
#print axioms RawTwistedCanonicalSum.inputs_small_scaling
#print axioms RawTwistedCanonicalSum.raw_total_split

end EllipticFirstMoment
