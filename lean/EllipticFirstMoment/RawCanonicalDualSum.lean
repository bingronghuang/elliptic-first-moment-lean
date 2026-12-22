import EllipticFirstMoment.RawCentralWeightedAFE
import EllipticFirstMoment.ActualDeletedDualBound

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Canonical finite reindexing of the actual raw dual sum

The original compact nonsingular support is filtered by the small-prime
condition; all removed dual terms are zero. Its actual canonical labels
(v,E0) are injective because E=E0.scale v. The image is a finite set, and
its projection onto v gives a finite set of positive integers prime to six.

The original height weight is exactly the primitive-model weight at
X/v^12, retaining both constants 4 and 27. After the actual root-number
norm is removed, the finite label sum is enlarged to the product of its
two finite projections. Each model sum is then bounded by its genuine
compactly supported tsum, giving the existing weightedDeletedMean with
the actual length N_E0*d/U. No infinite reindexing or model mean estimate
is assumed. Source awaiting root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

/-- Exact scaling of the manuscript's original height weight. -/
theorem ActualCompactUpper.heightModelWeight_scale
    (w : 𝓢(ℝ × ℝ, ℂ)) {X : ℝ} (hX : 0 < X) (E : ShortModel)
    {v : ℕ} (hv : 0 < v) :
    ActualCompactUpper.heightModelWeight w X (E.scale (v : ℤ)) =
      ActualCompactUpper.heightModelWeight w (X / (v : ℝ) ^ 12) E := by
  have hvR : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hthird : ((v : ℝ) ^ 12) ^ (1 / 3 : ℝ) = (v : ℝ) ^ 4 := by
    rw [← Real.rpow_natCast_mul hvR.le]
    norm_num
  have hhalf : ((v : ℝ) ^ 12) ^ (1 / 2 : ℝ) = (v : ℝ) ^ 6 := by
    rw [← Real.rpow_natCast_mul hvR.le]
    norm_num
  have hA : ((X / (v : ℝ) ^ 12) / 4) ^ (1 / 3 : ℝ) =
      (X / 4) ^ (1 / 3 : ℝ) / (v : ℝ) ^ 4 := by
    rw [show (X / (v : ℝ) ^ 12) / 4 = (X / 4) / (v : ℝ) ^ 12 by ring,
      Real.div_rpow (by positivity) (by positivity), hthird]
  have hB : Real.sqrt ((X / (v : ℝ) ^ 12) / 27) =
      Real.sqrt (X / 27) / (v : ℝ) ^ 6 := by
    rw [show (X / (v : ℝ) ^ 12) / 27 = (X / 27) / (v : ℝ) ^ 12 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_eq_rpow ((v : ℝ) ^ 12), hhalf]
  unfold ActualCompactUpper.heightModelWeight
  apply congrArg (w : ℝ × ℝ → ℂ)
  apply Prod.ext
  · simp only [ShortModel.scale, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    rw [hA]
    simp only [div_div_eq_mul_div]
    ring
  · simp only [ShortModel.scale, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    rw [hB]
    simp only [div_div_eq_mul_div]
    ring

namespace RawCanonicalDualSum

/-- The literal canonical scaling label for a nonsingular integral model. -/
noncomputable def canonicalLabel (E : {E : ShortModel // E.discriminant ≠ 0}) :
    ℕ × ShortModel :=
  (ShortModel.primitiveScale E, ShortModel.primitiveModel E)

theorem canonicalLabel_injective : Function.Injective canonicalLabel := by
  intro E F h
  apply Subtype.ext
  calc
    E.val = (ShortModel.primitiveModel E).scale (ShortModel.primitiveScale E) :=
      (ShortModel.primitiveModel_spec E).2.2
    _ = (ShortModel.primitiveModel F).scale (ShortModel.primitiveScale F) :=
      congrArg (fun z : ℕ × ShortModel => z.2.scale (z.1 : ℤ)) h
    _ = F.val := (ShortModel.primitiveModel_spec F).2.2.symm

private theorem rawDeletedDualTerm_zero_of_not_small_primitive
    (E : ShortModel) (h23 : ¬ E.PrimitiveAtTwoThree) (U : ℝ) :
    rawDeletedDualTerm E U = 0 := by
  unfold rawDeletedDualTerm
  split_ifs <;> simp_all

end RawCanonicalDualSum

/-- The exact canonical raw dual sum is bounded by the existing actual
divisor/model means over a finite set of scaling integers. This set is
constructed from the original support; its only retained properties are
positivity and coprimality with six, as required by the scaling-sum bounds. -/
theorem rawCanonicalDualSum_le_weightedDeletedMeans
    (hFE : EllipticFunctionalEquationInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw0 : ∀ z, 0 ≤ (w z).re)
    (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) {X : ℝ} (hX : 0 < X) (U : ℝ) :
    ∃ R : Finset ℕ, (∀ v ∈ R, 0 < v ∧ v.Coprime 6) ∧
      (∑ E ∈ RawSmoothedFirstMoment.nonsingularSupport w hc X hX,
        (ActualCompactUpper.heightModelWeight w X E).re * ‖rawDeletedDualTerm E U‖) ≤
      ∑ v ∈ R, ActualDeletedDualBound.weightedDeletedMean w (X / (v : ℝ) ^ 12) v
        (fun d E => (ellipticFEConductor E.curve : ℝ) * d / U) (fun _ => 1) := by
  let S := RawSmoothedFirstMoment.nonsingularSupport w hc X hX
  let T : Finset {E : ShortModel // E.discriminant ≠ 0} :=
    (S.filter (fun E => E.PrimitiveAtTwoThree)).subtype
      (fun E => E.discriminant ≠ 0)
  let L : Finset (ℕ × ShortModel) := T.image RawCanonicalDualSum.canonicalLabel
  let R : Finset ℕ := L.image Prod.fst
  let M : Finset ShortModel := L.image Prod.snd
  let f : ShortModel → ℝ := fun E =>
    (ActualCompactUpper.heightModelWeight w X E).re * ‖rawDeletedDualTerm E U‖
  let B : ℕ → ShortModel → ℝ := fun v E =>
    (ActualCompactUpper.heightModelWeight w (X / (v : ℝ) ^ 12) E).re *
      (∑ d ∈ (EulerDeletion.radical v ^ 2).divisors,
        |ActualDeletedDualBound.modelDeletionCoeff E v d| / Real.sqrt d *
          ‖actualSmoothedPolynomial E (fun _ => 1)
            ((ellipticFEConductor E.curve : ℝ) * d / U)‖)
  have hT (E : {E : ShortModel // E.discriminant ≠ 0}) (hE : E ∈ T) :
      E.val ∈ S ∧ E.val.PrimitiveAtTwoThree := by
    simpa only [T, Finset.mem_subtype, Finset.mem_filter] using hE
  have hR : ∀ v ∈ R, 0 < v ∧ v.Coprime 6 := by
    intro v hv
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨ShortModel.primitiveScale_pos E,
      ShortModel.primitiveScale_coprime_six E (hT E hE).2⟩
  have hM : ∀ E ∈ M, E.Primitive ∧ E.discriminant ≠ 0 := by
    intro E hE
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨(ShortModel.primitiveModel_spec F).1, (ShortModel.primitiveModel_spec F).2.1⟩
  have hB : ∀ v E, 0 ≤ B v E := by
    intro v E
    dsimp only [B]
    apply mul_nonneg (hw0 _)
    apply Finset.sum_nonneg
    intro d _
    exact mul_nonneg (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg _)
  refine ⟨R, hR, ?_⟩
  have hfilter : (∑ E ∈ S, f E) =
      ∑ E ∈ S.filter (fun E => E.PrimitiveAtTwoThree), f E := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro E _
    by_cases h23 : E.PrimitiveAtTwoThree
    · rw [if_pos h23]
    · rw [if_neg h23]
      simp only [f,
        RawCanonicalDualSum.rawDeletedDualTerm_zero_of_not_small_primitive E h23 U,
        norm_zero, mul_zero]
  have hsubtype : (∑ E ∈ S.filter (fun E => E.PrimitiveAtTwoThree), f E) =
      ∑ E ∈ T, f E.val := by
    symm
    exact Finset.sum_subtype_of_mem f (fun E hE =>
      ((RawSmoothedFirstMoment.mem_nonsingularSupport w hc hX E).mp
        (Finset.mem_filter.mp hE).1).2)
  have hpoint (E : {E : ShortModel // E.discriminant ≠ 0}) (hE : E ∈ T) :
      f E.val ≤ B (RawCanonicalDualSum.canonicalLabel E).1
        (RawCanonicalDualSum.canonicalLabel E).2 := by
    have hnorm := rawDeletedDualTerm_norm_le hFE E.val E.property (hT E hE).2 U
    have hweight :
        ActualCompactUpper.heightModelWeight w X E.val =
          ActualCompactUpper.heightModelWeight w (X / (ShortModel.primitiveScale E : ℝ) ^ 12)
            (ShortModel.primitiveModel E) := by
      calc
        _ = ActualCompactUpper.heightModelWeight w X
            ((ShortModel.primitiveModel E).scale (ShortModel.primitiveScale E)) :=
          congrArg (ActualCompactUpper.heightModelWeight w X) (ShortModel.primitiveModel_spec E).2.2
        _ = _ := ActualCompactUpper.heightModelWeight_scale w hX _ (ShortModel.primitiveScale_pos E)
    change (ActualCompactUpper.heightModelWeight w X E.val).re * ‖rawDeletedDualTerm E.val U‖ ≤
      (ActualCompactUpper.heightModelWeight w (X / (ShortModel.primitiveScale E : ℝ) ^ 12)
        (ShortModel.primitiveModel E)).re *
      (∑ d ∈ (EulerDeletion.radical (ShortModel.primitiveScale E) ^ 2).divisors,
        |ActualDeletedDualBound.modelDeletionCoeff (ShortModel.primitiveModel E)
          (ShortModel.primitiveScale E) d| / Real.sqrt d *
          ‖actualSmoothedPolynomial (ShortModel.primitiveModel E) (fun _ => 1)
            ((ellipticFEConductor (ShortModel.primitiveModel E).curve : ℝ) * d / U)‖)
    rw [← hweight]
    exact mul_le_mul_of_nonneg_left hnorm (hw0 _)
  have himage : (∑ E ∈ T,
      B (RawCanonicalDualSum.canonicalLabel E).1 (RawCanonicalDualSum.canonicalLabel E).2) =
      ∑ z ∈ L, B z.1 z.2 := by
    symm
    apply Finset.sum_image
    intro E _ F _ h
    exact RawCanonicalDualSum.canonicalLabel_injective h
  have hsubset : L ⊆ R ×ˢ M := by
    intro z hz
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨z, hz, rfl⟩, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩
  have hmean (v : ℕ) (hv : v ∈ R) :
      (∑ E ∈ M, B v E) ≤
        ActualDeletedDualBound.weightedDeletedMean w (X / (v : ℝ) ^ 12) v
          (fun d E => (ellipticFEConductor E.curve : ℝ) * d / U) (fun _ => 1) := by
    have hvR : (0 : ℝ) < v := Nat.cast_pos.mpr (hR v hv).1
    have hY : 0 < X / (v : ℝ) ^ 12 := by positivity
    have hsum : Summable (fun E : ShortModel =>
        if E.Primitive ∧ E.discriminant ≠ 0 then B v E else 0) :=
      (ActualCompactUpper.compact_primitive_weighted_hasSum w hc hY
        (fun E => ∑ d ∈ (EulerDeletion.radical v ^ 2).divisors,
          |ActualDeletedDualBound.modelDeletionCoeff E v d| / Real.sqrt d *
            ‖actualSmoothedPolynomial E (fun _ => 1)
              ((ellipticFEConductor E.curve : ℝ) * d / U)‖)).summable
    rw [ActualDeletedDualBound.weightedDeletedMean_eq_model_sum w hc hY]
    calc
      _ = ∑ E ∈ M, if E.Primitive ∧ E.discriminant ≠ 0 then B v E else 0 := by
        apply Finset.sum_congr rfl
        intro E hE
        rw [if_pos (hM E hE)]
      _ ≤ ∑' E : ShortModel, if E.Primitive ∧ E.discriminant ≠ 0 then B v E else 0 :=
        hsum.sum_le_tsum M (fun E _ => by
          split_ifs
          · exact hB v E
          · exact le_refl 0)
      _ = _ := rfl
  change (∑ E ∈ S, f E) ≤ _
  calc
    _ = ∑ E ∈ T, f E.val := hfilter.trans hsubtype
    _ ≤ ∑ E ∈ T,
        B (RawCanonicalDualSum.canonicalLabel E).1 (RawCanonicalDualSum.canonicalLabel E).2 :=
      Finset.sum_le_sum hpoint
    _ = ∑ z ∈ L, B z.1 z.2 := himage
    _ ≤ ∑ z ∈ R ×ˢ M, B z.1 z.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun z _ _ => hB z.1 z.2)
    _ = ∑ v ∈ R, ∑ E ∈ M, B v E := Finset.sum_product R M (fun z => B z.1 z.2)
    _ ≤ _ := Finset.sum_le_sum hmean

#print axioms ActualCompactUpper.heightModelWeight_scale
#print axioms RawCanonicalDualSum.canonicalLabel
#print axioms RawCanonicalDualSum.canonicalLabel_injective
#print axioms rawCanonicalDualSum_le_weightedDeletedMeans

end EllipticFirstMoment
