import EllipticFirstMoment.ActualAFE
import EllipticFirstMoment.ActualCompactUpper
import EllipticFirstMoment.PrimitiveScaling

set_option autoImplicit false

/-!
# The actual formal central value and positive enlargement

For a nonsingular model with the manuscript's small-prime primitivity,
use its proved unique primitive normalization and the concrete finite
Euler deletion product. Singular models and models with kappa=0 have
value zero. Primitive models recover the actual analytic central value.

Central nonnegativity is a separately named classical input: the
elliptic specialization of Waldspurger's formula, with the precise
Baruch--Mao Theorem 4.1 normalization and zero case recorded in
UPSTREAM_UPPER_ZH.md. No bound for a model family is an input.

The final positive enlargement uses the actual height family and an
actual compact height weight. Its covering condition is the pointwise
condition that this weight is at least one on that family.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

/-- Classical central nonnegativity for actual elliptic L-values in the
analytic normalization with central point 1/2. This is an explicit
parameter, not a project axiom or a statement about formal models. -/
def EllipticCentralNonnegativityInput : Prop :=
  ∀ W : WeierstrassCurve ℚ, W.IsElliptic → 0 ≤ ellipticCentralValue W

/-- At scale prime to six these are the actual reciprocal local factors
at the deleted primes, all of which are greater than three. -/
noncomputable def modelDeletionCenter (E : ShortModel) (v : ℕ) : ℝ :=
  EulerDeletion.deletionCenter (EulerDeletion.primeLabel v)
    (fun p => primeCubicCoeff p.val E.a E.b 1)
    (fun p => primeCubicGood p.val E.a E.b)

theorem modelDeletionCenter_one (E : ShortModel) : modelDeletionCenter E 1 = 1 := by
  letI : IsEmpty (EulerDeletion.DeletionPrime 1) :=
    ⟨fun p => by simpa using p.property⟩
  simp [modelDeletionCenter, EulerDeletion.deletionCenter]

theorem modelDeletionCenter_pos (hH : PrimeCubicHasseInput)
    (E : ShortModel) {v : ℕ} (hv6 : v.Coprime 6) : 0 < modelDeletionCenter E v := by
  apply EulerDeletion.primeDeletionCenter_pos hv6
  intro p
  letI : Fact p.val.Prime := ⟨EulerDeletion.primeLabel_prime v p⟩
  have hp : 3 < p.val := lt_trans (by decide : 3 < 4)
    (EulerDeletion.primeLabel_four_lt hv6 p)
  simpa only [Nat.cast_one, one_add_one_eq_two] using
    primeCubicCoeff_abs_le_succ hH hp E.a E.b 1

namespace ShortModel

theorem primitiveNormalization_of_primitive (E : ShortModel) (hΔ : E.discriminant ≠ 0)
    (hE : E.Primitive) :
    primitiveScale ⟨E, hΔ⟩ = 1 ∧ primitiveModel ⟨E, hΔ⟩ = E := by
  have hs := primitiveModel_spec ⟨E, hΔ⟩
  have heq : (primitiveModel ⟨E, hΔ⟩).scale (primitiveScale ⟨E, hΔ⟩) = E.scale 1 := by
    simpa only [scale_one] using hs.2.2.symm
  exact primitiveScaling_unique _ E hs.1 hE _ 1
    (primitiveScale_pos ⟨E, hΔ⟩) (by decide) heq

end ShortModel

/-- The central value attached to the full formal model. The small-prime
mask is the manuscript's local primitivity condition, not global primitivity. -/
noncomputable def rawFormalCentralValue (E : ShortModel) : ℝ :=
  if hΔ : E.discriminant ≠ 0 then
    if E.PrimitiveAtTwoThree then
      modelDeletionCenter (ShortModel.primitiveModel ⟨E, hΔ⟩)
        (ShortModel.primitiveScale ⟨E, hΔ⟩) *
          ellipticCentralValue (ShortModel.primitiveModel ⟨E, hΔ⟩).curve
    else 0
  else 0

theorem rawFormalCentralValue_eq_actual (E : ShortModel)
    (hE : E.Primitive) (hΔ : E.discriminant ≠ 0) :
    rawFormalCentralValue E = ellipticCentralValue E.curve := by
  have h23 : E.PrimitiveAtTwoThree := ⟨hE 2 (by decide), hE 3 (by decide)⟩
  have hn := E.primitiveNormalization_of_primitive hΔ hE
  simp only [rawFormalCentralValue, dite_eq_left hΔ, ite_eq_left h23,
    hn.1, hn.2, modelDeletionCenter_one, one_mul]

theorem rawFormalCentralValue_nonneg (hH : PrimeCubicHasseInput)
    (hN : EllipticCentralNonnegativityInput) (E : ShortModel) :
    0 ≤ rawFormalCentralValue E := by
  unfold rawFormalCentralValue
  split_ifs with hΔ h23
  · have hs := ShortModel.primitiveModel_spec ⟨E, hΔ⟩
    exact mul_nonneg
      (modelDeletionCenter_pos hH _ (ShortModel.primitiveScale_coprime_six ⟨E, hΔ⟩ h23)).le
      (hN _ ((ShortModel.primitiveModel ⟨E, hΔ⟩).curve_isElliptic hs.2.1))
  · exact le_refl 0
  · exact le_refl 0

/-- Compact support supplies genuine summability before comparing the
finite primitive height sum with the full raw model sum. -/
theorem weighted_rawFormalCentralValue_summable
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : HasCompactSupport (w : ℝ × ℝ → ℂ))
    {X : ℝ} (hX : 0 < X) :
    Summable (fun E : ShortModel =>
      (ActualCompactUpper.heightModelWeight w X E).re * rawFormalCentralValue E) := by
  let hf := ActualCompactUpper.heightModelWeight_support_finite w hw hX
  have hs : HasSum (fun E : ShortModel =>
      (ActualCompactUpper.heightModelWeight w X E).re * rawFormalCentralValue E)
      (∑ E ∈ hf.toFinset,
        (ActualCompactUpper.heightModelWeight w X E).re * rawFormalCentralValue E) := by
    apply hasSum_sum_of_ne_finset_zero
    intro E hE
    have hz : ActualCompactUpper.heightModelWeight w X E = 0 := by
      by_contra hne
      exact hE (hf.mem_toFinset.mpr hne)
    rw [hz, Complex.zero_re, zero_mul]
  exact hs.summable

/-- eq:positive-enlargement for the actual height family and the concrete
raw central value. No first-moment bound or enlargement inequality is assumed. -/
theorem actual_centralMoment_positive_enlargement
    (hH : PrimeCubicHasseInput) (hN : EllipticCentralNonnegativityInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : HasCompactSupport (w : ℝ × ℝ → ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) {X : ℝ} (hX : 0 < X)
    (hcover : ∀ E ∈ heightFamily X, 1 ≤ (ActualCompactUpper.heightModelWeight w X E).re) :
    0 ≤ centralMoment ellipticCentralValue X ∧
      centralMoment ellipticCentralValue X ≤
        ∑' E : ShortModel,
          (ActualCompactUpper.heightModelWeight w X E).re * rawFormalCentralValue E := by
  have hnonneg (E : ShortModel) (hE : E ∈ heightFamily X) :
      0 ≤ ellipticCentralValue E.curve :=
    hN E.curve (E.curve_isElliptic ((mem_heightFamily X E).mp hE).1)
  refine ⟨Finset.sum_nonneg hnonneg, ?_⟩
  have hs := weighted_rawFormalCentralValue_summable w hw hX
  calc
    _ ≤ ∑ E ∈ heightFamily X,
        (ActualCompactUpper.heightModelWeight w X E).re * rawFormalCentralValue E := by
      apply Finset.sum_le_sum
      intro E hE
      have hf := (mem_heightFamily X E).mp hE
      rw [rawFormalCentralValue_eq_actual E hf.2.1 hf.1]
      exact le_mul_of_one_le_left (hnonneg E hE) (hcover E hE)
    _ ≤ _ := hs.sum_le_tsum (heightFamily X)
      (fun E _ => mul_nonneg (hw0 _) (rawFormalCentralValue_nonneg hH hN E))

#print axioms EllipticCentralNonnegativityInput
#print axioms modelDeletionCenter
#print axioms modelDeletionCenter_one
#print axioms modelDeletionCenter_pos
#print axioms ShortModel.primitiveNormalization_of_primitive
#print axioms rawFormalCentralValue
#print axioms rawFormalCentralValue_eq_actual
#print axioms rawFormalCentralValue_nonneg
#print axioms weighted_rawFormalCentralValue_summable
#print axioms actual_centralMoment_positive_enlargement

end EllipticFirstMoment
