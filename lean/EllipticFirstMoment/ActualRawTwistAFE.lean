import EllipticFirstMoment.ActualRawSignedDual

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
# The original raw twisted total and its full integer formal mean

The first term is a sum over all integer models, including its original
small-prime coefficient mask. Compact weight support makes the model
sum finite. Positive first-coordinate support excludes singular models,
and the proved zero-mask identity removes models nonprimitive at two or
three. The resulting finite sum is exactly the first term of the actual
raw twisted AFE; its second term is the original signed dual total.
No lower bound for either total or formal mean is assumed.
Development source awaiting root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

/-- The unnormalized full integer mean for one prime twist. The formal
coefficient already contains smallKappa; no second mask is multiplied. -/
noncomputable def rawTwistFormalMean (w : ℝ × ℝ → ℂ) (Y : ℝ) (d : ℕ) (U : ℝ) : ℂ :=
  ∑' E : ShortModel, scaledModelWeight w Y E *
    (if ¬ (d : ℤ) ∣ E.discriminant then
      formalSmoothedPolynomial E.a E.b (fun n => (jacobiSym (n : ℤ) d : ℂ)) U else 0)

theorem rawTwistFormalMean_eq_lattice (w : ℝ × ℝ → ℂ) (Y : ℝ) (d : ℕ) (U : ℝ) :
    rawTwistFormalMean w Y d U =
      ∑' z : ℤ × ℤ, w ((z.1 : ℝ) / Y ^ (1 / 3 : ℝ), (z.2 : ℝ) / Real.sqrt Y) *
        (if ¬ (d : ℤ) ∣ -16 * (4 * z.1 ^ 3 + 27 * z.2 ^ 2) then
          formalSmoothedPolynomial z.1 z.2 (fun n => (jacobiSym (n : ℤ) d : ℂ)) U else 0) := by
  rw [rawTwistFormalMean, PolynomialNonsingular.model_tsum_eq]
  apply tsum_congr
  intro z
  dsimp only [scaledModelWeight, ShortModel.discriminant]
  rw [Real.sqrt_eq_rpow] <;>
    exact congrArg (fun t : ℂ =>
      w ((z.1 : ℝ) / Y ^ (1 / 3 : ℝ), (z.2 : ℝ) / Y ^ (1 / 2 : ℝ)) * t)
      (ite_congr rfl (fun _ => rfl) (fun _ => rfl))

/-- Exact restriction to the constructed finite raw model set. The two
omitted types of integer models contribute zero for proved reasons. -/
theorem rawTwistFormalMean_eq_finite_models
    (w : ℝ × ℝ → ℂ) (hc : HasCompactSupport w)
    (hwa : ∀ z, w z ≠ 0 → 0 < z.1) {Y : ℝ} (hY : 0 < Y) (d : ℕ) (U : ℝ) :
    rawTwistFormalMean w Y d U =
      ∑ F ∈ rawTwistModels w hc Y hY, scaledModelWeight w Y F.val *
        (if ¬ (d : ℤ) ∣ F.val.discriminant then
          formalSmoothedPolynomial F.val.a F.val.b (fun n => (jacobiSym (n : ℤ) d : ℂ)) U else 0) := by
  let S := scaledModelWeightSupport w hc Y hY
  let f : ShortModel → ℂ := fun E => scaledModelWeight w Y E *
    (if ¬ (d : ℤ) ∣ E.discriminant then
      formalSmoothedPolynomial E.a E.b (fun n => (jacobiSym (n : ℤ) d : ℂ)) U else 0)
  have hfilter : (∑ E ∈ S, f E) = ∑ E ∈ S.filter (fun E => E.PrimitiveAtTwoThree), f E := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro E hE
    by_cases h23 : E.PrimitiveAtTwoThree
    · rw [if_pos h23]
    · rw [if_neg h23]
      dsimp only [f]
      rw [formalSmoothedPolynomial_eq_zero_of_not_primitiveAtTwoThree E h23]
      simp
  have hsub : (∑ E ∈ S.filter (fun E => E.PrimitiveAtTwoThree), f E) =
      ∑ F ∈ rawTwistModels w hc Y hY, f F.val := by
    symm
    apply Finset.sum_subtype_of_mem f
    intro E hE
    exact ne_of_lt (scaledModelWeight_discriminant_neg w hwa hY E
      ((mem_scaledModelWeightSupport hc hY E).mp (Finset.mem_filter.mp hE).1))
  calc
    _ = ∑ E ∈ S, f E := scaledModelWeight_mul_tsum hc hY _
    _ = ∑ E ∈ S.filter (fun E => E.PrimitiveAtTwoThree), f E := hfilter
    _ = _ := hsub

/-- The formal first term over the actual raw prime pairs is the sum
of the full integer means, with no absolute values or family enlargement. -/
theorem raw_twist_formal_sum_eq_full_means
    (w : ℝ × ℝ → ℂ) (hc : HasCompactSupport w)
    (hwa : ∀ z, w z ≠ 0 → 0 < z.1) {Y : ℝ} (hY : 0 < Y)
    (P : Finset ℕ) (U : ℝ) :
    (∑ x ∈ RawTwistedCanonicalSum.inputs (rawTwistModels w hc Y hY) P,
      scaledModelWeight w Y x.1.val * formalSmoothedPolynomial x.1.val.a x.1.val.b
        (fun n => (jacobiSym (n : ℤ) x.2 : ℂ)) U) =
      ∑ d ∈ P, rawTwistFormalMean w Y d U := by
  calc
    _ = ∑ F ∈ rawTwistModels w hc Y hY, ∑ d ∈ P, scaledModelWeight w Y F.val *
        (if ¬ (d : ℤ) ∣ F.val.discriminant then
          formalSmoothedPolynomial F.val.a F.val.b (fun n => (jacobiSym (n : ℤ) d : ℂ)) U else 0) := by
      rw [RawTwistedCanonicalSum.inputs, Finset.sum_filter]
      simpa only [Finset.product_eq_sprod, mul_ite, mul_zero] using
        (Finset.sum_product (rawTwistModels w hc Y hY) P
          (fun x : RawTwistInput => if ¬ (x.2 : ℤ) ∣ x.1.val.discriminant then
            scaledModelWeight w Y x.1.val * formalSmoothedPolynomial x.1.val.a x.1.val.b
              (fun n => (jacobiSym (n : ℤ) x.2 : ℂ)) U else 0))
    _ = ∑ d ∈ P, ∑ F ∈ rawTwistModels w hc Y hY, scaledModelWeight w Y F.val *
        (if ¬ (d : ℤ) ∣ F.val.discriminant then
          formalSmoothedPolynomial F.val.a F.val.b (fun n => (jacobiSym (n : ℤ) d : ℂ)) U else 0) :=
      Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun d hd => (rawTwistFormalMean_eq_finite_models w hc hwa hY d U).symm)

/-- The exact full raw AFE used to combine the unsigned long mean and
the proved signed-dual power saving. No raw lower estimate is a premise. -/
theorem actual_full_raw_twist_AFE
    (hAFE : EllipticAsymmetricAFEInput) (hFE : EllipticFunctionalEquationInput)
    (hH : PrimeCubicHasseInput) (hTw : EllipticPrimeQuadraticTwistInput)
    (w : ℝ × ℝ → ℂ) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hc : HasCompactSupport w) (hwa : ∀ z, w z ≠ 0 → 0 < z.1)
    {Y : ℝ} (hY : 0 < Y) {D U : ℝ} (hD : 0 ≤ D) (hU : 0 < U) :
    rawTwistCentralTotal w Y
        (RawTwistedCanonicalSum.inputs (rawTwistModels w hc Y hY) (primesOneModTwentyFourDyadic D)) =
      (∑ d ∈ primesOneModTwentyFourDyadic D, rawTwistFormalMean w Y d U).re +
        (rawTwistDualTotal w hc Y hY D U).re := by
  let P := primesOneModTwentyFourDyadic D
  let s := RawTwistedCanonicalSum.inputs (rawTwistModels w hc Y hY) P
  have hmem (x : RawTwistInput) (hx : x ∈ s) :=
    (RawTwistedCanonicalSum.mem_inputs (rawTwistModels w hc Y hY) P x).mp hx
  have hprime (x : RawTwistInput) (hx : x ∈ s) :=
    (mem_primesOneModTwentyFourDyadic hD x.2).mp (hmem x hx).2.1
  have h := actual_rawTwistCentralTotal_eq_formal_add_dual hAFE hFE hH hTw w Y s
    (fun x hx => ((mem_rawTwistModels w hc Y hY x.1).mp (hmem x hx).1).2)
    (fun x hx => (hprime x hx).1) (fun x hx => (hprime x hx).2.1)
    (fun x hx => (hmem x hx).2.2) hU
  have hWim (E : ShortModel) : (scaledModelWeight w Y E).im = 0 := by
    unfold scaledModelWeight
    rw [hw _]
    exact Complex.ofReal_im _
  have hre_sum {ι : Type} (T : Finset ι) (f : ι → ℂ) :
      (∑ i ∈ T, f i).re = ∑ i ∈ T, (f i).re :=
    map_sum Complex.reCLM f T
  have hformal : (∑ x ∈ s, (scaledModelWeight w Y x.1.val).re *
      (formalSmoothedPolynomial x.1.val.a x.1.val.b (fun n => (jacobiSym (n : ℤ) x.2 : ℂ)) U).re) =
      (∑ d ∈ P, rawTwistFormalMean w Y d U).re := by
    have he := congrArg Complex.re (raw_twist_formal_sum_eq_full_means w hc hwa hY P U)
    simpa only [hre_sum, Complex.mul_re, hWim, zero_mul, sub_zero] using he
  have hdual : (rawTwistDualTotal w hc Y hY D U).re =
      ∑ x ∈ s, (scaledModelWeight w Y x.1.val).re *
        (actualTwistedDeletedDual x.representation.model x.2 x.representation.v U).re := by
    simp only [rawTwistDualTotal, hre_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, s, P]
  exact h.trans (by rw [hformal, ← hdual])

#print axioms rawTwistFormalMean
#print axioms rawTwistFormalMean_eq_lattice
#print axioms rawTwistFormalMean_eq_finite_models
#print axioms raw_twist_formal_sum_eq_full_means
#print axioms actual_full_raw_twist_AFE

end EllipticFirstMoment
