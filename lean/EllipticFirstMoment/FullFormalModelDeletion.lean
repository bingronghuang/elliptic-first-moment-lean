import EllipticFirstMoment.ActualAFE
import EllipticFirstMoment.DeletionArithmeticCoefficients
import Mathlib.RingTheory.Coprime.Lemmas

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Complete Euler deletion for the actual scaled short model

At two and three a nonzero rational scaling preserves the actual local
polynomial. Coprimality with six also preserves the manuscript's local
primitivity mask, so the extended small-prime factors are unchanged.
At every larger prime the proved cubic scaling identity deletes exactly
the factors dividing v.

Multiplicativity and actual prime-power extraction identify the complete
formal coefficient sequence with the concrete finite Dirichlet convolution
of the original curve's normalized coefficients. The exponential-series
and deleted-AFE statements then use that equality, without a formal-model
identification hypothesis. Source awaiting root-controlled compilation.
-/

namespace EllipticFirstMoment

open WeierstrassCurve ArithmeticFunction
open scoped BigOperators Classical

private theorem fullDeletion_v_ne_zero {v : ℕ} (hv6 : v.Coprime 6) : v ≠ 0 := by
  intro hv
  subst v
  norm_num at hv6

private theorem fullDeletion_small_coprime {p v : ℕ}
    (hp : p = 2 ∨ p = 3) (hv6 : v.Coprime 6) : p.Coprime v := by
  apply Nat.Coprime.symm
  apply hv6.of_dvd_right
  rcases hp with rfl | rfl <;> norm_num

private theorem fullDeletion_primitiveAt_scale {p v : ℕ} (hpv : p.Coprime v)
    {a b : ℤ} (hprim : SmallPrime.PrimitiveAt p a b) :
    SmallPrime.PrimitiveAt p ((v : ℤ) ^ 4 * a) ((v : ℤ) ^ 6 * b) := by
  intro h
  have hcop : IsCoprime (p : ℤ) (v : ℤ) := hpv.isCoprime
  exact hprim ⟨(hcop.pow (m := 4) (n := 4)).dvd_of_dvd_mul_left h.1,
    (hcop.pow (m := 6) (n := 6)).dvd_of_dvd_mul_left h.2⟩

/-- The mask at two and three is one on every allowed scaled primitive
model, although the scaled model need not be globally primitive. -/
theorem scaledPrimitive_smallKappa_one (E : ShortModel) (hE : E.Primitive)
    {v : ℕ} (hv6 : v.Coprime 6) :
    SmallPrime.smallKappa ((v : ℤ) ^ 4 * E.a) ((v : ℤ) ^ 6 * E.b) = 1 := by
  apply if_pos
  exact ⟨fullDeletion_primitiveAt_scale
      (fullDeletion_small_coprime (Or.inl rfl) hv6) (hE 2 (by decide)),
    fullDeletion_primitiveAt_scale
      (fullDeletion_small_coprime (Or.inr rfl) hv6) (hE 3 (by decide))⟩

private theorem fullDeletion_small_localPolynomial_change {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve ℚ_[p]) (C : VariableChange ℚ_[p])
    (hp : p = 2 ∨ p = 3) (hΔ : W.Δ ≠ 0) :
    (C • W).localPolynomial ℤ_[p] = W.localPolynomial ℤ_[p] := by
  let M := (W.exists_isMinimal ℤ_[p]).choose
  letI : WeierstrassCurve.IsMinimal ℤ_[p] (M • W) := by
    change WeierstrassCurve.IsMinimal ℤ_[p] (W.minimal ℤ_[p])
    infer_instance
  have hMC : (M * C⁻¹) • (C • W) = M • W := by
    rw [mul_smul, inv_smul_smul]
  letI : WeierstrassCurve.IsMinimal ℤ_[p] ((M * C⁻¹) • (C • W)) := by
    rw [hMC]
    infer_instance
  have hΔC : (C • W).Δ ≠ 0 :=
    (not_congr (SmallPrime.discriminant_zero_change_iff W C)).mpr hΔ
  rw [SmallPrime.localPolynomial_eq_any_minimal_finite_data
      (C • W) (M * C⁻¹) hp hΔC,
    SmallPrime.localPolynomial_eq_any_minimal_finite_data W M hp hΔ,
    SmallPrime.padic_reduction_congr hMC]

/-- The actual p-adic small-prime inverse factor is unchanged by the
allowed scaling. Both occurrences of the periodic extension are linked
to actual local factors using their own primitivity and nonsingularity. -/
theorem extendedLocalPowerSeries_scale_small {p : ℕ} [Fact p.Prime]
    (hp : p = 2 ∨ p = 3) (E : ShortModel)
    (hE : E.Primitive) (hΔ : E.discriminant ≠ 0)
    {v : ℕ} (hv6 : v.Coprime 6) :
    SmallPrime.extendedLocalPowerSeries p ((v : ℤ) ^ 4 * E.a) ((v : ℤ) ^ 6 * E.b) =
      SmallPrime.extendedLocalPowerSeries p E.a E.b := by
  have hv : v ≠ 0 := fullDeletion_v_ne_zero hv6
  have hvpad : (v : ℚ_[p]) ≠ 0 := by exact_mod_cast hv
  let C : VariableChange ℚ_[p] :=
    { u := (Units.mk0 (v : ℚ_[p]) hvpad)⁻¹, r := 0, s := 0, t := 0 }
  let W : WeierstrassCurve ℚ_[p] := SmallPrime.padicShortCurve E.a E.b
  have hscale :
      C • W = SmallPrime.padicShortCurve ((v : ℤ) ^ 4 * E.a) ((v : ℤ) ^ 6 * E.b) := by
    ext <;> simp [C, W, SmallPrime.padicShortCurve,
      variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, variableChange_a₆]
  have hdisc : 4 * E.a ^ 3 + 27 * E.b ^ 2 ≠ 0 := by
    intro hz
    exact hΔ (by simp [ShortModel.discriminant, hz])
  have hW : W.Δ ≠ 0 := SmallPrime.padicShortCurve_nonsingular E.a E.b hdisc
  have hscaled : (SmallPrime.padicShortCurve (p := p)
      ((v : ℤ) ^ 4 * E.a) ((v : ℤ) ^ 6 * E.b)).Δ ≠ 0 := by
    rw [← hscale]
    exact (not_congr (SmallPrime.discriminant_zero_change_iff W C)).mpr hW
  rw [← SmallPrime.actual_localPowerSeries_eq_extended _ _ hp
      (fullDeletion_primitiveAt_scale (fullDeletion_small_coprime hp hv6)
        (hE p Fact.out)) hscaled,
    ← SmallPrime.actual_localPowerSeries_eq_extended E.a E.b hp (hE p Fact.out) hW,
    ← hscale]
  unfold WeierstrassCurve.localPowerSeries
  rw [fullDeletion_small_localPolynomial_change W C hp hW]

/-- The complete local convention, including the two small primes. -/
theorem formalLocalSeries_scale_primitive (p : Nat.Primes) (E : ShortModel)
    (hE : E.Primitive) (hΔ : E.discriminant ≠ 0)
    {v : ℕ} (hv6 : v.Coprime 6) :
    formalLocalSeries p ((v : ℤ) ^ 4 * E.a) ((v : ℤ) ^ 6 * E.b) =
      if p.val ∣ v then 1 else formalLocalSeries p E.a E.b := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  by_cases hp : p.val = 2 ∨ p.val = 3
  · have hpv : ¬ p.val ∣ v :=
      p.property.coprime_iff_not_dvd.mp (fullDeletion_small_coprime hp hv6)
    rw [if_neg hpv, formalLocalSeries, if_pos hp,
      if_pos (scaledPrimitive_smallKappa_one E hE hv6),
      formalLocalSeries, if_pos hp, if_pos (primitive_smallKappa_one E hE)]
    unfold normalizedExtendedLocalSeries
    rw [extendedLocalPowerSeries_scale_small hp E hE hΔ hv6]
  · have hp2 : p.val ≠ 2 := fun h => hp (Or.inl h)
    simp only [formalLocalSeries, if_neg hp]
    exact primeCubicSeries_scale hp2 E.a E.b v

/-- The complete formal Euler product of the scaled model, with the
finite reciprocal factors indexed by the actual prime divisors of v. -/
theorem formalCoefficientModel_scale_primitive (E : ShortModel)
    (hE : E.Primitive) (hΔ : E.discriminant ≠ 0)
    {v : ℕ} (hv6 : v.Coprime 6) :
    formalCoefficientModel ((v : ℤ) ^ 4 * E.a) ((v : ℤ) ^ 6 * E.b) =
      (∏ i : EulerDeletion.DeletionPrime v,
        localDeletionArithmetic i.val (primeCubicCoeff i.val E.a E.b 1)
          (if primeCubicGood i.val E.a E.b then 1 else 0)) *
        formalCoefficientModel E.a E.b := by
  let f : EulerDeletion.DeletionPrime v → PowerSeries ℝ := fun i =>
    reciprocalEulerSeries (primeCubicCoeff i.val E.a E.b 1)
      (if primeCubicGood i.val E.a E.b then 1 else 0)
  let D : ArithmeticFunction ℝ :=
    ∏ i : EulerDeletion.DeletionPrime v,
      ArithmeticFunction.ofPowerSeries (EulerDeletion.primeLabel v i) (f i)
  have hf : ∀ i, (f i).constantCoeff = 1 := fun i =>
    reciprocalEulerSeries_constantCoeff _ _
  have hqi : Function.Injective (EulerDeletion.primeLabel v) := by
    intro i j hij
    exact Subtype.ext hij
  have hD : D.IsMultiplicative := by
    apply ArithmeticFunction.isMultiplicative_finsetProd
    intro i _
    exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow
      i.val (EulerDeletion.primeLabel_prime v i).isPrimePow (f i) (hf i)
  change formalCoefficientModel ((v : ℤ) ^ 4 * E.a) ((v : ℤ) ^ 6 * E.b) =
    D * formalCoefficientModel E.a E.b
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    (formalCoefficientModel_isMultiplicative _ _) _
    (hD.mul (formalCoefficientModel_isMultiplicative E.a E.b))).mpr
  intro p n hp
  letI : Fact p.Prime := ⟨hp⟩
  rw [formalCoefficientModel_apply_prime_pow ⟨p, hp⟩,
    formalLocalSeries_scale_primitive ⟨p, hp⟩ E hE hΔ hv6]
  by_cases hpv : p ∣ v
  · rw [if_pos hpv]
    let i : EulerDeletion.DeletionPrime v :=
      ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpv, fullDeletion_v_ne_zero hv6⟩⟩
    have hsmall : ¬ (p = 2 ∨ p = 3) := by
      intro hs
      exact (hp.coprime_iff_not_dvd.mp (fullDeletion_small_coprime hs hv6)) hpv
    have hlocal (j : ℕ) :
        formalCoefficientModel E.a E.b (p ^ j) =
          localEulerArithmetic p (primeCubicCoeff p E.a E.b 1)
            (if primeCubicGood p E.a E.b then 1 else 0) (p ^ j) := by
      rw [formalCoefficientModel_apply_prime_pow ⟨p, hp⟩]
      erw [formalLocalSeries_coeff (⟨p, hp⟩ : Nat.Primes) E.a E.b j,
        if_neg hsmall, localEulerArithmetic_prime_power hp.one_lt]
      exact primeCubicCoeff_eq_localCoeff E.a E.b j
    have hcancel :
        (localDeletionArithmetic p (primeCubicCoeff p E.a E.b 1)
          (if primeCubicGood p E.a E.b then 1 else 0) *
            formalCoefficientModel E.a E.b) (p ^ n) =
          (1 : ArithmeticFunction ℝ) (p ^ n) := by
      calc
        _ = (localDeletionArithmetic p (primeCubicCoeff p E.a E.b 1)
            (if primeCubicGood p E.a E.b then 1 else 0) *
            localEulerArithmetic p (primeCubicCoeff p E.a E.b 1)
              (if primeCubicGood p E.a E.b then 1 else 0)) (p ^ n) := by
          rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
          apply Finset.sum_congr rfl
          intro ab hab
          have hb : ab.2 ∣ p ^ n :=
            (Nat.mem_divisors.mp (Nat.snd_mem_divisors_of_mem_antidiagonal hab)).1
          obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hb
          rw [hj, hlocal]
        _ = _ := by rw [localDeletionArithmetic_mul]
    have hseparate :
        D * formalCoefficientModel E.a E.b =
          (∏ j ∈ (Finset.univ : Finset (EulerDeletion.DeletionPrime v)).erase i,
            ArithmeticFunction.ofPowerSeries (EulerDeletion.primeLabel v j) (f j)) *
          (ArithmeticFunction.ofPowerSeries (EulerDeletion.primeLabel v i) (f i) *
            formalCoefficientModel E.a E.b) := by
      have hDsplit : D =
          ArithmeticFunction.ofPowerSeries (EulerDeletion.primeLabel v i) (f i) *
            ∏ j ∈ (Finset.univ : Finset (EulerDeletion.DeletionPrime v)).erase i,
              ArithmeticFunction.ofPowerSeries (EulerDeletion.primeLabel v j) (f j) :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
      rw [hDsplit]
      ring
    have haway := EulerProduct.finite_product_away_mul_prime_pow
      (EulerDeletion.primeLabel v) (EulerDeletion.primeLabel_prime v) hqi f hf i
      (Finset.univ.erase i) (Finset.notMem_erase i _)
      (ArithmeticFunction.ofPowerSeries (EulerDeletion.primeLabel v i) (f i) *
        formalCoefficientModel E.a E.b) n
    have hright : (D * formalCoefficientModel E.a E.b) (p ^ n) =
        (1 : ArithmeticFunction ℝ) (p ^ n) := by
      rw [hseparate]
      exact haway.trans hcancel
    rw [hright, PowerSeries.coeff_one, ArithmeticFunction.one_apply]
    have heq : p ^ n = 1 ↔ n = 0 := by
      simpa only [pow_zero] using
        (Nat.pow_right_inj hp.one_lt : p ^ n = p ^ 0 ↔ n = 0)
    simp only [heq]
  · rw [if_neg hpv]
    have haway (T : Finset (EulerDeletion.DeletionPrime v)) :
        ((∏ i ∈ T, ArithmeticFunction.ofPowerSeries (EulerDeletion.primeLabel v i) (f i)) *
          formalCoefficientModel E.a E.b) (p ^ n) =
            formalCoefficientModel E.a E.b (p ^ n) := by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert i T hi ih =>
        have hip : EulerDeletion.primeLabel v i ≠ p := by
          intro h
          exact hpv (h ▸ EulerDeletion.primeLabel_dvd v i)
        rw [Finset.prod_insert hi, mul_assoc,
          EulerProduct.mul_ofPowerSeries_apply_prime_pow hp
            (EulerDeletion.primeLabel_prime v i) hip (f i) (hf i), ih]
    rw [show (D * formalCoefficientModel E.a E.b) (p ^ n) =
      formalCoefficientModel E.a E.b (p ^ n) from haway Finset.univ,
      formalCoefficientModel_apply_prime_pow ⟨p, hp⟩]

/-- The requested all-index scaled-model coefficient bridge. The
right-hand side is the concrete finite deleted Dirichlet coefficient
already used by ActualAFE, including the coefficient at zero. -/
theorem formalCoefficient0_scale_eq_deleted_actual (E : ShortModel)
    (hE : E.Primitive) (hΔ : E.discriminant ≠ 0)
    {v : ℕ} (hv6 : v.Coprime 6) (n : ℕ) :
    formalCoefficient0 ((v : ℤ) ^ 4 * E.a) ((v : ℤ) ^ 6 * E.b) n =
      EulerDeletion.deletedDirichletCoeff (EulerDeletion.primeLabel v)
        (fun p => primeCubicCoeff p.val E.a E.b 1)
        (fun p => primeCubicGood p.val E.a E.b)
        (normalizedActualCoefficient E.curve) n := by
  rw [formalCoefficient0, scaledPrimitive_smallKappa_one E hE hv6,
    Int.cast_one, one_mul, formalCoefficientModel_scale_primitive E hE hΔ hv6,
    formalCoefficientModel_eq_actual E hE hΔ]
  exact EulerDeletion.finiteDeletionArithmetic_mul_coeff (EulerDeletion.primeLabel v)
    (fun p => (EulerDeletion.primeLabel_prime v p).one_lt)
    (fun p => primeCubicCoeff p.val E.a E.b 1)
    (fun p => primeCubicGood p.val E.a E.b) (normalizedActualCoefficient E.curve) n

/-- The formal scaled smoothing series is the finite sum of actual
original-curve smoothing series at U/d. Its convergence bound is proved
from Hasse and the original primitive coefficient identification. -/
theorem formalCoefficient0_scale_series (hH : PrimeCubicHasseInput)
    (E : ShortModel) (hE : E.Primitive) (hΔ : E.discriminant ≠ 0)
    {v : ℕ} (hv6 : v.Coprime 6) {U : ℝ} (hU : 0 < U) :
    EulerDeletion.curveExponentialSeries
      (formalCoefficient0 ((v : ℤ) ^ 4 * E.a) ((v : ℤ) ^ 6 * E.b)) U =
      ∑ d ∈ (EulerDeletion.radical v ^ 2).divisors,
        (EulerDeletion.deletionCoeff (EulerDeletion.primeLabel v)
          (fun p => primeCubicCoeff p.val E.a E.b 1)
          (fun p => primeCubicGood p.val E.a E.b) d / Real.sqrt d) *
          EulerDeletion.curveExponentialSeries (normalizedActualCoefficient E.curve) (U / d) := by
  have hfun :
      formalCoefficient0 ((v : ℤ) ^ 4 * E.a) ((v : ℤ) ^ 6 * E.b) =
        EulerDeletion.deletedDirichletCoeff (EulerDeletion.primeLabel v)
          (fun p => primeCubicCoeff p.val E.a E.b 1)
          (fun p => primeCubicGood p.val E.a E.b)
          (normalizedActualCoefficient E.curve) :=
    funext (formalCoefficient0_scale_eq_deleted_actual E hE hΔ hv6)
  rw [hfun]
  simpa only [EulerDeletion.primeLabels_squareProduct] using
    EulerDeletion.deletedDirichletCoeff_series_eq_scaled (EulerDeletion.primeLabel v)
      (fun p => primeCubicCoeff p.val E.a E.b 1)
      (fun p => primeCubicGood p.val E.a E.b)
      (normalizedActualCoefficient E.curve) hU 1 1
      (normalizedActualCoefficient_central_growth hH E hE hΔ)

/-- The deleted AFE now contains the complete formal smoothing series of
the scaled nonprimitive model itself. Only the named classical AFE,
functional-equation and Hasse inputs remain. -/
theorem formalCoefficient0_scaled_deleted_AFE
    (hAFE : EllipticAsymmetricAFEInput) (hFE : EllipticFunctionalEquationInput)
    (hH : PrimeCubicHasseInput) (E : ShortModel)
    (hE : E.Primitive) (hΔ : E.discriminant ≠ 0)
    {v : ℕ} (hv6 : v.Coprime 6) {U : ℝ} (hU : 0 < U) :
    EulerDeletion.deletionCenter (EulerDeletion.primeLabel v)
        (fun p => primeCubicCoeff p.val E.a E.b 1)
        (fun p => primeCubicGood p.val E.a E.b) * ellipticCentralValue E.curve =
      EulerDeletion.curveExponentialSeries
        (formalCoefficient0 ((v : ℤ) ^ 4 * E.a) ((v : ℤ) ^ 6 * E.b)) U +
      (ellipticFERootNumber E.curve).re *
        (∑ d ∈ (EulerDeletion.radical v ^ 2).divisors,
          (EulerDeletion.deletionCoeff (EulerDeletion.primeLabel v)
            (fun p => primeCubicCoeff p.val E.a E.b 1)
            (fun p => primeCubicGood p.val E.a E.b) d / Real.sqrt d) *
          EulerDeletion.curveExponentialSeries (normalizedActualCoefficient E.curve)
            ((ellipticFEConductor E.curve : ℝ) * d / U)) := by
  have hfun :
      formalCoefficient0 ((v : ℤ) ^ 4 * E.a) ((v : ℤ) ^ 6 * E.b) =
        EulerDeletion.deletedDirichletCoeff (EulerDeletion.primeLabel v)
          (fun p => primeCubicCoeff p.val E.a E.b 1)
          (fun p => primeCubicGood p.val E.a E.b)
          (normalizedActualCoefficient E.curve) :=
    funext (formalCoefficient0_scale_eq_deleted_actual E hE hΔ hv6)
  rw [hfun]
  exact actual_deleted_convolution_AFE hAFE hFE hH E hE hΔ v hv6 hU

#print axioms scaledPrimitive_smallKappa_one
#print axioms extendedLocalPowerSeries_scale_small
#print axioms formalLocalSeries_scale_primitive
#print axioms formalCoefficientModel_scale_primitive
#print axioms formalCoefficient0_scale_eq_deleted_actual
#print axioms formalCoefficient0_scale_series
#print axioms formalCoefficient0_scaled_deleted_AFE

end EllipticFirstMoment

