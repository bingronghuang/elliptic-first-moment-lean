import EllipticFirstMoment.ActualFormalCoefficients
import EllipticFirstMoment.LogDeletionAverage
import EllipticFirstMoment.FunctionalEquationConductor

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-! # Actual Euler deletion at every prime

The local factors are mathlib's actual finite-place factors, including the
minimal local equations at 2 and 3. The integer v is unrestricted: in
particular, no coprimality with 6 occurs in the coefficient bounds.

Identifying good reduction with p not dividing the arithmetic conductor is
kept as a separately named classical input. It is not needed for any bound
and is not added to the previously certified first-moment theorem.
-/

namespace EllipticFirstMoment.RevisionGeneralDeletion

open scoped BigOperators
open WeierstrassCurve Polynomial NumberField IsDedekindDomain
open Rat.HeightOneSpectrum

noncomputable abbrev rationalPrimePlace (p : Nat.Primes) : HeightOneSpectrum (𝓞 ℚ) :=
  primesEquiv.symm p

noncomputable def actualLocalGood (W : WeierstrassCurve ℚ) (p : Nat.Primes) : Bool := by
  classical
  let v := rationalPrimePlace p
  exact decide (((W.baseChange (v.adicCompletion ℚ)).minimal
    (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ))

noncomputable def actualLocalPolynomial (W : WeierstrassCurve ℚ) (p : Nat.Primes) : ℤ[X] :=
  let v := rationalPrimePlace p
  (W.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ)

open Classical in
private theorem localPolynomial_shape
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    W.localPolynomial R =
      1 - C (-(W.localPolynomial R).coeff 1) * X +
        C (if (W.minimal R).HasGoodReduction R then
          (Nat.card (IsLocalRing.ResidueField R) : ℤ) else 0) * X ^ 2 := by
  classical
  unfold WeierstrassCurve.localPolynomial
  split_ifs <;> simp [Polynomial.coeff_one]

theorem actualLocalPolynomial_shape (W : WeierstrassCurve ℚ) (p : Nat.Primes) :
    actualLocalPolynomial W p =
      1 - C (-(actualLocalPolynomial W p).coeff 1) * X +
        C (if actualLocalGood W p then (p : ℤ) else 0) * X ^ 2 := by
  classical
  have h := localPolynomial_shape ((rationalPrimePlace p).adicCompletionIntegers ℚ)
    (W.baseChange ((rationalPrimePlace p).adicCompletion ℚ))
  simpa [actualLocalPolynomial, actualLocalGood,
    RationalLocal.completion_residue_card, rationalPrimePlace] using h

theorem actual_prime_coefficient (W : WeierstrassCurve ℚ) (p : Nat.Primes) :
    W.LFunction p = -(actualLocalPolynomial W p).coeff 1 := by
  have h := RationalLocal.LFunction_apply_prime_pow W (rationalPrimePlace p) 1
  simp only [rationalPrimePlace, Equiv.apply_symm_apply, pow_one] at h
  rw [h]
  change (PowerSeries.invOfUnit (actualLocalPolynomial W p : PowerSeries ℤ) 1).coeff 1 = _
  rw [actualLocalPolynomial_shape]
  simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow]
  rw [coeff_invOfUnit_quadratic]
  cases hg : actualLocalGood W p <;> simp [localCoeff, Polynomial.coeff_one]

noncomputable def actualNormalizedLocalFactor
    (W : WeierstrassCurve ℚ) (p : Nat.Primes) (z : ℂ) : ℂ :=
  (actualLocalPolynomial W p).eval₂ (Int.castRingHom ℂ) (z / (Real.sqrt p : ℂ))

theorem actualNormalizedLocalFactor_eq
    (W : WeierstrassCurve ℚ) (p : Nat.Primes) (z : ℂ) :
    actualNormalizedLocalFactor W p z =
      1 - (normalizedActualCoefficient W p : ℂ) * z +
        (if actualLocalGood W p then 1 else 0) * z ^ 2 := by
  have hp : (0 : ℝ) < (p : ℕ) := by exact_mod_cast p.property.pos
  have hs : (Real.sqrt (p : ℕ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  have hsq : (Real.sqrt (p : ℕ) : ℂ) ^ 2 = (p : ℕ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hp.le]
    rfl
  unfold actualNormalizedLocalFactor
  rw [actualLocalPolynomial_shape, ← actual_prime_coefficient]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_one,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_pow,
    normalizedActualCoefficient_apply, Complex.ofReal_div,
    Complex.ofReal_intCast]
  change 1 - (W.LFunction p : ℂ) * (z / (Real.sqrt p : ℂ)) +
      ((if actualLocalGood W p then (p : ℤ) else 0 : ℤ) : ℂ) *
        (z / (Real.sqrt p : ℂ)) ^ 2 =
    1 - ((W.LFunction p : ℂ) / (Real.sqrt p : ℂ)) * z +
      (if actualLocalGood W p then 1 else 0) * z ^ 2
  cases hg : actualLocalGood W p <;> simp only [Bool.false_eq_true, ite_false, ite_true,
    Int.cast_zero, Int.cast_natCast, zero_mul, add_zero, one_mul]
  · ring
  · rw [← hsq]
    field_simp

def deletionNatPrime (v : ℕ) (p : EulerDeletion.DeletionPrime v) : Nat.Primes :=
  ⟨EulerDeletion.primeLabel v p, EulerDeletion.primeLabel_prime v p⟩

noncomputable def actualDeletionCoeff (W : WeierstrassCurve ℚ) (v d : ℕ) : ℝ :=
  EulerDeletion.deletionCoeff (EulerDeletion.primeLabel v)
    (fun p => normalizedActualCoefficient W p.val)
    (fun p => actualLocalGood W (deletionNatPrime v p)) d

/-- The actual finite Euler deletion product, with no restriction on the
prime divisors of `v`. -/
noncomputable def actualDeletionProduct
    (W : WeierstrassCurve ℚ) (v : ℕ) (s : ℂ) : ℂ :=
  ∏ p : EulerDeletion.DeletionPrime v,
    actualNormalizedLocalFactor W (deletionNatPrime v p)
      ((EulerDeletion.primeLabel v p : ℂ) ^ (-s))

private theorem deletionCoeff_eval_complex
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℕ) (hp : ∀ i, 0 < p i) (a : ι → ℝ) (g : ι → Bool)
    (ω : ℕ →* ℂ) :
    (∑ d ∈ (∏ i, (p i) ^ 2).divisors,
      (EulerDeletion.deletionCoeff p a g d : ℂ) * ω d) =
      ∏ i, (1 - (a i : ℂ) * ω (p i) +
        (if g i then 1 else 0) * ω (p i) ^ 2) := by
  classical
  calc
    _ = ∑ ν, (EulerDeletion.choiceCoeff a g ν : ℂ) *
        ω (EulerDeletion.choiceIndex p ν) := by
      unfold EulerDeletion.deletionCoeff EulerDeletion.aggregate
      push_cast
      simp only [Finset.sum_mul]
      calc
        _ = ∑ d ∈ (∏ i, (p i) ^ 2).divisors,
            ∑ ν ∈ Finset.univ.filter (fun ν => EulerDeletion.choiceIndex p ν = d),
              (EulerDeletion.choiceCoeff a g ν : ℂ) *
                ω (EulerDeletion.choiceIndex p ν) := by
          apply Finset.sum_congr rfl
          intro d hd
          apply Finset.sum_congr rfl
          intro ν hν
          rw [(Finset.mem_filter.mp hν).2]
        _ = _ := Finset.sum_fiberwise_of_maps_to
          (fun ν _ => Nat.mem_divisors.mpr
            ⟨EulerDeletion.choiceIndex_dvd_square_product p ν,
              (Finset.prod_pos (fun i _ => pow_pos (hp i) 2)).ne'⟩) _
    _ = ∑ ν : ι → Fin 3, ∏ i,
        (EulerDeletion.localCoeff (a i) (g i) (ν i) : ℂ) *
          ω (p i) ^ (ν i).val := by
      apply Finset.sum_congr rfl
      intro ν hν
      simp [EulerDeletion.choiceCoeff, EulerDeletion.choiceIndex,
        map_prod, map_pow, Finset.prod_mul_distrib]
    _ = ∏ i, ∑ j : Fin 3, (EulerDeletion.localCoeff (a i) (g i) j : ℂ) *
        ω (p i) ^ j.val :=
      (Fintype.prod_sum (fun (i : ι) (j : Fin 3) =>
        (EulerDeletion.localCoeff (a i) (g i) j : ℂ) * ω (p i) ^ j.val)).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i hi
      cases hg : g i <;> simp [Fin.sum_univ_three, EulerDeletion.localCoeff] <;> ring

private noncomputable def complexDirichletWeight (s : ℂ) : ℕ →* ℂ where
  toFun n := (n : ℂ) ^ (-s)
  map_one' := by simp
  map_mul' m n := by
    simpa only [Nat.cast_mul, Complex.ofReal_natCast] using
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n) (-s)

/-- Exact complex Dirichlet polynomial expansion of the actual local factors. -/
theorem actualDeletionProduct_eq_coeff_sum
    (W : WeierstrassCurve ℚ) (v : ℕ) (s : ℂ) :
    actualDeletionProduct W v s =
      ∑ d ∈ (EulerDeletion.radical v ^ 2).divisors,
        (actualDeletionCoeff W v d : ℂ) * (d : ℂ) ^ (-s) := by
  unfold actualDeletionProduct
  simp_rw [actualNormalizedLocalFactor_eq]
  symm
  have h :=
    deletionCoeff_eval_complex (EulerDeletion.primeLabel v)
      (EulerDeletion.primeLabel_pos v)
      (fun p => normalizedActualCoefficient W p.val)
      (fun p => actualLocalGood W (deletionNatPrime v p))
      (complexDirichletWeight s)
  rw [EulerDeletion.primeLabels_squareProduct] at h
  simpa only [actualDeletionCoeff, complexDirichletWeight,
    MonoidHom.coe_mk, OneHom.coe_mk, deletionNatPrime, EulerDeletion.primeLabel] using h

theorem actualDeletionCoeff_zero_unless_dvd
    (W : WeierstrassCurve ℚ) (v : ℕ) {d : ℕ}
    (hd : ¬ d ∣ EulerDeletion.radical v ^ 2) : actualDeletionCoeff W v d = 0 :=
  EulerDeletion.primeDeletionCoeff_zero_unless_dvd v _ _ hd

/-- Classical conductor support: good reduction is equivalent to conductor
exponent zero. Silverman, *The Arithmetic of Elliptic Curves*, second edition,
Appendix C, Section 16 (conductor and reduction types), together with the
arithmetic conductor in the modular functional equation, Theorem C.16.3.
This input identifies notation only; it contains no deletion coefficient
estimate and is not used in the bounds below. -/
def EllipticGoodReductionConductorInput : Prop :=
  ∀ (W : WeierstrassCurve ℚ), W.IsElliptic → ∀ p : Nat.Primes,
    (actualLocalGood W p = true ↔ ¬ (p : ℕ) ∣ ellipticFEConductor W)

theorem actualNormalizedLocalFactor_eq_conductor
    (input : EllipticGoodReductionConductorInput)
    (W : WeierstrassCurve ℚ) (hW : W.IsElliptic) (p : Nat.Primes) (z : ℂ) :
    actualNormalizedLocalFactor W p z =
      1 - (normalizedActualCoefficient W p : ℂ) * z +
        (if ¬ (p : ℕ) ∣ ellipticFEConductor W then 1 else 0) * z ^ 2 := by
  classical
  simp only [actualNormalizedLocalFactor_eq, input W hW p]

theorem actualDeletionProduct_eq_conductor_product
    (input : EllipticGoodReductionConductorInput)
    (W : WeierstrassCurve ℚ) (hW : W.IsElliptic) (v : ℕ) (s : ℂ) :
    actualDeletionProduct W v s =
      ∏ p : EulerDeletion.DeletionPrime v,
        (1 - (normalizedActualCoefficient W p.val : ℂ) * (p.val : ℂ) ^ (-s) +
          (if ¬ p.val ∣ ellipticFEConductor W then 1 else 0) *
            ((p.val : ℂ) ^ (-s)) ^ 2) := by
  classical
  unfold actualDeletionProduct
  apply Finset.prod_congr rfl
  intro p hp
  exact actualNormalizedLocalFactor_eq_conductor input W hW _ _

/-- The manuscript's reciprocal local factors, including `p^(-2s)`, use the
actual conductor only through the separately named classical identification. -/
theorem actualDeletionProduct_eq_manuscript_product
    (input : EllipticGoodReductionConductorInput)
    (W : WeierstrassCurve ℚ) (hW : W.IsElliptic) (v : ℕ) (s : ℂ) :
    actualDeletionProduct W v s =
      ∏ p : EulerDeletion.DeletionPrime v,
        (1 - (normalizedActualCoefficient W p.val : ℂ) * (p.val : ℂ) ^ (-s) +
          (if ¬ p.val ∣ ellipticFEConductor W then 1 else 0) *
            (p.val : ℂ) ^ (-(2 * s))) := by
  classical
  rw [actualDeletionProduct_eq_conductor_product input W hW]
  apply Finset.prod_congr rfl
  intro p hp
  have hpow : ((p.val : ℂ) ^ (-s)) ^ 2 = (p.val : ℂ) ^ (-(2 * s)) := by
    rw [← Complex.cpow_nat_mul]
    congr 1
    push_cast
    ring
  rw [hpow]

theorem actual_prime_abs_le_two (hH : PrimeCubicHasseInput)
    (E : ShortModel) (hE : E.Primitive) (hΔ : E.discriminant ≠ 0)
    (p : Nat.Primes) : |normalizedActualCoefficient E.curve p| ≤ 2 := by
  have h := normalizedActualCoefficient_abs_le_divisors hH E hE hΔ p
  simpa [p.property.divisors, p.property.ne_one, Ne.symm p.property.ne_one] using h

theorem actualDeletionCoeff_abs_le (hH : PrimeCubicHasseInput)
    (E : ShortModel) (hE : E.Primitive) (hΔ : E.discriminant ≠ 0)
    (v d : ℕ) :
    |actualDeletionCoeff E.curve v d| ≤
      EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) d := by
  apply EulerDeletion.deletionCoeff_abs_le
  intro p
  exact actual_prime_abs_le_two hH E hE hΔ ⟨p.val, EulerDeletion.primeLabel_prime v p⟩

theorem actualDeletionCoeff_weighted_abs_sum_le (hH : PrimeCubicHasseInput)
    (E : ShortModel) (hE : E.Primitive) (hΔ : E.discriminant ≠ 0)
    (v : ℕ) :
    (∑ d ∈ (EulerDeletion.radical v ^ 2).divisors,
      |actualDeletionCoeff E.curve v d| / Real.sqrt d) ≤ deletionWeightProduct v := by
  rw [deletionWeightProduct_eq]
  apply EulerDeletion.primeDeletionCoeff_weighted_abs_sum_le
  intro p
  exact actual_prime_abs_le_two hH E hE hΔ ⟨p.val, EulerDeletion.primeLabel_prime v p⟩

#print axioms actualLocalPolynomial_shape
#print axioms actual_prime_coefficient
#print axioms actualNormalizedLocalFactor_eq
#print axioms actualDeletionProduct_eq_coeff_sum
#print axioms actualDeletionCoeff_zero_unless_dvd
#print axioms actualNormalizedLocalFactor_eq_conductor
#print axioms actualDeletionProduct_eq_conductor_product
#print axioms actualDeletionProduct_eq_manuscript_product
#print axioms actual_prime_abs_le_two
#print axioms actualDeletionCoeff_abs_le
#print axioms actualDeletionCoeff_weighted_abs_sum_le

end EllipticFirstMoment.RevisionGeneralDeletion
