import EllipticFirstMoment.DeletionLocal
import EllipticFirstMoment.DeletionArithmeticCoefficients
import EllipticFirstMoment.DeletionPrimes

/-!
# Euler deletion for the concrete formal model at primes greater than three

The arithmetic function in this file is the infinite formal Euler product
of the actual finite-field cubic coefficients at p > 3. Both small Euler
factors are omitted by definition; their separate manuscript convention is
not assumed or replaced here. Scaling and deletion are proved coefficientwise.
-/

namespace EllipticFirstMoment

noncomputable def primeCubicSeries (p : ℕ) [Fact p.Prime] (a b : ℤ) : PowerSeries ℝ :=
  eulerRecurrenceSeries (primeCubicCoeff p a b 1) (if primeCubicGood p a b then 1 else 0)

theorem primeCubicSeries_coeff {p : ℕ} [Fact p.Prime] (a b : ℤ) (n : ℕ) :
    (primeCubicSeries p a b).coeff n = primeCubicCoeff p a b n := by
  rw [primeCubicSeries, eulerRecurrenceSeries_coeff, ← primeCubicCoeff_eq_localCoeff]

theorem primeCubicSeries_scale {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (a b : ℤ) (v : ℕ) :
    primeCubicSeries p ((v : ℤ) ^ 4 * a) ((v : ℤ) ^ 6 * b) =
      if p ∣ v then 1 else primeCubicSeries p a b := by
  ext n
  rw [primeCubicSeries_coeff]
  by_cases hv : p ∣ v
  · rw [ite_eq_left hv, PowerSeries.coeff_one]
    cases n with
    | zero => simp [primeCubicCoeff_zero]
    | succ n => simp [primeCubicCoeff_scale_of_dvd hp a b hv n]
  · rw [ite_eq_right hv, primeCubicSeries_coeff]
    exact primeCubicCoeff_scale_of_not_dvd a b hv n

abbrev HighPrime := {p : ℕ // p.Prime ∧ 3 < p}

instance highPrimeFact (p : HighPrime) : Fact p.val.Prime := ⟨p.property.1⟩

instance highPrimeNorthcott : Northcott (fun p : HighPrime => p.val) where
  finite_le n := (Set.finite_Iic n).preimage Subtype.val_injective.injOn

def highDeletionSet (v : ℕ) : Finset HighPrime :=
  v.primeFactors.subtype (fun p => p.Prime ∧ 3 < p)

theorem mem_highDeletionSet {v : ℕ} (hv : v ≠ 0) (p : HighPrime) :
    p ∈ highDeletionSet v ↔ p.val ∣ v := by
  simp [highDeletionSet, Nat.mem_primeFactors, p.property.1, hv]

/-- The all-integer short-model formal coefficients with the factors at
2 and 3 omitted. This is a constructed arithmetic function. -/
noncomputable def highPrimeModel (a b : ℤ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.eulerProduct (fun p : HighPrime =>
    ArithmeticFunction.ofPowerSeries p.val (primeCubicSeries p.val a b))

theorem highPrimeModel_isMultiplicative (a b : ℤ) :
    (highPrimeModel a b).IsMultiplicative := by
  apply ArithmeticFunction.isMultiplicative_eulerProduct
  intro p
  exact localEulerArithmetic_isMultiplicative p.property.1
    (primeCubicCoeff p.val a b 1) (if primeCubicGood p.val a b then 1 else 0)

/-- Scaling the concrete model deletes exactly the Euler factors at the
prime divisors of v, among primes greater than three. -/
theorem highPrimeModel_scale (a b : ℤ) {v : ℕ} (hv : v ≠ 0) :
    highPrimeModel ((v : ℤ) ^ 4 * a) ((v : ℤ) ^ 6 * b) =
      (∏ p ∈ highDeletionSet v,
        localDeletionArithmetic p.val (primeCubicCoeff p.val a b 1)
          (if primeCubicGood p.val a b then 1 else 0)) * highPrimeModel a b := by
  have h := eulerArithmetic_delete_finite (fun p : HighPrime => p.val)
    (fun p => primeCubicCoeff p.val a b 1)
    (fun p => if primeCubicGood p.val a b then 1 else 0) (highDeletionSet v)
  change (∏ p ∈ highDeletionSet v,
      localDeletionArithmetic p.val (primeCubicCoeff p.val a b 1)
        (if primeCubicGood p.val a b then 1 else 0)) * highPrimeModel a b =
    ArithmeticFunction.eulerProduct (fun p : HighPrime =>
      ArithmeticFunction.ofPowerSeries p.val
        (if p ∈ highDeletionSet v then 1 else primeCubicSeries p.val a b)) at h
  rw [h]
  unfold highPrimeModel
  congr 1
  funext p
  have hp : p.val ≠ 2 := by have := p.property.2; omega
  simp only [primeCubicSeries_scale hp, mem_highDeletionSet hv p]

/-- The prime labels indexing the finite deletion polynomial. -/
def highDeletionLabel (v : ℕ) (p : ↥(highDeletionSet v)) : ℕ := p.val.val

theorem highDeletionLabel_one_lt (v : ℕ) (p : ↥(highDeletionSet v)) :
    1 < highDeletionLabel v p := p.val.property.1.one_lt

theorem highDeletionLabel_squareProduct {v : ℕ} (hv6 : v.Coprime 6) :
    (∏ p : ↥(highDeletionSet v), (highDeletionLabel v p) ^ 2) =
      EulerDeletion.radical v ^ 2 := by
  change (∏ p : ↥(highDeletionSet v), p.val.val ^ 2) = _
  rw [Finset.prod_coe_sort (highDeletionSet v) (fun p : HighPrime => p.val ^ 2)]
  have hmem : ∀ p ∈ v.primeFactors, p.Prime ∧ 3 < p := by
    intro p hp
    refine ⟨Nat.prime_of_mem_primeFactors hp, ?_⟩
    have h := EulerDeletion.primeLabel_four_lt hv6 ⟨p, hp⟩
    change 4 < p at h
    omega
  change (∏ p ∈ v.primeFactors.subtype (fun p => p.Prime ∧ 3 < p), p.val ^ 2) = _
  rw [Finset.prod_subtype_of_mem (fun p : ℕ => p ^ 2) hmem, Finset.prod_pow]
  rfl

/-- The scaled model's global coefficient equals the previously constructed
finite Dirichlet convolution, for every natural-number output index. -/
theorem highPrimeModel_scale_coeff (a b : ℤ) {v : ℕ} (hv : v ≠ 0) (n : ℕ) :
    highPrimeModel ((v : ℤ) ^ 4 * a) ((v : ℤ) ^ 6 * b) n =
      EulerDeletion.deletedDirichletCoeff (highDeletionLabel v)
        (fun p => primeCubicCoeff p.val.val a b 1)
        (fun p => primeCubicGood p.val.val a b) (highPrimeModel a b) n := by
  rw [highPrimeModel_scale a b hv]
  have h := EulerDeletion.finiteDeletionArithmetic_mul_coeff (highDeletionLabel v)
    (highDeletionLabel_one_lt v) (fun p => primeCubicCoeff p.val.val a b 1)
    (fun p => primeCubicGood p.val.val a b) (highPrimeModel a b) n
  have hprod :
      (∏ p : ↥(highDeletionSet v),
        localDeletionArithmetic (highDeletionLabel v p) (primeCubicCoeff p.val.val a b 1)
          (if primeCubicGood p.val.val a b then 1 else 0)) =
      ∏ p ∈ highDeletionSet v,
        localDeletionArithmetic p.val (primeCubicCoeff p.val a b 1)
          (if primeCubicGood p.val a b then 1 else 0) := by
    simpa only [highDeletionLabel] using
      (Finset.prod_coe_sort (highDeletionSet v) (fun p : HighPrime =>
        localDeletionArithmetic p.val (primeCubicCoeff p.val a b 1)
          (if primeCubicGood p.val a b then 1 else 0)))
  rw [hprod] at h
  exact h

/-- The coefficient identity connects directly to the absolutely convergent
exponential series. Its sole additional hypothesis is explicit polynomial
growth of the normalized original-model coefficients. -/
theorem highPrimeModel_scale_series (a b : ℤ) {v : ℕ} (hv : v ≠ 0)
    (hv6 : v.Coprime 6) {U : ℝ} (hU : 0 < U) (C : ℝ) (k : ℕ)
    (hcoeff : ∀ n,
      |highPrimeModel a b (n + 1) / Real.sqrt ((n : ℝ) + 1)| ≤ C * ((n : ℝ) + 1) ^ k) :
    EulerDeletion.curveExponentialSeries
      (highPrimeModel ((v : ℤ) ^ 4 * a) ((v : ℤ) ^ 6 * b)) U =
      ∑ d ∈ (EulerDeletion.radical v ^ 2).divisors,
        (EulerDeletion.deletionCoeff (highDeletionLabel v)
          (fun p => primeCubicCoeff p.val.val a b 1)
          (fun p => primeCubicGood p.val.val a b) d / Real.sqrt d) *
            EulerDeletion.curveExponentialSeries (highPrimeModel a b) (U / d) := by
  have hfun : (highPrimeModel ((v : ℤ) ^ 4 * a) ((v : ℤ) ^ 6 * b) : ℕ → ℝ) =
      EulerDeletion.deletedDirichletCoeff (highDeletionLabel v)
        (fun p => primeCubicCoeff p.val.val a b 1)
        (fun p => primeCubicGood p.val.val a b) (highPrimeModel a b) :=
    funext (highPrimeModel_scale_coeff a b hv)
  rw [hfun, EulerDeletion.deletedDirichletCoeff_series_eq_scaled
    (highDeletionLabel v) (fun p => primeCubicCoeff p.val.val a b 1)
      (fun p => primeCubicGood p.val.val a b) (highPrimeModel a b) hU C k hcoeff,
    highDeletionLabel_squareProduct hv6]

#print axioms primeCubicSeries_coeff
#print axioms primeCubicSeries_scale
#print axioms highPrimeNorthcott
#print axioms mem_highDeletionSet
#print axioms highPrimeModel_isMultiplicative
#print axioms highPrimeModel_scale
#print axioms highDeletionLabel_one_lt
#print axioms highDeletionLabel_squareProduct
#print axioms highPrimeModel_scale_coeff
#print axioms highPrimeModel_scale_series

end EllipticFirstMoment
