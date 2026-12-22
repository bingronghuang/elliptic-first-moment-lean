import EllipticFirstMoment.CovarianceLocalEuler
import EllipticFirstMoment.CovarianceRamifiedLocal
import EllipticFirstMoment.CovariancePrimeProductGrowth
import EllipticFirstMoment.DeletionGrowth

set_option autoImplicit false

/-! Finite products of the actual local covariance masses.
The constants precede all prime sets and exponent truncations. The
ramified primes give q^(-1+epsilon); the unrestricted primes give
M^epsilon. CRT identification with the global complete average and
the primes 2 and 3 are separate steps, not assumptions of these lemmas.
Development draft awaiting compilation. -/

namespace EllipticFirstMoment

open Finset Filter

noncomputable def covarianceLocalMass (p : ℕ) (hp : p.Prime)
    (ramified : Bool) (S : Finset (ℕ × ℕ)) : ℝ :=
  letI : Fact p.Prime := ⟨hp⟩
  let w := if ramified then covarianceDiscriminantWeight p else fun _ _ => 1
  ∑ i ∈ S, |covarianceLocalAverage p w i.1 i.2| /
    (Real.sqrt p) ^ (i.1 + i.2)

theorem covarianceLocalMass_nonneg (p : ℕ) (hp : p.Prime)
    (ramified : Bool) (S : Finset (ℕ × ℕ)) :
    0 ≤ covarianceLocalMass p hp ramified S := by
  unfold covarianceLocalMass
  exact Finset.sum_nonneg (fun i hi => by positivity)

theorem covarianceLocalMass_unramified_le (hH : PrimeCubicHasseInput)
    {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (S : Finset (ℕ × ℕ)) :
    covarianceLocalMass p hp false S ≤ 1 + 1 / (p : ℝ) + 256 / (p : ℝ) ^ 2 := by
  letI : Fact p.Prime := ⟨hp⟩
  exact covariance_local_euler_factor_le hH hp3 S

theorem covarianceLocalMass_ramified_le (hH : PrimeCubicHasseInput)
    {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (S : Finset (ℕ × ℕ)) :
    covarianceLocalMass p hp true S ≤ 64 / (p : ℝ) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ))
      ((ZMod.natCast_eq_zero_iff 2 p).mp h)
    omega
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < (3 : ℕ))
      ((ZMod.natCast_eq_zero_iff 3 p).mp h)
    omega
  exact covariance_discriminant_local_factor_le hH hp3 hF h2 h3 S

/-- A fixed cost per distinct positive integer is subpolynomial in their
product. Distinctness is retained by the finite set. -/
theorem finite_constant_product_small_power {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Finset ℕ, (∀ p ∈ P, 0 < p) →
      (∏ _p ∈ P, (64 : ℝ)) ≤ C * ((∏ p ∈ P, p : ℕ) : ℝ) ^ η := by
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop hη).eventually (Filter.eventually_ge_atTop (64 : ℝ)))
  obtain ⟨N, hN⟩ := exists_nat_ge B
  have hlarge (p : ℕ) (hp : N ≤ p) : (64 : ℝ) ≤ (p : ℝ) ^ η :=
    hB p (hN.trans (by exact_mod_cast hp))
  refine ⟨(64 : ℝ) ^ N, by positivity, ?_⟩
  intro P hp
  have hpoint (p : ℕ) (hmem : p ∈ P) :
      (64 : ℝ) ≤ (if p < N then (64 : ℝ) else 1) * (p : ℝ) ^ η := by
    have hr := Real.one_le_rpow (by exact_mod_cast hp p hmem : (1 : ℝ) ≤ p) hη.le
    split_ifs with hsmall
    · nlinarith
    · simpa using hlarge p (by omega)
  have hcard : (P.filter (fun p => p < N)).card ≤ N := by
    have hsub : P.filter (fun p => p < N) ⊆ Finset.range N := by
      intro p hmem
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hmem).2
    simpa using Finset.card_le_card hsub
  have hsmall : (∏ p ∈ P, if p < N then (64 : ℝ) else 1) ≤ (64 : ℝ) ^ N := by
    rw [← Finset.prod_filter (fun p => p < N) (fun _ => (64 : ℝ))]
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 64) hcard
  calc
    _ ≤ ∏ p ∈ P, ((if p < N then (64 : ℝ) else 1) * (p : ℝ) ^ η) :=
      Finset.prod_le_prod₀ (fun _ _ => by norm_num) hpoint
    _ = (∏ p ∈ P, if p < N then (64 : ℝ) else 1) *
        ((∏ p ∈ P, p : ℕ) : ℝ) ^ η := by
      rw [Finset.prod_mul_distrib, EulerDeletion.finite_nat_rpow_product]
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem covariance_ramified_majorant_small_power {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, Squarefree q →
      (∏ p ∈ q.primeFactors, 64 / (p : ℝ)) ≤ C * (q : ℝ) ^ (η - 1) := by
  obtain ⟨C, hC, hbound⟩ := finite_constant_product_small_power hη
  refine ⟨C, hC, ?_⟩
  intro q hq
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq.ne_zero)
  have hp : (∏ p ∈ q.primeFactors, (p : ℝ)) = (q : ℝ) := by
    simpa only [Nat.cast_prod] using congrArg (fun n : ℕ => (n : ℝ))
      (Nat.prod_primeFactors_of_squarefree hq)
  calc
    _ = (∏ _p ∈ q.primeFactors, (64 : ℝ)) / (q : ℝ) := by
      rw [Finset.prod_div_distrib, hp]
    _ ≤ (C * (q : ℝ) ^ η) / (q : ℝ) := by
      apply div_le_div_of_nonneg_right _ hqpos.le
      simpa only [Nat.prod_primeFactors_of_squarefree hq] using
        hbound q.primeFactors (fun _ hmem => Nat.pos_of_mem_primeFactors hmem)
    _ = C * (q : ℝ) ^ (η - 1) := by
      rw [Real.rpow_sub hqpos, Real.rpow_one]
      ring

/-- Actual ramified local sums, with completely independent finite
exponent sets at each prime. No global mean estimate is an input. -/
theorem covariance_ramified_local_product (hH : PrimeCubicHasseInput)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (hq : Squarefree q),
      (∀ p ∈ q.primeFactors, 3 < p) →
      ∀ S : (p : ↥q.primeFactors) → Finset (ℕ × ℕ),
      (∏ p : ↥q.primeFactors, covarianceLocalMass p.val
        (Nat.prime_of_mem_primeFactors p.property) true (S p)) ≤
          C * (q : ℝ) ^ (η - 1) := by
  obtain ⟨C, hC, hbound⟩ := covariance_ramified_majorant_small_power hη
  refine ⟨C, hC, ?_⟩
  intro q hq hp3 S
  calc
    _ ≤ ∏ p : ↥q.primeFactors, 64 / (p.val : ℝ) :=
      Finset.prod_le_prod₀ (fun p _ => covarianceLocalMass_nonneg _ _ _ _)
        (fun p _ => covarianceLocalMass_ramified_le hH _ (hp3 p.val p.property) (S p))
    _ = ∏ p ∈ q.primeFactors, 64 / (p : ℝ) :=
      Finset.prod_coe_sort q.primeFactors (fun p => 64 / (p : ℝ))
    _ ≤ _ := hbound q hq

theorem covariance_unramified_local_product (hH : PrimeCubicHasseInput)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℝ), 2 ≤ M →
      ∀ (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime),
      (∀ p ∈ P, 3 < p) → (∀ p ∈ P, (p : ℝ) ≤ M) →
      ∀ S : (p : ↥P) → Finset (ℕ × ℕ),
      (∏ p : ↥P, covarianceLocalMass p.val (hp p.val p.property) false (S p)) ≤
        C * M ^ η := by
  obtain ⟨C, hC, hbound⟩ := covariance_prime_product_small_power η hη
  refine ⟨C, hC, ?_⟩
  intro M hM P hp hp3 hpM S
  calc
    _ ≤ ∏ p : ↥P, (1 + 1 / (p.val : ℝ) + 256 / (p.val : ℝ) ^ 2) :=
      Finset.prod_le_prod₀ (fun p _ => covarianceLocalMass_nonneg _ _ _ _)
        (fun p _ => covarianceLocalMass_unramified_le hH _ (hp3 p.val p.property) (S p))
    _ = ∏ p ∈ P, (1 + 1 / (p : ℝ) + 256 / (p : ℝ) ^ 2) :=
      Finset.prod_coe_sort P (fun p => 1 + 1 / (p : ℝ) + 256 / (p : ℝ) ^ 2)
    _ ≤ _ := hbound M hM P hp hpM

#print axioms covarianceLocalMass
#print axioms covarianceLocalMass_nonneg
#print axioms covarianceLocalMass_unramified_le
#print axioms covarianceLocalMass_ramified_le
#print axioms finite_constant_product_small_power
#print axioms covariance_ramified_majorant_small_power
#print axioms covariance_ramified_local_product
#print axioms covariance_unramified_local_product

end EllipticFirstMoment
