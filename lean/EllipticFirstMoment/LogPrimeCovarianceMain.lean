import EllipticFirstMoment.LogPrimeCovariance

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! The complete covariance main term for primes in a dyadic interval.
Its size is the number of twists times log N, not the interval length
times log N. The off-diagonal ramified product is kept exact. -/

namespace EllipticFirstMoment

open Complex
open scoped BigOperators Classical ComplexConjugate

theorem prime_covariance_ramified_diagonal {p : ℕ} (hp : p.Prime) :
    (∏ r ∈ (covarianceTwistQuotient p p).primeFactors, 64 / (r : ℝ)) = 1 := by
  simp [covarianceTwistQuotient_eq, Nat.div_self hp.pos]

theorem prime_covariance_ramified_off_diagonal {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (∏ r ∈ (covarianceTwistQuotient p q).primeFactors, 64 / (r : ℝ)) =
      4096 / ((p : ℝ) * (q : ℝ)) := by
  have hgcd : p.gcd q = 1 := ((Nat.coprime_primes hp hq).mpr hpq).gcd_eq_one
  rw [covarianceTwistQuotient_eq, hgcd, Nat.div_one, Nat.div_one,
    Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors,
    Finset.singleton_union, Finset.prod_insert (by simpa using hpq), Finset.prod_singleton]
  rw [div_mul_div_comm]
  norm_num

/-- A purely elementary bound. No asymptotic for primes in the interval
is used: its natural-integer cardinality bound suffices for the off-diagonal. -/
theorem prime_covariance_ramified_sum_le_card
    {D : ℝ} (hD : 2 ≤ D) (F : Finset ℕ)
    (hF : ∀ p ∈ F, p.Prime ∧ D < (p : ℝ) ∧ (p : ℝ) ≤ 2 * D) :
    (∑ p ∈ F, ∑ q ∈ F,
      (∏ r ∈ (covarianceTwistQuotient p q).primeFactors, 64 / (r : ℝ))) ≤
        4097 * (F.card : ℝ) := by
  have hD0 : 0 < D := by linarith
  have hDsq : 0 < D ^ 2 := sq_pos_of_pos hD0
  have hsub : F ⊆ Finset.Icc 1 ⌊2 * D⌋₊ := by
    intro p hp
    exact Finset.mem_Icc.mpr ⟨(hF p hp).1.one_le, Nat.le_floor (hF p hp).2.2⟩
  have hcardN : F.card ≤ ⌊2 * D⌋₊ := by
    have h := Finset.card_le_card hsub
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using h
  have hcard : (F.card : ℝ) ≤ 2 * D :=
    (Nat.cast_le.mpr hcardN).trans (Nat.floor_le (by positivity))
  have hcard2 : (F.card : ℝ) ≤ D ^ 2 := by nlinarith
  have hpoint (p : ℕ) (hp : p ∈ F) (q : ℕ) (hq : q ∈ F) :
      (∏ r ∈ (covarianceTwistQuotient p q).primeFactors, 64 / (r : ℝ)) ≤
        (if p = q then (1 : ℝ) else 0) + 4096 / D ^ 2 := by
    by_cases hpq : p = q
    · subst q
      rw [prime_covariance_ramified_diagonal (hF p hp).1, if_pos rfl]
      exact le_add_of_nonneg_right (by positivity)
    · rw [prime_covariance_ramified_off_diagonal (hF p hp).1 (hF q hq).1 hpq,
        if_neg hpq, zero_add]
      have hden : D ^ 2 ≤ (p : ℝ) * (q : ℝ) := by
        simpa only [pow_two] using mul_le_mul (hF p hp).2.1.le (hF q hq).2.1.le
          hD0.le (Nat.cast_nonneg p)
      exact div_le_div_of_nonneg_left (by norm_num) hDsq hden
  have hdiag (p : ℕ) (hp : p ∈ F) :
      (∑ q ∈ F, if p = q then (1 : ℝ) else 0) = 1 := by
    simp [eq_comm, hp]
  have hsum :
      (∑ p ∈ F, ∑ q ∈ F, ((if p = q then (1 : ℝ) else 0) + 4096 / D ^ 2)) =
        (F.card : ℝ) + (F.card : ℝ) ^ 2 * (4096 / D ^ 2) := by
    calc
      _ = ∑ p ∈ F, (1 + (F.card : ℝ) * (4096 / D ^ 2)) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.sum_add_distrib, hdiag p hp]
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
  have hK2 : (F.card : ℝ) ^ 2 ≤ (F.card : ℝ) * D ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hcard2 (Nat.cast_nonneg F.card)
    nlinarith
  have hKdiv : (F.card : ℝ) ^ 2 / D ^ 2 ≤ (F.card : ℝ) :=
    (div_le_iff₀ hDsq).mpr hK2
  calc
    _ ≤ ∑ p ∈ F, ∑ q ∈ F, ((if p = q then (1 : ℝ) else 0) + 4096 / D ^ 2) :=
      Finset.sum_le_sum (fun p hp => Finset.sum_le_sum (fun q hq => hpoint p hp q hq))
    _ = (F.card : ℝ) + 4096 * ((F.card : ℝ) ^ 2 / D ^ 2) := by rw [hsum]; ring
    _ ≤ (F.card : ℝ) + 4096 * (F.card : ℝ) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hKdiv (by norm_num))
    _ = _ := by ring

/-- The actual complete polynomial main term with prime twists. Both
coefficient families remain complex and common to the integer models. -/
theorem prime_covarianceCompletePolynomial_logarithmic
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 2 ≤ D → ∀ N : ℕ, 2 ≤ N →
      ∀ F : Finset ℕ,
      (∀ p ∈ F, p.Prime ∧ p.Coprime 6 ∧ D < (p : ℝ) ∧ (p : ℝ) ≤ 2 * D) →
      ∀ β b : ℕ → ℂ, (∀ n ∈ Finset.Icc 1 N, ‖β n‖ ≤ 1) →
      (∀ p ∈ F, ‖b p‖ ≤ 1) →
      ‖covarianceCompletePolynomial F N β b‖ ≤ C * (F.card : ℝ) * Real.log N := by
  obtain ⟨C, hC, hmass⟩ := covariance_index_complete_mass_log_exact hH hMertens
  refine ⟨4097 * C, by positivity, ?_⟩
  intro D hD N hN F hF β b hβ hb
  have hlog : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hpair (p : ℕ) (hp : p ∈ F) (q : ℕ) (hq : q ∈ F) :
      ‖∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        covarianceComplexPairWeight β b p q m n *
          (covarianceIndexCompleteAverage m n (covarianceTwistQuotient p q) (p.gcd q) : ℂ)‖ ≤
        C * (∏ r ∈ (covarianceTwistQuotient p q).primeFactors, 64 / (r : ℝ)) *
          Real.log N :=
    (covarianceCompletePolynomial_pair_norm_le F N β b hβ (hb p hp) (hb q hq)).trans
      (hmass p q (hF p hp).1.squarefree (hF q hq).1.squarefree
        (hF p hp).2.1 (hF q hq).2.1 N hN)
  have hsum := prime_covariance_ramified_sum_le_card hD F
    (fun p hp => ⟨(hF p hp).1, (hF p hp).2.2⟩)
  unfold covarianceCompletePolynomial
  calc
    _ ≤ ∑ p ∈ F, ∑ q ∈ F,
        C * (∏ r ∈ (covarianceTwistQuotient p q).primeFactors, 64 / (r : ℝ)) *
          Real.log N := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro p hp
      exact (norm_sum_le _ _).trans
        (Finset.sum_le_sum (fun q hq => hpair p hp q hq))
    _ = (C * Real.log N) * (∑ p ∈ F, ∑ q ∈ F,
        (∏ r ∈ (covarianceTwistQuotient p q).primeFactors, 64 / (r : ℝ))) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro q hq
      ring
    _ ≤ (C * Real.log N) * (4097 * (F.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg hC.le hlog)
    _ = _ := by ring

theorem prime_covarianceCompletePolynomial_phase_logarithmic
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 2 ≤ D → ∀ N : ℕ, 2 ≤ N →
      ∀ F : Finset ℕ,
      (∀ p ∈ F, p.Prime ∧ p.Coprime 6 ∧ D < (p : ℝ) ∧ (p : ℝ) ≤ 2 * D) →
      ∀ α b : ℕ → ℂ, (∀ n ∈ Finset.Icc 1 N, ‖α n‖ ≤ 1) →
      (∀ p ∈ F, ‖b p‖ ≤ 1) → ∀ t : ℝ,
      ‖covarianceCompletePolynomial F N (covariancePhaseCoefficient α t) b‖ ≤
        C * (F.card : ℝ) * Real.log N := by
  obtain ⟨C, hC, hbound⟩ := prime_covarianceCompletePolynomial_logarithmic hH hMertens
  refine ⟨C, hC, ?_⟩
  intro D hD N hN F hF α b hα hb t
  apply hbound D hD N hN F hF (covariancePhaseCoefficient α t) b _ hb
  intro n hn
  exact covariancePhaseCoefficient_norm_le t (Finset.mem_Icc.mp hn).1 (hα n hn)

#print axioms prime_covariance_ramified_diagonal
#print axioms prime_covariance_ramified_off_diagonal
#print axioms prime_covariance_ramified_sum_le_card
#print axioms prime_covarianceCompletePolynomial_logarithmic
#print axioms prime_covarianceCompletePolynomial_phase_logarithmic

end EllipticFirstMoment
