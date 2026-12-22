import EllipticFirstMoment.DeletionPrimes
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Subpolynomial growth of the concrete Euler-deletion majorant

For each positive η the finite product over prime divisors of v is
bounded by C(η) v^η. The constant is independent of the model and v.
This is proved by separating finitely many small integers from the
range where p^η ≥ 4, rather than postulating a divisor-function bound.
-/

namespace EllipticFirstMoment.EulerDeletion

open Finset Filter

noncomputable def deletionWeight (p : ℕ) : ℝ :=
  1 + 2 / Real.sqrt p + 1 / (p : ℝ)

theorem deletionWeight_nonneg (p : ℕ) : 0 ≤ deletionWeight p := by
  unfold deletionWeight
  positivity

theorem deletionWeight_le_four {p : ℕ} (hp : 0 < p) : deletionWeight p ≤ 4 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hs1 : 1 ≤ Real.sqrt p := by
    simpa using Real.sqrt_le_sqrt hp1
  have h2 := div_le_self (by norm_num : (0 : ℝ) ≤ 2) hs1
  have h1 := div_le_self (by norm_num : (0 : ℝ) ≤ 1) hp1
  unfold deletionWeight
  linarith

theorem finite_nat_rpow_product (s : Finset ℕ) (η : ℝ) :
    (∏ p ∈ s, (p : ℝ) ^ η) = ((∏ p ∈ s, p : ℕ) : ℝ) ^ η := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
      rw [Finset.prod_insert hps, Finset.prod_insert hps, Nat.cast_mul, ih,
        Real.mul_rpow (Nat.cast_nonneg p) (Nat.cast_nonneg _)]

theorem exists_deletionWeight_product_bound {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Finset ℕ, (∀ p ∈ s, 0 < p) →
      (∏ p ∈ s, deletionWeight p) ≤ C * ((∏ p ∈ s, p : ℕ) : ℝ) ^ η := by
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop hη).eventually (Filter.eventually_ge_atTop (4 : ℝ)))
  obtain ⟨N, hN⟩ := exists_nat_ge B
  have hlarge : ∀ p : ℕ, N ≤ p → (4 : ℝ) ≤ (p : ℝ) ^ η := by
    intro p hp
    exact hB p (hN.trans (by exact_mod_cast hp))
  refine ⟨(4 : ℝ) ^ N, by positivity, ?_⟩
  intro s hs
  have hlocal : ∀ p ∈ s,
      deletionWeight p ≤ (if p < N then (4 : ℝ) else 1) * (p : ℝ) ^ η := by
    intro p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hs p hp
    have hr := Real.one_le_rpow hp1 hη.le
    split_ifs with hsmall
    · exact (deletionWeight_le_four (hs p hp)).trans (by nlinarith)
    · simpa using (deletionWeight_le_four (hs p hp)).trans (hlarge p (by omega))
  have hcard : (s.filter (fun p => p < N)).card ≤ N := by
    have hsub : s.filter (fun p => p < N) ⊆ Finset.range N := by
      intro p hp
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    simpa using Finset.card_le_card hsub
  have hsmall : (∏ p ∈ s, if p < N then (4 : ℝ) else 1) ≤ (4 : ℝ) ^ N := by
    rw [← Finset.prod_filter (fun p => p < N) (fun _ => (4 : ℝ))]
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hcard
  calc
    (∏ p ∈ s, deletionWeight p) ≤
        ∏ p ∈ s, ((if p < N then (4 : ℝ) else 1) * (p : ℝ) ^ η) :=
      Finset.prod_le_prod₀ (fun p _ => deletionWeight_nonneg p) hlocal
    _ = (∏ p ∈ s, if p < N then (4 : ℝ) else 1) *
        ((∏ p ∈ s, p : ℕ) : ℝ) ^ η := by
      rw [Finset.prod_mul_distrib, finite_nat_rpow_product]
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem primeDeletion_product_subpolynomial {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℕ, 0 < v →
      (∏ p : DeletionPrime v,
        (1 + 2 / Real.sqrt (primeLabel v p) + 1 / (primeLabel v p : ℝ))) ≤
          C * (v : ℝ) ^ η := by
  obtain ⟨C, hC, hprod⟩ := exists_deletionWeight_product_bound hη
  refine ⟨C, hC, ?_⟩
  intro v hv
  change (∏ p : ↥v.primeFactors, deletionWeight p.val) ≤ C * (v : ℝ) ^ η
  rw [Finset.prod_coe_sort v.primeFactors deletionWeight]
  have hrad : ((∏ p ∈ v.primeFactors, p : ℕ) : ℝ) ≤ v := by
    exact_mod_cast Nat.le_of_dvd hv (radical_dvd v)
  exact (hprod v.primeFactors (fun _ hp => Nat.pos_of_mem_primeFactors hp)).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hrad hη.le) hC.le)

theorem primeDeletionMajorant_subpolynomial {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℕ, 0 < v →
      (∑ d ∈ (radical v ^ 2).divisors,
        deletionMajorant (primeLabel v) d / Real.sqrt d) ≤ C * (v : ℝ) ^ η := by
  obtain ⟨C, hC, hprod⟩ := primeDeletion_product_subpolynomial hη
  refine ⟨C, hC, ?_⟩
  intro v hv
  rw [primeDeletionMajorant_sum]
  exact hprod v hv

theorem primeDeletionCoeff_subpolynomial {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℕ, 0 < v →
      ∀ (a : DeletionPrime v → ℝ) (g : DeletionPrime v → Bool),
        (∀ p, |a p| ≤ 2) →
        (∑ d ∈ (radical v ^ 2).divisors,
          |deletionCoeff (primeLabel v) a g d| / Real.sqrt d) ≤ C * (v : ℝ) ^ η := by
  obtain ⟨C, hC, hprod⟩ := primeDeletion_product_subpolynomial hη
  refine ⟨C, hC, ?_⟩
  intro v hv a g ha
  exact (primeDeletionCoeff_weighted_abs_sum_le v a g ha).trans (hprod v hv)

#print axioms deletionWeight_nonneg
#print axioms deletionWeight_le_four
#print axioms finite_nat_rpow_product
#print axioms exists_deletionWeight_product_bound
#print axioms primeDeletion_product_subpolynomial
#print axioms primeDeletionMajorant_subpolynomial
#print axioms primeDeletionCoeff_subpolynomial

end EllipticFirstMoment.EulerDeletion
