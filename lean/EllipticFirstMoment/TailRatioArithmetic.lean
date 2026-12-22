import EllipticFirstMoment.TailSquareDivisor
import Mathlib.Data.Nat.GCD.BigOperators

/-!
# The arithmetic part of the conductor squareclass reduction

This file does not define an elliptic-curve conductor.  The remaining
elliptic input is displayed in `prime_square_dvd_of_squareclass_ratio`:
at `p > 3`, a cubic discriminant of valuation one has conductor divisible
by `p`.  All implications from that input to the square-divisor tail are
ordinary integer arithmetic.
-/

namespace EllipticFirstMoment

def squarefreeAwayFromSix (R : ℕ) : ℕ :=
  ∏ p ∈ R.primeFactors.filter (fun p => 3 < p), p

theorem squarefreeAwayFromSix_squarefree (R : ℕ) : Squarefree (squarefreeAwayFromSix R) := by
  apply (Nat.squarefree_prod_primeFactors R).squarefree_of_dvd
  exact Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)

theorem squarefreeAwayFromSix_dvd (R : ℕ) : squarefreeAwayFromSix R ∣ R := by
  exact (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)).trans
    R.prod_primeFactors_dvd

theorem squarefreeAwayFromSix_coprime (R : ℕ) : (squarefreeAwayFromSix R).Coprime 6 := by
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  obtain ⟨hpR, hp3⟩ := Finset.mem_filter.mp hp
  have hprime := Nat.prime_of_mem_primeFactors hpR
  apply hprime.coprime_iff_not_dvd.mpr
  intro h6
  have h23 : p ∣ 2 ∨ p ∣ 3 := hprime.dvd_mul.mp (by simpa using h6 : p ∣ 2 * 3)
  rcases h23 with h2 | h3
  · have := Nat.le_of_dvd (by decide : 0 < 2) h2
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) h3
    omega

theorem squarefree_le_six_mul_away {R : ℕ} (hR : Squarefree R) :
    R ≤ 6 * squarefreeAwayFromSix R := by
  classical
  let small := R.primeFactors.filter (fun p => ¬ 3 < p)
  have hsmall : small ⊆ {2, 3} := by
    intro p hp
    obtain ⟨hpR, hp3⟩ := Finset.mem_filter.mp hp
    have hp2 := (Nat.prime_of_mem_primeFactors hpR).two_le
    have hp23 : p = 2 ∨ p = 3 := by omega
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hp23
  have hsix : (∏ p ∈ small, p) ∣ 6 := by
    simpa using Finset.prod_dvd_prod_of_subset small {2, 3} id hsmall
  have hle : (∏ p ∈ small, p) ≤ 6 := Nat.le_of_dvd (by decide) hsix
  have hprod : squarefreeAwayFromSix R * (∏ p ∈ small, p) = R := by
    exact (Finset.prod_filter_mul_prod_filter_not R.primeFactors (fun p => 3 < p) id).trans
      (Nat.prod_primeFactors_of_squarefree hR)
  calc
    R = squarefreeAwayFromSix R * (∏ p ∈ small, p) := hprod.symm
    _ ≤ squarefreeAwayFromSix R * 6 := Nat.mul_le_mul_left _ hle
    _ = 6 * squarefreeAwayFromSix R := Nat.mul_comm _ _

/-- This is the only local elliptic implication needed by the following arithmetic reduction.
It remains an explicit hypothesis here; this theorem is not a conductor theorem. -/
theorem prime_square_dvd_of_squareclass_ratio {F N R s p : ℕ}
    (hF : F ≠ 0) (hN : N ≠ 0) (hR : Squarefree R)
    (hratio : 16 * F = R * s ^ 2 * N) (hp : p.Prime) (hp3 : 3 < p) (hpR : p ∣ R)
    (hlocal : F.factorization p = 1 → p ∣ N) : p ^ 2 ∣ F := by
  have hs : s ≠ 0 := by
    intro hs0
    simp [hs0, hF] at hratio
  have hp16 : ¬ p ∣ 16 := by
    intro h
    have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (by norm_num; exact h : p ∣ (2 : ℕ) ^ 4)
    have := Nat.le_of_dvd (by decide : 0 < 2) h2
    omega
  have he := congrArg (fun n : ℕ => n.factorization p) hratio
  simp only [Nat.factorization_mul (by decide : (16 : ℕ) ≠ 0) hF,
    Nat.factorization_mul (mul_ne_zero hR.ne_zero (pow_ne_zero _ hs)) hN,
    Nat.factorization_mul hR.ne_zero (pow_ne_zero _ hs),
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_eq_zero_of_not_dvd hp16,
    Nat.factorization_eq_one_of_squarefree hR hp hpR, zero_add] at he
  apply (hp.pow_dvd_iff_le_factorization hF).mpr
  by_contra h
  have hv : F.factorization p = 1 := by omega
  have hnp := hp.factorization_pos_of_dvd hN (hlocal hv)
  omega

theorem squarefreeAwayFromSix_sq_dvd_of_squareclass_ratio {F N R s : ℕ}
    (hF : F ≠ 0) (hN : N ≠ 0) (hR : Squarefree R)
    (hratio : 16 * F = R * s ^ 2 * N)
    (hlocal : ∀ p : ℕ, p.Prime → 3 < p → F.factorization p = 1 → p ∣ N) :
    squarefreeAwayFromSix R ^ 2 ∣ F := by
  classical
  unfold squarefreeAwayFromSix
  rw [← Finset.prod_pow]
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp q hq hpq
    have hp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hq' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    change IsRelPrime (p ^ 2) (q ^ 2)
    exact Nat.coprime_iff_isRelPrime.mp
      ((((Nat.coprime_primes hp' hq').mpr hpq).pow_left 2).pow_right 2)
  · intro p hp
    obtain ⟨hpR, hp3⟩ := Finset.mem_filter.mp hp
    have hp' := Nat.prime_of_mem_primeFactors hpR
    exact prime_square_dvd_of_squareclass_ratio hF hN hR hratio hp' hp3
      (Nat.dvd_of_mem_primeFactors hpR) (hlocal p hp' hp3)

/-- From explicit squareclass arithmetic and the displayed local input to
the exact squarefree divisor needed by `tail_square_divisor_bound`. -/
theorem exists_squarefree_divisor_of_large_ratio {F : ℤ} {N R s : ℕ} {T : ℝ}
    (hF : F ≠ 0) (hN : N ≠ 0) (hR : Squarefree R)
    (hratio : 16 * F.natAbs = R * s ^ 2 * N) (hT : T < (R : ℝ))
    (hlocal : ∀ p : ℕ, p.Prime → 3 < p → F.natAbs.factorization p = 1 → p ∣ N) :
    ∃ r : ℕ, T / 6 < (r : ℝ) ∧ Squarefree r ∧ r.Coprime 6 ∧ (r : ℤ) ^ 2 ∣ F := by
  refine ⟨squarefreeAwayFromSix R, ?_, squarefreeAwayFromSix_squarefree R,
    squarefreeAwayFromSix_coprime R, ?_⟩
  · have hle : (R : ℝ) ≤ 6 * (squarefreeAwayFromSix R : ℝ) := by
      exact_mod_cast squarefree_le_six_mul_away hR
    linarith
  · apply Int.natAbs_dvd_natAbs.mp
    simpa only [Int.natAbs_pow, Int.natAbs_natCast] using
      squarefreeAwayFromSix_sq_dvd_of_squareclass_ratio
        (Int.natAbs_ne_zero.mpr hF) hN hR hratio hlocal

end EllipticFirstMoment
