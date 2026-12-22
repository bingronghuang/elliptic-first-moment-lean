import EllipticFirstMoment.DirichletGaussNorm
import EllipticFirstMoment.ConductorFiberGrowth
import Mathlib.Data.Nat.Totient

/-! # Uniform Gauss weights

The Euler factor bound `q/φ(q) ≤ τ(q)` and the divisor estimate give the
small-power loss uniformly in the modulus and the actual character.
-/

namespace EllipticFirstMoment

open scoped BigOperators

theorem nat_le_totient_mul_primeFactors_powerset_card {n : ℕ} (hn : n ≠ 0) :
    n ≤ n.totient * n.primeFactors.powerset.card := by
  have hP : 0 < ∏ p ∈ n.primeFactors, (p - 1) := by
    apply Finset.prod_pos
    intro p hp
    exact Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  have hr : (∏ p ∈ n.primeFactors, p) ≤
      n.primeFactors.powerset.card * ∏ p ∈ n.primeFactors, (p - 1) := by
    calc
      _ ≤ ∏ p ∈ n.primeFactors, 2 * (p - 1) := by
        apply Finset.prod_le_prod
        intro p hp
        have := (Nat.prime_of_mem_primeFactors hp).two_le
        omega
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  have h := Nat.mul_le_mul_left n.totient hr
  rw [Nat.totient_mul_prod_primeFactors] at h
  rw [← mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h hP

theorem nat_le_totient_mul_divisors_card {n : ℕ} (hn : n ≠ 0) :
    n ≤ n.totient * n.divisors.card :=
  (nat_le_totient_mul_primeFactors_powerset_card hn).trans
    (Nat.mul_le_mul_left n.totient (primeFactors_powerset_card_le_divisors hn))

theorem div_totient_le_divisors_card {n : ℕ} (hn : 0 < n) :
    (n : ℝ) / n.totient ≤ n.divisors.card := by
  have hφ : (0 : ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  apply (div_le_iff₀ hφ).mpr
  have he := nat_le_totient_mul_divisors_card hn.ne'
  simpa only [Nat.cast_mul, mul_comm] using (show (n : ℝ) ≤
    ((n.totient * n.divisors.card : ℕ) : ℝ) by exact_mod_cast he)

/-- The constant is independent of both the modulus and the character. -/
theorem dirichlet_gauss_weight_subpolynomial {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      ‖gaussSum χ ZMod.stdAddChar‖ / q.totient ≤ C * (q : ℝ) ^ (-1 / 2 + η) := by
  obtain ⟨C, hC, hdiv⟩ := card_divisors_subpolynomial hη
  refine ⟨C, hC, ?_⟩
  intro q hqinst χ
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  calc
    _ ≤ Real.sqrt q / q.totient :=
      div_le_div_of_nonneg_right (dirichlet_gaussSum_norm_le_sqrt_level χ) hφ.le
    _ = ((q : ℝ) / q.totient) / Real.sqrt q := by
      apply (div_eq_div_iff hφ.ne' hs.ne').mpr
      field_simp [hφ.ne']
      nlinarith [Real.sq_sqrt hq.le]
    _ ≤ (q.divisors.card : ℝ) / Real.sqrt q :=
      div_le_div_of_nonneg_right
        (div_totient_le_divisors_card (Nat.pos_of_ne_zero (NeZero.ne q))) hs.le
    _ ≤ (C * (q : ℝ) ^ η) / Real.sqrt q :=
      div_le_div_of_nonneg_right (hdiv q (Nat.pos_of_ne_zero (NeZero.ne q))) hs.le
    _ = C * (q : ℝ) ^ (η - 1 / 2) := by
      rw [Real.rpow_sub hq, Real.sqrt_eq_rpow]
      ring
    _ = _ := by congr 2; ring

#print axioms div_totient_le_divisors_card
#print axioms dirichlet_gauss_weight_subpolynomial

end EllipticFirstMoment
