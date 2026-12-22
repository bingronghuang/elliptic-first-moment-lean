import EllipticFirstMoment.IdealDivisorCounting
import EllipticFirstMoment.MaximalQuadraticDedekind
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.RamificationInertia.Basic

/-!
# Uniform counting of ideal divisors in quadratic orders

The degree formula for actual ramification and inertia bounds the number
of ideal divisors of a principal integer ideal by a power of the ordinary
divisor function.  In degree two, the bound obtained here is `tau(n)^2`.
-/

namespace EllipticFirstMoment

variable {S : Type*} [CommRing S] [IsDedekindDomain S]
  [Module.Finite ℤ S] [CharZero S]

theorem idealDivisorCount_map_prime_pow_le (p : Ideal ℤ) [p.IsMaximal]
    (hp : p ≠ 0) (k : ℕ) :
    idealDivisorCount ((p.map (algebraMap ℤ S)) ^ k) ≤ (k + 1) ^ Module.finrank ℤ S := by
  classical
  let t : Finset (Ideal S) := (p.primesOver S).toFinset
  have hprime (P : Ideal S) (hP : P ∈ t) : Prime P := by
    have hm : P ∈ p.primesOver S := Set.mem_toFinset.mp hP
    exact Ideal.prime_of_isPrime (Ideal.ne_bot_of_mem_primesOver hp hm) hm.1
  have hfac : p.map (algebraMap ℤ S) = ∏ P ∈ t, P ^ P.ramificationIdx ℤ := by
    simpa only [t] using Ideal.map_algebraMap_eq_finsetProd_pow (R := S) hp
  have hsum : (∑ P ∈ t, P.ramificationIdx ℤ) ≤ Module.finrank ℤ S := by
    calc
      _ = ∑ P : p.primesOver S, P.val.ramificationIdx ℤ :=
        (Finset.sum_set_coe (f := fun P : Ideal S => P.ramificationIdx ℤ) (p.primesOver S)).symm
      _ ≤ ∑ P : p.primesOver S, P.val.ramificationIdx ℤ * P.val.inertiaDeg ℤ := by
        apply Finset.sum_le_sum
        intro P _
        exact Nat.le_mul_of_pos_right _ (Ideal.inertiaDeg_pos P.val ℤ)
      _ = Module.finrank ℤ S := Ideal.sum_ramification_inertia_eq_finrank p S
  rw [hfac]
  exact (idealDivisorCount_pow_prime_prod_le t (fun P => P.ramificationIdx ℤ) hprime k).trans
    (Nat.pow_le_pow_right (by omega) hsum)

theorem idealDivisorCount_natPrime_pow_le (p : ℕ) (hp : p.Prime) (k : ℕ) :
    idealDivisorCount ((Ideal.span {(p : S)}) ^ k) ≤ (k + 1) ^ Module.finrank ℤ S := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  let pZ : Ideal ℤ := Ideal.span {(p : ℤ)}
  let : pZ.IsMaximal :=
    (Ideal.irreducible_iff_isMaximal_span_singleton hpZ.ne_zero).mp hpZ.irreducible
  have hpZ0 : pZ ≠ 0 := by
    change Ideal.span {(p : ℤ)} ≠ ⊥
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact hpZ.ne_zero
  have h := idealDivisorCount_map_prime_pow_le (S := S) pZ hpZ0 k
  simpa only [pZ, Ideal.map_span, Set.image_singleton, map_natCast] using h

/-- A degree-`d` maximal order has at most `tau(n)^d` ideal divisors of `(n)`. -/
theorem idealDivisorCount_natCast_le (n : ℕ) (hn : n ≠ 0) :
    idealDivisorCount (Ideal.span {(n : S)}) ≤ n.divisors.card ^ Module.finrank ℤ S := by
  exact idealDivisorCount_natCast_le_of_prime_pow (Module.finrank ℤ S)
    (fun p hp k => idealDivisorCount_natPrime_pow_le p hp k) n hn

theorem idealDivisorCount_intCast_le (n : ℤ) (hn : n ≠ 0) :
    idealDivisorCount (Ideal.span {(n : S)}) ≤ n.natAbs.divisors.card ^ Module.finrank ℤ S := by
  have hspan := congrArg (Ideal.map (algebraMap ℤ S)) (Int.span_natAbs n)
  simp only [Ideal.map_span, Set.image_singleton, map_natCast] at hspan
  change Ideal.span {(n.natAbs : S)} = Ideal.span {(n : S)} at hspan
  rw [← hspan]
  exact idealDivisorCount_natCast_le n.natAbs (Int.natAbs_ne_zero.mpr hn)

theorem quadratic_idealDivisorCount_intCast_le {A B : ℤ}
    [IsDedekindDomain (QuadraticAlgebra ℤ A B)] (n : ℤ) (hn : n ≠ 0) :
    idealDivisorCount (Ideal.span {(n : QuadraticAlgebra ℤ A B)}) ≤ n.natAbs.divisors.card ^ 2 := by
  simpa only [QuadraticAlgebra.finrank_eq_two] using
    idealDivisorCount_intCast_le (S := QuadraticAlgebra ℤ A B) n hn

end EllipticFirstMoment
