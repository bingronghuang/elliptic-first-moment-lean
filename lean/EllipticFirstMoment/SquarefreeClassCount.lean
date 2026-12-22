import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Finset.Card

/-! # Counting squarefree classes with fixed exponents away from a period

For squarefree integers, the gcd with a positive period records every
prime exponent supported on that period. If the remaining exponents
are fixed, this gcd is an actual injection into the period's divisors.
Draft pending compilation.
-/

namespace EllipticFirstMoment

/-- A squarefree integer is determined by its gcd with `c` and its
prime exponents away from `c`. -/
theorem squarefree_eq_of_gcd_eq_and_factorization_eq_away
    {a b c : ℕ} (hc : 0 < c) (ha : Squarefree a) (hb : Squarefree b)
    (haway : ∀ p : ℕ, p.Prime → ¬ p ∣ c →
      a.factorization p = b.factorization p)
    (hgcd : a.gcd c = b.gcd c) : a = b := by
  apply Nat.eq_of_factorization_eq ha.ne_zero hb.ne_zero
  intro p
  by_cases hp : p.Prime
  · by_cases hpc : p ∣ c
    · have hcp : 1 ≤ c.factorization p :=
        (hp.dvd_iff_one_le_factorization hc.ne').mp hpc
      have hap : a.factorization p ≤ c.factorization p :=
        (ha.natFactorization_le_one p).trans hcp
      have hbp : b.factorization p ≤ c.factorization p :=
        (hb.natFactorization_le_one p).trans hcp
      have he := congrArg (fun n : ℕ => n.factorization p) hgcd
      simpa only [Nat.factorization_gcd ha.ne_zero hc.ne',
        Nat.factorization_gcd hb.ne_zero hc.ne', Finsupp.inf_apply,
        inf_eq_left.mpr hap, inf_eq_left.mpr hbp] using he
    · exact haway p hp hpc
  · simp only [Nat.factorization_eq_zero_of_not_prime a hp,
      Nat.factorization_eq_zero_of_not_prime b hp]

/-- The injection is proved from squarefreeness and the equality of
external exponents; it is not an additional counting hypothesis. -/
theorem squarefree_gcd_injOn_of_factorization_eq_away
    {c : ℕ} (hc : 0 < c) (T : Finset ℕ)
    (hsquare : ∀ t ∈ T, Squarefree t)
    (haway : ∀ a ∈ T, ∀ b ∈ T, ∀ p : ℕ, p.Prime → ¬ p ∣ c →
      a.factorization p = b.factorization p) :
    Set.InjOn (fun t : ℕ => t.gcd c) (T : Set ℕ) := by
  intro a ha b hb hgcd
  exact squarefree_eq_of_gcd_eq_and_factorization_eq_away hc
    (hsquare a ha) (hsquare b hb) (haway a ha b hb) hgcd

theorem squarefree_class_card_le_divisors
    {c : ℕ} (hc : 0 < c) (T : Finset ℕ)
    (hsquare : ∀ t ∈ T, Squarefree t)
    (haway : ∀ a ∈ T, ∀ b ∈ T, ∀ p : ℕ, p.Prime → ¬ p ∣ c →
      a.factorization p = b.factorization p) :
    T.card ≤ c.divisors.card := by
  apply Finset.card_le_card_of_injOn (fun t : ℕ => t.gcd c)
  · intro t _
    exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right t c, hc.ne'⟩
  · exact squarefree_gcd_injOn_of_factorization_eq_away hc T hsquare haway

/-- A form suited to a fixed output character: its conductor supplies
the common prime-exponent function away from `c`. -/
theorem squarefree_class_card_le_divisors_of_profile
    {c : ℕ} (hc : 0 < c) (T : Finset ℕ) (e : ℕ → ℕ)
    (hsquare : ∀ t ∈ T, Squarefree t)
    (hprofile : ∀ t ∈ T, ∀ p : ℕ, p.Prime → ¬ p ∣ c →
      t.factorization p = e p) :
    T.card ≤ c.divisors.card := by
  apply squarefree_class_card_le_divisors hc T hsquare
  intro a ha b hb p hp hpc
  exact (hprofile a ha p hp hpc).trans (hprofile b hb p hp hpc).symm

#print axioms squarefree_eq_of_gcd_eq_and_factorization_eq_away
#print axioms squarefree_gcd_injOn_of_factorization_eq_away
#print axioms squarefree_class_card_le_divisors
#print axioms squarefree_class_card_le_divisors_of_profile

end EllipticFirstMoment
