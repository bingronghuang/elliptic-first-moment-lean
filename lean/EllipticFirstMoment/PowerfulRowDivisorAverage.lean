import EllipticFirstMoment.IntegerResidueBox
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Field

set_option autoImplicit false

/-!
# The divisor expansion and lattice average of the powerful row weight

For squarefree m the product over p dividing m is exactly the divisor
sum with term (q/m) times the indicator q dividing a. The actual integer
residue count then gives the normalized row bound uniformly for every
positive real interval radius and every finite subset of that interval.
In particular a=0 is included. No row-average estimate is an input.
Source awaiting independent review and root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

noncomputable def powerfulRowWeight (m : ℕ) (a : ℤ) : ℝ :=
  ∏ p ∈ m.primeFactors, ((if (p : ℤ) ∣ a then (1 : ℝ) else 0) + 1 / (p : ℝ))

theorem powerfulRowWeight_nonneg (m : ℕ) (a : ℤ) : 0 ≤ powerfulRowWeight m a := by
  unfold powerfulRowWeight
  apply Finset.prod_nonneg
  intro p hp
  split_ifs <;> positivity

theorem prime_indicator_product (t : Finset ℕ)
    (ht : ∀ p ∈ t, p.Prime) (a : ℤ) :
    (∏ p ∈ t, if (p : ℤ) ∣ a then (p : ℝ) else 0) =
      if ((∏ p ∈ t, p : ℕ) : ℤ) ∣ a then ((∏ p ∈ t, p : ℕ) : ℝ) else 0 := by
  have hprod : ((∏ p ∈ t, p : ℕ) : ℤ) ∣ a ↔ ∀ p ∈ t, (p : ℤ) ∣ a := by
    rw [Int.natCast_dvd]
    constructor
    · intro h p hp
      exact Int.natCast_dvd.mpr ((Finset.dvd_prod_of_mem (fun p : ℕ => p) hp).trans h)
    · intro h
      exact Finset.prod_primes_dvd a.natAbs (fun p hp => (ht p hp).prime)
        (fun p hp => Int.natCast_dvd.mp (h p hp))
  by_cases hg : ∀ p ∈ t, (p : ℤ) ∣ a
  · rw [if_pos (hprod.mpr hg)]
    calc
      _ = ∏ p ∈ t, (p : ℝ) :=
        Finset.prod_congr rfl (fun p hp => if_pos (hg p hp))
      _ = _ := by simp only [Nat.cast_prod]
  · rw [if_neg (fun h => hg (hprod.mp h))]
    push_neg at hg
    obtain ⟨p, hp, hpa⟩ := hg
    exact Finset.prod_eq_zero hp (if_neg hpa)

theorem prime_one_add_indicator_eq_sum_divisors {m : ℕ}
    (hm : Squarefree m) (a : ℤ) :
    (∏ p ∈ m.primeFactors, ((if (p : ℤ) ∣ a then (p : ℝ) else 0) + 1)) =
      ∑ q ∈ m.divisors, if (q : ℤ) ∣ a then (q : ℝ) else 0 := by
  have hdivsum :
      (∑ q ∈ m.divisors, if (q : ℤ) ∣ a then (q : ℝ) else 0) =
      ∑ t ∈ m.primeFactors.powerset,
        if ((∏ p ∈ t, p : ℕ) : ℤ) ∣ a then ((∏ p ∈ t, p : ℕ) : ℝ) else 0 := by
    rw [← Nat.divisors_filter_squarefree_of_squarefree hm,
      Nat.sum_divisors_filter_squarefree hm.ne_zero, Nat.factors_eq]
    apply Finset.sum_congr rfl
    intro t ht
    simp only [t.prod_val, Function.id_def]
  rw [hdivsum, Finset.prod_add]
  simp only [Finset.prod_const_one, mul_one]
  apply Finset.sum_congr rfl
  intro t ht
  exact prime_indicator_product t
    (fun p hp => Nat.prime_of_mem_primeFactors ((Finset.mem_powerset.mp ht) hp)) a

theorem powerfulRowWeight_eq_divisor_sum {m : ℕ} (hm : Squarefree m) (a : ℤ) :
    powerfulRowWeight m a =
      ∑ q ∈ m.divisors, if (q : ℤ) ∣ a then (q : ℝ) / (m : ℝ) else 0 := by
  have hp (p : ℕ) (hp : p ∈ m.primeFactors) :
      ((if (p : ℤ) ∣ a then (1 : ℝ) else 0) + 1 / (p : ℝ)) =
        ((if (p : ℤ) ∣ a then (p : ℝ) else 0) + 1) / (p : ℝ) := by
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
    by_cases hpa : (p : ℤ) ∣ a
    · rw [if_pos hpa, if_pos hpa]
      field_simp [hp0]
    · rw [if_neg hpa, if_neg hpa]
      ring
  calc
    _ = ∏ p ∈ m.primeFactors,
        ((if (p : ℤ) ∣ a then (p : ℝ) else 0) + 1) / (p : ℝ) :=
      Finset.prod_congr rfl hp
    _ = (∏ p ∈ m.primeFactors,
        ((if (p : ℤ) ∣ a then (p : ℝ) else 0) + 1)) / (m : ℝ) := by
      rw [Finset.prod_div_distrib, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hm]
    _ = (∑ q ∈ m.divisors, if (q : ℤ) ∣ a then (q : ℝ) else 0) / (m : ℝ) := by
      rw [prime_one_add_indicator_eq_sum_divisors hm a]
    _ = _ := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro q hq
      by_cases hqa : (q : ℤ) ∣ a
      · rw [if_pos hqa, if_pos hqa]
      · rw [if_neg hqa, if_neg hqa, zero_div]

theorem powerfulRowWeight_sum_box_le {m : ℕ} (hm : Squarefree m)
    {A : ℝ} (hA : 0 ≤ A) (s : Finset ℤ)
    (hs : ∀ a ∈ s, |(a : ℝ)| ≤ A) :
    (∑ a ∈ s, powerfulRowWeight m a) ≤
      (m.divisors.card : ℝ) * (2 * A / (m : ℝ) + 1) := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
  have hcount (q : ℕ) (hq : q ∈ m.divisors) :
      ((s.filter (fun a => (q : ℤ) ∣ a)).card : ℝ) ≤ 2 * A / (q : ℝ) + 1 :=
    integer_residue_box_card_le hA q (Nat.pos_of_mem_divisors hq) (0 : ZMod q)
      (s.filter (fun a => (q : ℤ) ∣ a))
      (fun a ha => hs a (Finset.mem_filter.mp ha).1)
      (fun a ha => (ZMod.intCast_zmod_eq_zero_iff_dvd a q).mpr (Finset.mem_filter.mp ha).2)
  have hpoint (q : ℕ) (hq : q ∈ m.divisors) :
      (q : ℝ) / (m : ℝ) * ((s.filter (fun a => (q : ℤ) ∣ a)).card : ℝ) ≤
        2 * A / (m : ℝ) + 1 := by
    have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hq)
    have hqm : (q : ℝ) ≤ m := by
      exact_mod_cast Nat.le_of_dvd hm0 (Nat.dvd_of_mem_divisors hq)
    calc
      _ ≤ (q : ℝ) / (m : ℝ) * (2 * A / (q : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (hcount q hq) (div_nonneg hqR.le hmR.le)
      _ = 2 * A / (m : ℝ) + (q : ℝ) / (m : ℝ) := by
        field_simp [hqR.ne', hmR.ne'] <;> ring
      _ ≤ _ := add_le_add le_rfl ((div_le_one hmR).mpr hqm)
  simp_rw [powerfulRowWeight_eq_divisor_sum hm]
  rw [Finset.sum_comm]
  calc
    _ = ∑ q ∈ m.divisors,
        (q : ℝ) / (m : ℝ) * ((s.filter (fun a => (q : ℤ) ∣ a)).card : ℝ) := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ ∑ q ∈ m.divisors, (2 * A / (m : ℝ) + 1) := Finset.sum_le_sum hpoint
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]

/-- The manuscript's row average, including the zero row and every A>0. -/
theorem powerfulRowWeight_normalized_sum_box_le {m : ℕ} (hm : Squarefree m)
    {A : ℝ} (hA : 0 < A) (s : Finset ℤ)
    (hs : ∀ a ∈ s, |(a : ℝ)| ≤ A) :
    (∑ a ∈ s, powerfulRowWeight m a) / A ≤
      2 * (m.divisors.card : ℝ) * (1 / (m : ℝ) + 1 / A) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm.ne_zero)
  apply (div_le_iff₀ hA).mpr
  calc
    _ ≤ (m.divisors.card : ℝ) * (2 * A / (m : ℝ) + 1) :=
      powerfulRowWeight_sum_box_le hm hA.le s hs
    _ ≤ (m.divisors.card : ℝ) * (2 * A / (m : ℝ) + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m.divisors.card)
    _ = _ := by field_simp [hA.ne', hmR.ne'] <;> ring

#print axioms powerfulRowWeight
#print axioms powerfulRowWeight_nonneg
#print axioms prime_indicator_product
#print axioms prime_one_add_indicator_eq_sum_divisors
#print axioms powerfulRowWeight_eq_divisor_sum
#print axioms powerfulRowWeight_sum_box_le
#print axioms powerfulRowWeight_normalized_sum_box_le

end EllipticFirstMoment
