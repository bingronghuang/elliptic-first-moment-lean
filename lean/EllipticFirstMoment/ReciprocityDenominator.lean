import EllipticFirstMoment.ReciprocityConductor

/-! # Instantiating the reciprocity character at the actual denominator data -/

namespace EllipticFirstMoment

theorem odd_part_decomposition (c k : ℕ) [NeZero c] [NeZero k] :
    ∃ v m : ℕ, Odd m ∧ m ≠ 0 ∧ c * k = 2 ^ v * m := by
  obtain ⟨v, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.mul_ne_zero (NeZero.ne c) (NeZero.ne k)) 2 (by decide)
  have hodd : Odd m := Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp hm)
  have hn : m ≠ 0 := by intro hn; subst m; exact hm (dvd_zero 2)
  exact ⟨v, m, hodd, hn, he⟩

theorem reciprocity_modulus_dvd_denominator (c k v m : ℕ)
    (h8 : 8 ∣ c) (hm : Odd m) (he : c * k = 2 ^ v * m) :
    8 * m ∣ c * k ^ 2 := by
  have hmck : m ∣ c * k := by rw [he]; exact Nat.dvd_mul_left _ _
  have hmQ : m ∣ c * k ^ 2 := by
    have ht := dvd_mul_of_dvd_left hmck k
    simpa only [pow_two, mul_assoc] using ht
  have h8Q : 8 ∣ c * k ^ 2 := dvd_mul_of_dvd_left h8 _
  have hcop : (8 : ℕ).Coprime m := by
    simpa only [show (8 : ℕ) = 2 ^ 3 by decide] using hm.coprime_two_left.pow_left 3
  exact hcop.mul_dvd_of_dvd_of_dvd h8Q hmQ

theorem coprime_reciprocity_modulus (c k v m r : ℕ)
    (he : c * k = 2 ^ v * m) (hr : Odd r) (hc : r.Coprime (c * k)) :
    r.Coprime (8 * m) := by
  have h8 : r.Coprime 8 := by
    simpa only [show (8 : ℕ) = 2 ^ 3 by decide] using hr.coprime_two_right.pow_right 3
  have hmck : m ∣ c * k := by rw [he]; exact Nat.dvd_mul_left _ _
  exact h8.mul_right (hc.of_dvd_right hmck)

/-- The Jacobi factor in the original r-sum equals the constructed actual
Dirichlet character after reciprocity, with `ck=2^v*m`. -/
theorem jacobi_factor_eq_reciprocityCharacter (c k v m r : ℕ)
    [NeZero m] [NeZero r] (hm : Odd m) (hr : Odd r)
    (he : c * k = 2 ^ v * m) (hc : r.Coprime (c * k)) :
    jacobiChar r ((c * k : ℕ) : ZMod r) =
      reciprocityCharacter v m (r : ZMod (8 * m)) := by
  have hcop := coprime_reciprocity_modulus c k v m r he hr hc
  rw [reciprocityCharacter_apply v m r hm hr hcop]
  rw [show ((c * k : ℕ) : ZMod r) = (((c * k : ℕ) : ℤ) : ZMod r) by simp,
    jacobiChar_intCast, he]

theorem negative_jacobi_factor_eq_reciprocityCharacter (c k v m r : ℕ)
    [NeZero m] [NeZero r] (hm : Odd m) (hr : Odd r)
    (he : c * k = 2 ^ v * m) (hc : r.Coprime (c * k)) :
    jacobiChar r (-((c * k : ℕ) : ZMod r)) =
      negativeReciprocityCharacter v m (r : ZMod (8 * m)) := by
  have hcop := coprime_reciprocity_modulus c k v m r he hr hc
  rw [negativeReciprocityCharacter_apply v m r hm hr hcop]
  rw [show -((c * k : ℕ) : ZMod r) = ((-((c * k : ℕ) : ℤ) : ℤ) : ZMod r) by simp,
    jacobiChar_intCast, he]

#print axioms reciprocity_modulus_dvd_denominator
#print axioms jacobi_factor_eq_reciprocityCharacter
#print axioms negative_jacobi_factor_eq_reciprocityCharacter

end EllipticFirstMoment
