import EllipticFirstMoment.SmallPrimeEulerAnalytic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

set_option autoImplicit false

/-! # The actual twisting character at 2 and 3

For the paper's primes `d = 1 mod 24`, the supplementary law and quadratic
reciprocity give character value one at both exceptional primes. The
conclusion is then applied to the actual selected-model local coefficients.
No additional character-value premise or local Euler identity is assumed.
Draft pending coordinated build.
-/

namespace EllipticFirstMoment

theorem mod_twenty_four_residues {d : ℕ} (hd : d % 24 = 1) :
    d % 2 = 1 ∧ d % 3 = 1 ∧ d % 4 = 1 ∧ d % 8 = 1 := by
  have h2 : d % 2 = 1 := by
    simpa [hd] using
      (Nat.mod_mod_of_dvd d (by decide : 2 ∣ 24)).symm
  have h3 : d % 3 = 1 := by
    simpa [hd] using
      (Nat.mod_mod_of_dvd d (by decide : 3 ∣ 24)).symm
  have h4 : d % 4 = 1 := by
    simpa [hd] using
      (Nat.mod_mod_of_dvd d (by decide : 4 ∣ 24)).symm
  have h8 : d % 8 = 1 := by
    simpa [hd] using
      (Nat.mod_mod_of_dvd d (by decide : 8 ∣ 24)).symm
  exact ⟨h2, h3, h4, h8⟩

theorem prime_twist_quadraticChar_two {d : ℕ} [Fact d.Prime]
    (hd : d % 24 = 1) : quadraticChar (ZMod d) 2 = 1 := by
  obtain ⟨h2, _, _, h8⟩ := mod_twenty_four_residues hd
  have hd2 : d ≠ 2 := by omega
  have hleg : legendreSym d 2 = 1 := by
    rw [legendreSym.at_two hd2, ZMod.χ₈_nat_eq_if_mod_eight]
    norm_num [h2, h8]
  simpa only [legendreSym, Int.cast_ofNat] using hleg

theorem prime_twist_quadraticChar_three {d : ℕ} [Fact d.Prime]
    (hd : d % 24 = 1) : quadraticChar (ZMod d) 3 = 1 := by
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨_, h3, h4, _⟩ := mod_twenty_four_residues hd
  have hdcast : (d : ZMod 3) = 1 := by
    apply (ZMod.natCast_eq_natCast_iff' d 1 3).mpr
    simpa using h3
  have hsmall : legendreSym 3 (d : ℤ) = 1 := by
    simp only [legendreSym, Int.cast_natCast, hdcast, map_one]
  have hrec := legendreSym.quadratic_reciprocity_one_mod_four
    (p := d) (q := 3) h4 (by decide)
  have hleg : legendreSym d 3 = 1 := by
    simpa only [Nat.cast_ofNat] using (hrec.symm.trans hsmall)
  simpa only [legendreSym, Int.cast_ofNat] using hleg

theorem prime_twist_quadraticChar_small {d p : ℕ} [Fact d.Prime]
    (hd : d % 24 = 1) (hp : p = 2 ∨ p = 3) :
    quadraticChar (ZMod d) (p : ZMod d) = 1 := by
  rcases hp with rfl | rfl
  · exact prime_twist_quadraticChar_two hd
  · exact prime_twist_quadraticChar_three hd

namespace SmallPrime

theorem extended_local_euler_twist_eq {d p : ℕ} [Fact d.Prime] [NeZero p]
    (hd : d % 24 = 1) (hp : p = 2 ∨ p = 3) (a b : ℤ) :
    (∑' n : ℕ, ((extendedLocalCoefficient p a b n : ℝ) / (Real.sqrt p) ^ n) *
      (quadraticChar (ZMod d) (p : ZMod d) : ℝ) ^ n *
        (1 / Real.sqrt (p : ℝ)) ^ n) =
      ∑' n : ℕ, ((extendedLocalCoefficient p a b n : ℝ) / (Real.sqrt p) ^ n) *
        (1 / Real.sqrt (p : ℝ)) ^ n := by
  simp only [prime_twist_quadraticChar_small hd hp, Int.cast_one, one_pow, mul_one]

theorem extended_local_euler_twist_positive {d p : ℕ} [Fact d.Prime] [NeZero p]
    (hd : d % 24 = 1) (hp : p = 2 ∨ p = 3) (a b : ℤ) :
    Summable (fun n : ℕ => ((extendedLocalCoefficient p a b n : ℝ) / (Real.sqrt p) ^ n) *
      (quadraticChar (ZMod d) (p : ZMod d) : ℝ) ^ n *
        (1 / Real.sqrt (p : ℝ)) ^ n) ∧
      0 < (∑' n : ℕ, ((extendedLocalCoefficient p a b n : ℝ) / (Real.sqrt p) ^ n) *
        (quadraticChar (ZMod d) (p : ZMod d) : ℝ) ^ n *
          (1 / Real.sqrt (p : ℝ)) ^ n) := by
  simpa only [prime_twist_quadraticChar_small hd hp, Int.cast_one, one_pow, mul_one] using
    extended_local_euler_positive hp a b

end SmallPrime

#print axioms mod_twenty_four_residues
#print axioms prime_twist_quadraticChar_two
#print axioms prime_twist_quadraticChar_three
#print axioms prime_twist_quadraticChar_small
#print axioms SmallPrime.extended_local_euler_twist_eq
#print axioms SmallPrime.extended_local_euler_twist_positive

end EllipticFirstMoment
