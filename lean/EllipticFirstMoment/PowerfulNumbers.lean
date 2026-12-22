import EllipticFirstMoment.DivisorGrowth
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Actual powerful integers and the square times cube parametrization.
The weighted convergence results are used for the powerful-index sums;
no counting or Euler-product estimate is an input. -/

namespace EllipticFirstMoment

open Finset

def Powerful (n : ℕ) : Prop :=
  0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n

theorem Powerful.factorization_ge_two {n p : ℕ} (hn : Powerful n)
    (hp : p.Prime) (hpn : p ∣ n) : 2 ≤ n.factorization p := by
  have h := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp.ne_zero) hn.1.ne').mpr
    (hn.2 p hp hpn) p
  simpa only [hp.factorization_pow, Finsupp.single_eq_same] using h

theorem Powerful.exists_sq_mul_cube {n : ℕ} (hn : Powerful n) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Squarefree b ∧ a ^ 2 * b ^ 3 = n := by
  obtain ⟨b, d, hb, hd, heq, hsf⟩ := Nat.sq_mul_squarefree_of_pos hn.1
  have hbd : b ∣ d := by
    apply (Nat.factorization_le_iff_dvd hb.ne' hd.ne').mp
    intro p
    by_cases hp : p.Prime
    · by_cases hpb : p ∣ b
      · have hbp : b.factorization p = 1 :=
          Nat.factorization_eq_one_of_squarefree hsf hp hpb
        have hpn : p ∣ n := heq ▸ dvd_mul_of_dvd_right hpb (d ^ 2)
        have htwo := hn.factorization_ge_two hp hpn
        rw [← heq, Nat.factorization_mul (pow_ne_zero _ hd.ne') hb.ne',
          Nat.factorization_pow] at htwo
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hbp] at htwo
        rw [hbp]
        omega
      · simp only [Nat.factorization_eq_zero_of_not_dvd hpb, zero_le]
    · simp only [Nat.factorization_eq_zero_of_not_prime _ hp, zero_le]
  obtain ⟨a, ha⟩ := hbd
  have hapos : 0 < a := by
    by_contra h
    have hz : a = 0 := by omega
    simp [hz] at ha
    omega
  refine ⟨a, b, hapos, hb, hsf, ?_⟩
  rw [← heq, ha]
  ring

theorem powerful_sq_mul_cube {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Powerful (a ^ 2 * b ^ 3) := by
  refine ⟨by positivity, ?_⟩
  intro p hp h
  rcases hp.dvd_mul.mp h with h | h
  · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2) _
  · exact dvd_mul_of_dvd_right
      ((pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2).trans (pow_dvd_pow b (by decide : 2 ≤ 3))) _

theorem radical_sq_mul_cube_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (∏ p ∈ (a ^ 2 * b ^ 3).primeFactors, p) ≤ a * b := by
  apply Nat.le_of_dvd (by positivity)
  apply (Nat.prod_primeFactors_dvd_iff (mul_ne_zero ha.ne' hb.ne')).mpr
  rw [Nat.primeFactors_mul (pow_ne_zero _ ha.ne') (pow_ne_zero _ hb.ne'),
    Nat.primeFactors_pow a (by decide : 2 ≠ 0),
    Nat.primeFactors_pow b (by decide : 3 ≠ 0),
    Nat.primeFactors_mul ha.ne' hb.ne']

noncomputable def powerfulParameters (n : {n : ℕ // Powerful n}) : ℕ × ℕ :=
  let a := Classical.choose n.property.exists_sq_mul_cube
  let b := Classical.choose (Classical.choose_spec n.property.exists_sq_mul_cube)
  (a, b)

theorem powerfulParameters_spec (n : {n : ℕ // Powerful n}) :
    0 < (powerfulParameters n).1 ∧ 0 < (powerfulParameters n).2 ∧
      Squarefree (powerfulParameters n).2 ∧
      (powerfulParameters n).1 ^ 2 * (powerfulParameters n).2 ^ 3 = n.val :=
  Classical.choose_spec (Classical.choose_spec n.property.exists_sq_mul_cube)

theorem powerfulParameters_injective : Function.Injective powerfulParameters := by
  intro n m h
  apply Subtype.ext
  rw [← (powerfulParameters_spec n).2.2.2, ← (powerfulParameters_spec m).2.2.2, h]

end EllipticFirstMoment
