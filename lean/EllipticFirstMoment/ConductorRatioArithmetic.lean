import EllipticFirstMoment.TwistSmallPrimes
import EllipticFirstMoment.CommonCharacterCoefficients

/-! # From actual local conductors to the denominator-ratio arithmetic -/

namespace EllipticFirstMoment

open DirichletCharacter

theorem twisted_conductor_difference_le {q Q : ℕ} [NeZero q] [NeZero Q]
    (hq : q ∣ Q) (χ : DirichletCharacter ℂ q)
    (hτ : gaussSum χ ZMod.stdAddChar ≠ 0) (ψ : DirichletCharacter ℂ Q)
    (p B : ℕ) (hp : p.Prime) (hB : 1 ≤ B) (hψ : ψ.conductor.factorization p ≤ B) :
    (changeLevel hq χ * ψ).conductor.factorization p - q.factorization p ≤ B ∧
      q.factorization p - (changeLevel hq χ * ψ).conductor.factorization p ≤ B := by
  by_cases he : B < q.factorization p
  · have hq2 : 2 ≤ q.factorization p := by omega
    have hχ := conductor_factorization_eq_of_gaussSum_ne_zero χ hτ p hp hq2
    have hlt : ψ.conductor.factorization p < (changeLevel hq χ).conductor.factorization p := by
      rw [conductor_changeLevel, hχ]
      omega
    have ht := conductor_twist_factorization_eq_of_lt (changeLevel hq χ) ψ p hlt
    rw [conductor_changeLevel, hχ] at ht
    rw [ht, Nat.sub_self]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · have hχ := (Nat.factorization_le_iff_dvd χ.conductor_ne_zero (NeZero.ne q)).mpr
      χ.conductor_dvd_level
    have hχp := hχ p
    have ht := conductor_twist_factorization_le (changeLevel hq χ) ψ p
    rw [conductor_changeLevel] at ht
    omega

theorem twisted_conductor_exponent_outside_cg {q : ℕ} [NeZero q]
    (c g k : ℕ) [NeZero c] [NeZero g] [NeZero k]
    (hprod : q * g = c * k ^ 2) (hq : q ∣ c * k ^ 2)
    (χ : DirichletCharacter ℂ q) (hτ : gaussSum χ ZMod.stdAddChar ≠ 0)
    (ψ : DirichletCharacter ℂ (c * k ^ 2))
    (p : ℕ) (hp : p.Prime) (hpcg : ¬ p ∣ c * g)
    (hψ : ψ.conductor.factorization p ≤ 1) :
    (changeLevel hq χ * ψ).conductor.factorization p = q.factorization p := by
  have hpc : ¬ p ∣ c := fun h => hpcg (dvd_mul_of_dvd_left h g)
  have hpg : ¬ p ∣ g := fun h => hpcg (dvd_mul_of_dvd_right h c)
  have he := congrArg (fun v : ℕ => v.factorization p) hprod
  simp only [Nat.factorization_mul (NeZero.ne q) (NeZero.ne g),
    Nat.factorization_mul (NeZero.ne c) (pow_ne_zero 2 (NeZero.ne k)),
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_eq_zero_of_not_dvd hpc,
    Nat.factorization_eq_zero_of_not_dvd hpg, add_zero, zero_add] at he
  by_cases hhigh : 2 ≤ q.factorization p
  · have hχ := conductor_factorization_eq_of_gaussSum_ne_zero χ hτ p hp hhigh
    have hlt : ψ.conductor.factorization p < (changeLevel hq χ).conductor.factorization p := by
      rw [conductor_changeLevel, hχ]
      omega
    simpa only [conductor_changeLevel, hχ] using
      conductor_twist_factorization_eq_of_lt (changeLevel hq χ) ψ p hlt
  · have hzero : q.factorization p = 0 := by omega
    have hkzero : k.factorization p = 0 := by omega
    have hQzero : (c * k ^ 2).factorization p = 0 := by
      rw [Nat.factorization_mul (NeZero.ne c) (pow_ne_zero 2 (NeZero.ne k)),
        Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hpc,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hkzero]
    have hle := (Nat.factorization_le_iff_dvd (changeLevel hq χ * ψ).conductor_ne_zero
      (NeZero.ne (c * k ^ 2))).mpr (changeLevel hq χ * ψ).conductor_dvd_level
    have hlep := hle p
    omega

/-- Arithmetic conversion from the two valuation differences to divisibility
of the reduced numerator and denominator. -/
theorem reduced_ratio_divisors {f q M : ℕ} (hf : f ≠ 0) (hq : q ≠ 0) (hM : M ≠ 0)
    (hbound : ∀ p : ℕ, f.factorization p - q.factorization p ≤ M.factorization p ∧
      q.factorization p - f.factorization p ≤ M.factorization p) :
    f / f.gcd q ∣ M ∧ q / f.gcd q ∣ M := by
  have hg : f.gcd q ≠ 0 := Nat.gcd_ne_zero_left hf
  have hfa : f / f.gcd q ≠ 0 :=
    (Nat.div_pos (Nat.gcd_le_left q (Nat.pos_of_ne_zero hf)) (Nat.pos_of_ne_zero hg)).ne'
  have hqb : q / f.gcd q ≠ 0 :=
    (Nat.div_pos (Nat.gcd_le_right f (Nat.pos_of_ne_zero hq)) (Nat.pos_of_ne_zero hg)).ne'
  constructor
  · apply (Nat.factorization_le_iff_dvd hfa hM).mp
    intro p
    have he := (hbound p).1
    rw [Nat.factorization_div (Nat.gcd_dvd_left f q), Finsupp.tsub_apply,
      Nat.factorization_gcd hf hq, Finsupp.inf_apply]
    omega
  · apply (Nat.factorization_le_iff_dvd hqb hM).mp
    intro p
    have he := (hbound p).2
    rw [Nat.factorization_div (Nat.gcd_dvd_right f q), Finsupp.tsub_apply,
      Nat.factorization_gcd hf hq, Finsupp.inf_apply]
    omega

#print axioms twisted_conductor_exponent_outside_cg
#print axioms reduced_ratio_divisors

end EllipticFirstMoment
