import EllipticFirstMoment.PrincipalConductorSupport
import EllipticFirstMoment.ActualConductorFiber

/-! # Conductor support of the actual principal reciprocity twist

The reciprocity factor is controlled through its proved conductor bound
`cond(κ) | 8 rad(m)`. If `m | c k` and `16 | c`, this bound divides
`c rad(k)`. Combining it with the principal Gauss modulus support and
the character of period `c` proves the support of the actual denominator
twist. Draft pending compilation.
-/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped BigOperators

theorem radical_dvd_period_mul_radical_of_dvd_mul
    {c k m : ℕ} (hc : 0 < c) (hk : 0 < k) (hm : m ∣ c * k) :
    (∏ p ∈ m.primeFactors, p) ∣ c * ∏ p ∈ k.primeFactors, p := by
  have htarget : (c * ∏ p ∈ k.primeFactors, p) ≠ 0 :=
    Nat.mul_ne_zero hc.ne' (Nat.squarefree_prod_primeFactors k).ne_zero
  apply (Nat.prod_primeFactors_dvd_iff htarget).mpr
  intro p hpm
  obtain ⟨hp, hpm, _⟩ := Nat.mem_primeFactors.mp hpm
  apply Nat.mem_primeFactors.mpr
  refine ⟨hp, ?_, htarget⟩
  rcases hp.dvd_mul.mp (hpm.trans hm) with hpc | hpk
  · exact hpc.trans (Nat.dvd_mul_right _ _)
  · have hpRad : p ∣ ∏ r ∈ k.primeFactors, r :=
      Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp, hpk, hk.ne'⟩)
    exact hpRad.trans (Nat.dvd_mul_left _ _)

/-- Four powers of two in the period absorb the factor eight and the
possible additional factor two in `rad(m)`. -/
theorem eight_radical_dvd_period_mul_radical
    {c k m : ℕ} (hc : 0 < c) (hk : 0 < k) (hc16 : 16 ∣ c)
    (hm : m ∣ c * k) :
    (8 * ∏ p ∈ m.primeFactors, p) ∣ c * ∏ p ∈ k.primeFactors, p := by
  have hmsq := Nat.squarefree_prod_primeFactors m
  have hksq := Nat.squarefree_prod_primeFactors k
  have htarget : (c * ∏ p ∈ k.primeFactors, p) ≠ 0 :=
    Nat.mul_ne_zero hc.ne' hksq.ne_zero
  have hrad := radical_dvd_period_mul_radical_of_dvd_mul hc hk hm
  apply (Nat.factorization_prime_le_iff_dvd
    (Nat.mul_ne_zero (by decide : (8 : ℕ) ≠ 0) hmsq.ne_zero) htarget).mp
  intro p hp
  rw [Nat.factorization_mul (by decide : (8 : ℕ) ≠ 0) hmsq.ne_zero, Finsupp.add_apply]
  by_cases hp2 : p = 2
  · subst p
    have hcval : 4 ≤ c.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hc.ne').mp
        (show (2 : ℕ) ^ 4 ∣ c by simpa only [show (2 : ℕ) ^ 4 = 16 by decide] using hc16)
    have hperiod : c.factorization 2 ≤ (c * ∏ p ∈ k.primeFactors, p).factorization 2 :=
      (Nat.factorization_le_iff_dvd hc.ne' htarget).mpr (Nat.dvd_mul_right _ _) 2
    have hsmall := hmsq.natFactorization_le_one 2
    have h8 : (8 : ℕ).factorization 2 = 3 := by
      change ((2 : ℕ) ^ 3).factorization 2 = 3
      exact Nat.factorization_pow_self Nat.prime_two
    rw [h8]
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd (prime_not_dvd_eight hp hp2), zero_add]
    exact (Nat.factorization_le_iff_dvd hmsq.ne_zero htarget).mpr hrad p

/-- Combining the actual three character factors using their conductor
divisibilities. The displayed reciprocity modulus need not divide
`c rad(k)`. -/
theorem denominatorTwistedCharacter_conductor_dvd_period_mul_radical_of_modulus_support
    {c k q : ℕ} (hc : 0 < c) (hk : 0 < k) [NeZero q]
    (hc16 : 16 ∣ c) (hq : q ∣ c * k ^ 2) (χ : DirichletCharacter ℂ q)
    (hqsupport : q ∣ c * ∏ p ∈ k.primeFactors, p)
    (neg : Bool) (v m : ℕ) [NeZero m] (hm : 8 * m ∣ c * k ^ 2)
    (hmk : m ∣ c * k) (ψ : DirichletCharacter ℂ c) :
    (denominatorTwistedCharacter hq χ neg v m hm ψ).conductor ∣
      c * ∏ p ∈ k.primeFactors, p := by
  haveI : NeZero c := ⟨hc.ne'⟩
  haveI : NeZero k := ⟨hk.ne'⟩
  unfold denominatorTwistedCharacter
  apply (conductor_mul_dvd_lcm_conductor _ _).trans
  apply Nat.lcm_dvd
  · rw [conductor_changeLevel]
    exact χ.conductor_dvd_level.trans hqsupport
  · unfold fixedReciprocityTwist
    apply (conductor_mul_dvd_lcm_conductor _ _).trans
    apply Nat.lcm_dvd
    · rw [conductor_changeLevel]
      exact ψ.conductor_dvd_level.trans (Nat.dvd_mul_right _ _)
    · rw [conductor_changeLevel]
      exact (signedReciprocityCharacter_conductor_dvd neg v m).trans
        (eight_radical_dvd_period_mul_radical hc hk hc16 hmk)

theorem principal_denominatorTwistedCharacter_conductor_dvd_period_mul_radical_of_dvd
    {c k q d : ℕ} (hc : 0 < c) (hk : 0 < k) [NeZero q]
    (hc16 : 16 ∣ c) (hc3 : 3 ∣ c) (hq : q ∣ c * k ^ 2) (hd : d ∣ c)
    (χ : DirichletCharacter ℂ q) (ξ : DirichletCharacter ℂ d)
    (hprincipal : (changeLevel (Nat.dvd_lcm_left q d) χ)⁻¹ ^ 3 *
      changeLevel (Nat.dvd_lcm_right q d) ξ = 1)
    (hτ : gaussSum χ ZMod.stdAddChar ≠ 0)
    (neg : Bool) (v m : ℕ) [NeZero m] (hm : 8 * m ∣ c * k ^ 2)
    (hmk : m ∣ c * k) (ψ : DirichletCharacter ℂ c) :
    (denominatorTwistedCharacter hq χ neg v m hm ψ).conductor ∣
      c * ∏ p ∈ k.primeFactors, p :=
  denominatorTwistedCharacter_conductor_dvd_period_mul_radical_of_modulus_support
    hc hk hc16 hq χ
    (principal_gauss_modulus_dvd_period_mul_radical hc hk hc3 hq hd χ ξ hprincipal hτ)
    neg v m hm hmk ψ

/-- The application with the actual decomposition `2^v m = c k`. -/
theorem principal_denominatorTwistedCharacter_conductor_dvd_period_mul_radical
    {c k q d : ℕ} (hc : 0 < c) (hk : 0 < k) [NeZero q]
    (hc16 : 16 ∣ c) (hc3 : 3 ∣ c) (hq : q ∣ c * k ^ 2) (hd : d ∣ c)
    (χ : DirichletCharacter ℂ q) (ξ : DirichletCharacter ℂ d)
    (hprincipal : (changeLevel (Nat.dvd_lcm_left q d) χ)⁻¹ ^ 3 *
      changeLevel (Nat.dvd_lcm_right q d) ξ = 1)
    (hτ : gaussSum χ ZMod.stdAddChar ≠ 0)
    (neg : Bool) (v m : ℕ) [NeZero m] (hm : 8 * m ∣ c * k ^ 2)
    (hmk : 2 ^ v * m = c * k) (ψ : DirichletCharacter ℂ c) :
    (denominatorTwistedCharacter hq χ neg v m hm ψ).conductor ∣
      c * ∏ p ∈ k.primeFactors, p := by
  apply principal_denominatorTwistedCharacter_conductor_dvd_period_mul_radical_of_dvd
    hc hk hc16 hc3 hq hd χ ξ hprincipal hτ neg v m hm _ ψ
  rw [← hmk]
  exact Nat.dvd_mul_left m (2 ^ v)

/-- The manuscript's fixed powers of two and three supply all small
prime hypotheses; no squarefreeness assumption on `c₁` is required. -/
theorem principal_denominatorTwistedCharacter_conductor_dvd_fixed_period_mul_radical
    {c c₁ k q d : ℕ} (hc : c = (2 ^ 7 * 3 ^ 7) * c₁)
    (hcpos : 0 < c) (hk : 0 < k) [NeZero q]
    (hq : q ∣ c * k ^ 2) (hd : d ∣ c)
    (χ : DirichletCharacter ℂ q) (ξ : DirichletCharacter ℂ d)
    (hprincipal : (changeLevel (Nat.dvd_lcm_left q d) χ)⁻¹ ^ 3 *
      changeLevel (Nat.dvd_lcm_right q d) ξ = 1)
    (hτ : gaussSum χ ZMod.stdAddChar ≠ 0)
    (neg : Bool) (v m : ℕ) [NeZero m] (hm : 8 * m ∣ c * k ^ 2)
    (hmk : 2 ^ v * m = c * k) (ψ : DirichletCharacter ℂ c) :
    (denominatorTwistedCharacter hq χ neg v m hm ψ).conductor ∣
      c * ∏ p ∈ k.primeFactors, p := by
  have hc16 : 16 ∣ c := by
    rw [hc]
    exact (show 16 ∣ (2 ^ 7 * 3 ^ 7 : ℕ) by norm_num).trans (Nat.dvd_mul_right _ _)
  have hc3 : 3 ∣ c := by
    rw [hc]
    exact (show 3 ∣ (2 ^ 7 * 3 ^ 7 : ℕ) by norm_num).trans (Nat.dvd_mul_right _ _)
  exact principal_denominatorTwistedCharacter_conductor_dvd_period_mul_radical
    hcpos hk hc16 hc3 hq hd χ ξ hprincipal hτ neg v m hm hmk ψ

#print axioms radical_dvd_period_mul_radical_of_dvd_mul
#print axioms eight_radical_dvd_period_mul_radical
#print axioms denominatorTwistedCharacter_conductor_dvd_period_mul_radical_of_modulus_support
#print axioms principal_denominatorTwistedCharacter_conductor_dvd_period_mul_radical_of_dvd
#print axioms principal_denominatorTwistedCharacter_conductor_dvd_period_mul_radical
#print axioms principal_denominatorTwistedCharacter_conductor_dvd_fixed_period_mul_radical

end EllipticFirstMoment
