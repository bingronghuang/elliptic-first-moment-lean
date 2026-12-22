import EllipticFirstMoment.PrincipalCharacterRelation
import EllipticFirstMoment.CubeConductorBound
import EllipticFirstMoment.GaussConductor
import Mathlib.Data.Nat.Squarefree

/-! # Actual modulus support forced by a principal Mellin character

The principal equation at `lcm(q,d)` first identifies the genuine
conductors of `χ³` and `ξ`. If `d | c`, `q | c k²`, and the Gauss sum
is nonzero, the proved cubic conductor bounds give `q | c rad(k)`.
Only `3 | c` is needed for the exceptional prime; the fixed period in
the manuscript satisfies it. No squarefreeness condition on the rest of
`c` is needed for this support statement.

Draft pending compilation. The output reciprocity-twisted conductor and
the weighted primitive-data fibers are separate subsequent connections.
-/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped BigOperators

/-- The equality holds for the actual conductors, even though the two
original characters have different displayed moduli. -/
theorem principal_mellin_cube_conductor_eq {q d : ℕ} [NeZero q] [NeZero d]
    (χ : DirichletCharacter ℂ q) (ξ : DirichletCharacter ℂ d)
    (hprincipal : (changeLevel (Nat.dvd_lcm_left q d) χ)⁻¹ ^ 3 *
      changeLevel (Nat.dvd_lcm_right q d) ξ = 1) :
    (χ ^ 3).conductor = ξ.conductor := by
  haveI : NeZero (q.lcm d) := ⟨Nat.lcm_ne_zero (NeZero.ne q) (NeZero.ne d)⟩
  have he : changeLevel (Nat.dvd_lcm_left q d) (χ ^ 3) =
      changeLevel (Nat.dvd_lcm_right q d) ξ := by
    rw [map_pow]
    exact cube_eq_of_inverse_cube_twist_eq_one _ _ hprincipal
  have hc := congrArg (fun ρ : DirichletCharacter ℂ (q.lcm d) => ρ.conductor) he
  simpa only [conductor_changeLevel] using hc

theorem principal_mellin_cube_conductor_dvd {q d : ℕ} [NeZero q] [NeZero d]
    (χ : DirichletCharacter ℂ q) (ξ : DirichletCharacter ℂ d)
    (hprincipal : (changeLevel (Nat.dvd_lcm_left q d) χ)⁻¹ ^ 3 *
      changeLevel (Nat.dvd_lcm_right q d) ξ = 1) :
    (χ ^ 3).conductor ∣ d := by
  rw [principal_mellin_cube_conductor_eq χ ξ hprincipal]
  exact ξ.conductor_dvd_level

theorem principal_mellin_cube_conductor_dvd_fixed_period
    {c q d : ℕ} (hc : 0 < c) [NeZero q] (hd : d ∣ c)
    (χ : DirichletCharacter ℂ q) (ξ : DirichletCharacter ℂ d)
    (hprincipal : (changeLevel (Nat.dvd_lcm_left q d) χ)⁻¹ ^ 3 *
      changeLevel (Nat.dvd_lcm_right q d) ξ = 1) :
    (χ ^ 3).conductor ∣ c := by
  haveI : NeZero d := ⟨ne_zero_of_dvd_ne_zero hc.ne' hd⟩
  exact (principal_mellin_cube_conductor_dvd χ ξ hprincipal).trans hd

/-- A nonzero Gauss sum and a cubic conductor supported on `c` force
the displayed modulus to divide `c rad(k)`. The assumption `3 | c`
absorbs the one possible extra exponent at three. -/
theorem gauss_nonzero_modulus_dvd_period_mul_radical
    {c k q : ℕ} (hc : 0 < c) (hk : 0 < k) [NeZero q]
    (hc3 : 3 ∣ c) (hq : q ∣ c * k ^ 2) (χ : DirichletCharacter ℂ q)
    (hτ : gaussSum χ ZMod.stdAddChar ≠ 0) (hχ3 : (χ ^ 3).conductor ∣ c) :
    q ∣ c * ∏ p ∈ k.primeFactors, p := by
  have hrad : (∏ p ∈ k.primeFactors, p) ≠ 0 := (Nat.squarefree_prod_primeFactors k).ne_zero
  have hcube := (Nat.factorization_le_iff_dvd (χ ^ 3).conductor_ne_zero hc.ne').mpr hχ3
  apply (Nat.factorization_le_iff_dvd (NeZero.ne q) (Nat.mul_ne_zero hc.ne' hrad)).mp
  intro p
  rw [Nat.factorization_mul hc.ne' hrad, Finsupp.add_apply]
  by_cases hp : p.Prime
  · by_cases hpk : p ∣ k
    · have hpRad : p ∣ ∏ r ∈ k.primeFactors, r :=
        Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp, hpk, hk.ne'⟩)
      have hradfac : 1 ≤ (∏ r ∈ k.primeFactors, r).factorization p :=
        (hp.dvd_iff_one_le_factorization hrad).mp hpRad
      have hbc := hcube p
      by_cases hhigh : 2 ≤ q.factorization p
      · have hχ := conductor_factorization_eq_of_gaussSum_ne_zero χ hτ p hp hhigh
        by_cases hp3 : p = 3
        · subst p
          have hcval : 1 ≤ c.factorization 3 :=
            (Nat.prime_three.dvd_iff_one_le_factorization hc.ne').mp hc3
          have hbound := conductor_factorization_three_le_cube χ
          omega
        · have hbound := conductor_factorization_le_cube_of_ne_three χ hp hp3
          omega
      · omega
    · have hqfac := (Nat.factorization_le_iff_dvd (NeZero.ne q)
        (Nat.mul_ne_zero hc.ne' (pow_ne_zero 2 hk.ne'))).mpr hq p
      rw [Nat.factorization_mul hc.ne' (pow_ne_zero 2 hk.ne'), Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.factorization_eq_zero_of_not_dvd hpk, mul_zero, add_zero] at hqfac
      omega
  · rw [Nat.factorization_eq_zero_of_not_prime q hp]
    exact Nat.zero_le _

/-- The actual principal-character application of the preceding support
theorem. The cubic conductor divisibility is proved from the displayed
principal condition rather than supplied as an additional hypothesis. -/
theorem principal_gauss_modulus_dvd_period_mul_radical
    {c k q d : ℕ} (hc : 0 < c) (hk : 0 < k) [NeZero q]
    (hc3 : 3 ∣ c) (hq : q ∣ c * k ^ 2) (hd : d ∣ c)
    (χ : DirichletCharacter ℂ q) (ξ : DirichletCharacter ℂ d)
    (hprincipal : (changeLevel (Nat.dvd_lcm_left q d) χ)⁻¹ ^ 3 *
      changeLevel (Nat.dvd_lcm_right q d) ξ = 1)
    (hτ : gaussSum χ ZMod.stdAddChar ≠ 0) :
    q ∣ c * ∏ p ∈ k.primeFactors, p :=
  gauss_nonzero_modulus_dvd_period_mul_radical hc hk hc3 hq χ hτ
    (principal_mellin_cube_conductor_dvd_fixed_period hc hd χ ξ hprincipal)

/-- The manuscript's fixed factor at three supplies the only exceptional
prime hypothesis needed for the displayed modulus support. -/
theorem principal_gauss_modulus_dvd_fixed_period_mul_radical
    {c c₁ k q d : ℕ} (hc : c = (2 ^ 7 * 3 ^ 7) * c₁)
    (hcpos : 0 < c) (hk : 0 < k) [NeZero q]
    (hq : q ∣ c * k ^ 2) (hd : d ∣ c)
    (χ : DirichletCharacter ℂ q) (ξ : DirichletCharacter ℂ d)
    (hprincipal : (changeLevel (Nat.dvd_lcm_left q d) χ)⁻¹ ^ 3 *
      changeLevel (Nat.dvd_lcm_right q d) ξ = 1)
    (hτ : gaussSum χ ZMod.stdAddChar ≠ 0) :
    q ∣ c * ∏ p ∈ k.primeFactors, p := by
  have hc3 : 3 ∣ c := by
    rw [hc]
    exact (show 3 ∣ (2 ^ 7 * 3 ^ 7 : ℕ) by norm_num).trans (Nat.dvd_mul_right _ _)
  exact principal_gauss_modulus_dvd_period_mul_radical hcpos hk hc3 hq hd χ ξ hprincipal hτ

#print axioms principal_mellin_cube_conductor_eq
#print axioms principal_mellin_cube_conductor_dvd_fixed_period
#print axioms gauss_nonzero_modulus_dvd_period_mul_radical
#print axioms principal_gauss_modulus_dvd_period_mul_radical
#print axioms principal_gauss_modulus_dvd_fixed_period_mul_radical

end EllipticFirstMoment
