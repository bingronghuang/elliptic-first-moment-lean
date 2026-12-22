import EllipticFirstMoment.ConductorRatioArithmetic

/-!
# The conductor-ratio assertion for the explicit denominator twist

The result uses actual characters and proves the ratio bounds. Its hypotheses
are the denominator identity, squarefreeness of the extra odd-prime period,
and nonvanishing of the original Gauss sum.
-/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped BigOperators

noncomputable def denominatorTwistedCharacter {q c k : ℕ}
    (hq : q ∣ c * k ^ 2) (χ : DirichletCharacter ℂ q)
    (neg : Bool) (v m : ℕ) [NeZero m] (hm : 8 * m ∣ c * k ^ 2)
    (ξ : DirichletCharacter ℂ c) : DirichletCharacter ℂ (c * k ^ 2) :=
  changeLevel hq χ * fixedReciprocityTwist (Nat.dvd_mul_right c (k ^ 2)) neg v m hm ξ

theorem prime_gt_three_outside_cg {p c c₁ g : ℕ}
    (hp : p.Prime) (hc : c = (2 ^ 7 * 3 ^ 7) * c₁) (hpcg : ¬ p ∣ c * g) : 3 < p := by
  have h6c : 6 ∣ c := by
    rw [hc]
    exact dvd_mul_of_dvd_left (by decide : (6 : ℕ) ∣ 2 ^ 7 * 3 ^ 7) c₁
  have h6 : ¬ p ∣ 6 := fun he => hpcg (he.trans (h6c.trans (Nat.dvd_mul_right c g)))
  by_contra he
  have hp2 := hp.two_le
  have hp23 : p = 2 ∨ p = 3 := by omega
  rcases hp23 with rfl | rfl <;> norm_num at h6

theorem actual_twisted_conductor_outside_cg
    {q c c₁ g k : ℕ} [NeZero q] [NeZero c] [NeZero g] [NeZero k]
    (hc : c = (2 ^ 7 * 3 ^ 7) * c₁) (hs : Squarefree c₁)
    (hprod : q * g = c * k ^ 2) (hq : q ∣ c * k ^ 2)
    (χ : DirichletCharacter ℂ q) (hτ : gaussSum χ ZMod.stdAddChar ≠ 0)
    (neg : Bool) (v m : ℕ) [NeZero m] (hm : 8 * m ∣ c * k ^ 2)
    (ξ : DirichletCharacter ℂ c) (p : ℕ) (hp : p.Prime) (hpcg : ¬ p ∣ c * g) :
    (denominatorTwistedCharacter hq χ neg v m hm ξ).conductor.factorization p =
      q.factorization p := by
  have hp3 := prime_gt_three_outside_cg hp hc hpcg
  apply twisted_conductor_exponent_outside_cg c g k hprod hq χ hτ _ p hp hpcg
  subst c
  exact fixedReciprocityTwist_conductor_exponent_le_one c₁ hs _ neg v m hm ξ p hp hp3

theorem small_conductor_constant_factorization (p : ℕ) (hp : p = 2 ∨ p = 3) :
    (2 ^ 8 * 3 ^ 8 : ℕ).factorization p = 8 := by
  rw [Nat.factorization_mul (by decide : (2 : ℕ) ^ 8 ≠ 0)
    (by decide : (3 : ℕ) ^ 8 ≠ 0), Finsupp.add_apply,
    Nat.factorization_pow, Nat.factorization_pow,
    Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
    Nat.prime_two.factorization, Nat.prime_three.factorization,
    Finsupp.single_apply, Finsupp.single_apply]
  rcases hp with rfl | rfl <;> norm_num

/-- The proved ratio form of `lf:conductor-fiber` for the explicit fixed
period and signed reciprocity twist. `C₀=2^8*3^8` is a harmless fixed choice.
No conductor-ratio condition is assumed. -/
theorem actual_conductor_fiber_ratio
    {q c c₁ g k : ℕ} [NeZero q] [NeZero c] [NeZero g] [NeZero k]
    (hc : c = (2 ^ 7 * 3 ^ 7) * c₁) (hs : Squarefree c₁)
    (hprod : q * g = c * k ^ 2) (hq : q ∣ c * k ^ 2)
    (χ : DirichletCharacter ℂ q) (hτ : gaussSum χ ZMod.stdAddChar ≠ 0)
    (neg : Bool) (v m : ℕ) [NeZero m] (hm : 8 * m ∣ c * k ^ 2)
    (ξ : DirichletCharacter ℂ c) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      a ∣ (2 ^ 8 * 3 ^ 8) * ∏ p ∈ (c * g).primeFactors, p ∧
      b ∣ (2 ^ 8 * 3 ^ 8) * ∏ p ∈ (c * g).primeFactors, p ∧
      (denominatorTwistedCharacter hq χ neg v m hm ξ).conductor * b = q * a := by
  let ψ := fixedReciprocityTwist (Nat.dvd_mul_right c (k ^ 2)) neg v m hm ξ
  let f := (denominatorTwistedCharacter hq χ neg v m hm ξ).conductor
  let M := (2 ^ 8 * 3 ^ 8) * ∏ p ∈ (c * g).primeFactors, p
  have hf : f ≠ 0 := (denominatorTwistedCharacter hq χ neg v m hm ξ).conductor_ne_zero
  have hC : (2 ^ 8 * 3 ^ 8 : ℕ) ≠ 0 := by decide
  have hrad : (∏ p ∈ (c * g).primeFactors, p) ≠ 0 :=
    (Nat.squarefree_prod_primeFactors (c * g)).ne_zero
  have hM : M ≠ 0 := Nat.mul_ne_zero hC hrad
  have hψsmall (p : ℕ) (hp : p = 2 ∨ p = 3) : ψ.conductor.factorization p ≤ 8 := by
    subst c
    exact fixedReciprocityTwist_conductor_small_exponent c₁ hs _ neg v m hm ξ p hp
  have hψtame (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) : ψ.conductor.factorization p ≤ 1 := by
    subst c
    exact fixedReciprocityTwist_conductor_exponent_le_one c₁ hs _ neg v m hm ξ p hp hp3
  have hbound (p : ℕ) : f.factorization p - q.factorization p ≤ M.factorization p ∧
      q.factorization p - f.factorization p ≤ M.factorization p := by
    by_cases hp : p.Prime
    · by_cases hps : p = 2 ∨ p = 3
      · have hd := twisted_conductor_difference_le hq χ hτ ψ p 8 hp (by decide) (hψsmall p hps)
        have hle := (Nat.factorization_le_iff_dvd hC hM).mpr (Nat.dvd_mul_right _ _)
        have hlep := hle p
        rw [small_conductor_constant_factorization p hps] at hlep
        exact ⟨hd.1.trans hlep, hd.2.trans hlep⟩
      · have hp3 : 3 < p := by
          have hp2 := hp.two_le
          omega
        by_cases hpcg : p ∣ c * g
        · have hd := twisted_conductor_difference_le hq χ hτ ψ p 1 hp (by decide)
            (hψtame p hp hp3)
          have hpm : p ∈ (c * g).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hp, hpcg, Nat.mul_ne_zero (NeZero.ne c) (NeZero.ne g)⟩
          have hpd : p ∣ M := (Finset.dvd_prod_of_mem id hpm).trans (Nat.dvd_mul_left _ _)
          have hpos := hp.factorization_pos_of_dvd hM hpd
          exact ⟨hd.1.trans hpos, hd.2.trans hpos⟩
        · have he := actual_twisted_conductor_outside_cg hc hs hprod hq χ hτ neg v m hm ξ p hp hpcg
          change f.factorization p = q.factorization p at he
          rw [he, Nat.sub_self]
          exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    · simp only [Nat.factorization_eq_zero_of_not_prime f hp,
        Nat.factorization_eq_zero_of_not_prime q hp, Nat.sub_self, Nat.zero_le, and_self]
  have hd := reduced_ratio_divisors hf (NeZero.ne q) hM hbound
  have hg : f.gcd q ≠ 0 := Nat.gcd_ne_zero_left hf
  have ha : 0 < f / f.gcd q :=
    Nat.div_pos (Nat.gcd_le_left q (Nat.pos_of_ne_zero hf)) (Nat.pos_of_ne_zero hg)
  have hb : 0 < q / f.gcd q :=
    Nat.div_pos (Nat.gcd_le_right f (Nat.pos_of_ne_zero (NeZero.ne q))) (Nat.pos_of_ne_zero hg)
  refine ⟨f / f.gcd q, q / f.gcd q, ha, hb, hd.1, hd.2, ?_⟩
  change f * (q / f.gcd q) = q * (f / f.gcd q)
  calc
    _ = ((f / f.gcd q) * f.gcd q) * (q / f.gcd q) := by
      rw [Nat.div_mul_cancel (Nat.gcd_dvd_left f q)]
    _ = ((q / f.gcd q) * f.gcd q) * (f / f.gcd q) := by ring
    _ = _ := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right f q)]

#print axioms actual_conductor_fiber_ratio

end EllipticFirstMoment
