import EllipticFirstMoment.SmallPrimePadicIntegralChange
import EllipticFirstMoment.Family
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Algebra.Prime.Lemmas

set_option autoImplicit false

/-! Primitive short equations are actual minimal equations at p > 3.
An improving integral coordinate change forces p^4 | 48*a and
p^6 | 864*b. The factors 48 and 864 are units away from 2 and 3,
so primitivity rules out the change. No minimality input is assumed.
This new module is a draft awaiting compilation. -/

namespace EllipticFirstMoment.HighPrime

open WeierstrassCurve SmallPrime

theorem prime_not_dvd_48 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    ¬ (p : ℤ) ∣ 48 := by
  intro h
  have h' : p ∣ 2 ^ 4 * 3 := by norm_num; exact_mod_cast h
  rcases hp.dvd_mul.mp h' with h2 | h3
  · have hle := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h2)
    omega
  · have hle := Nat.le_of_dvd (by decide : 0 < 3) h3
    omega

theorem prime_not_dvd_864 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    ¬ (p : ℤ) ∣ 864 := by
  intro h
  have h' : p ∣ 2 ^ 5 * 3 ^ 3 := by norm_num; exact_mod_cast h
  rcases hp.dvd_mul.mp h' with h2 | h3
  · have hle := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h2)
    omega
  · have hle := Nat.le_of_dvd (by decide : 0 < 3) (hp.dvd_of_dvd_pow h3)
    omega

/-- Unlike the small-prime case, even one integral division contradicts
short-model primitivity. -/
theorem not_integralScaledInvariants_one {p : ℕ} (hp : p.Prime)
    (hp3 : 3 < p) {a b : ℤ} (hprim : PrimitiveAt p a b) :
    ¬ IntegralScaledInvariants p a b 1 := by
  intro hi
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  apply hprim
  constructor
  · exact hpZ.pow_dvd_of_dvd_mul_left 4 (prime_not_dvd_48 hp hp3)
      (by simpa only [mul_one] using hi.1)
  · exact hpZ.pow_dvd_of_dvd_mul_left 6 (prime_not_dvd_864 hp hp3)
      (by simpa only [mul_one] using hi.2)

theorem padicShortCurve_minimal_of_primitive {p : ℕ} [Fact p.Prime]
    (hp3 : 3 < p) (a b : ℤ) (hprim : PrimitiveAt p a b) :
    WeierstrassCurve.IsMinimal ℤ_[p] (padicShortCurve (p := p) a b) := by
  by_contra hmin
  obtain ⟨C, hC, hv⟩ := exists_small_scaling_of_not_isMinimal
    (R := ℤ_[p]) (padicShortCurve (p := p) a b) hmin
  letI : WeierstrassCurve.IsIntegral ℤ_[p]
      (C • padicShortCurve (p := p) a b) := hC
  obtain ⟨u, hu, hpu⟩ := exists_padic_scaling_of_valuation_lt_one C hv
  exact not_integralScaledInvariants_one Fact.out hp3 hprim
    (integralScaledInvariants_of_padic_change a b C hu
      (e := 1) (by simpa only [pow_one] using hpu))

/-- The statement applies directly to the paper's primitive model
predicate, rather than a separate unproved local-minimality field. -/
theorem primitive_shortModel_padic_minimal {p : ℕ} [Fact p.Prime]
    (hp3 : 3 < p) (E : ShortModel) (hE : E.Primitive) :
    WeierstrassCurve.IsMinimal ℤ_[p] (E.curve.baseChange ℚ_[p]) := by
  have heq : E.curve.baseChange ℚ_[p] = padicShortCurve (p := p) E.a E.b := by
    ext <;> simp [ShortModel.curve, padicShortCurve, WeierstrassCurve.baseChange]
  rw [heq]
  exact padicShortCurve_minimal_of_primitive hp3 E.a E.b (hE p Fact.out)

#print axioms prime_not_dvd_48
#print axioms prime_not_dvd_864
#print axioms not_integralScaledInvariants_one
#print axioms padicShortCurve_minimal_of_primitive
#print axioms primitive_shortModel_padic_minimal

end EllipticFirstMoment.HighPrime
