import EllipticFirstMoment.CubeDivisorRoot
import Mathlib.Data.Nat.Squarefree

/-! # The actual common modulus of the Mellin character

For `c = c₀ c₁` with squarefree `c₁` coprime to `c₀`, the quotient
period `c' = c / gcd(c,g₀)` divides `c₀ q`, where `q = ck²/g`.
Thus the least common multiple in `raw:true-modulus` costs only the
fixed period `c₀`; no bound with the larger factor `c` is substituted.
-/

namespace EllipticFirstMoment

theorem cubic_period_quotient_dvd_small_period_mul_denominator
    {c c₀ c₁ g k : ℕ} (hc : c = c₀ * c₁)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hcop : c₀.Coprime c₁)
    (hs : Squarefree c₁) (hk : 0 < k) (hg : g ∣ c * k ^ 2) :
    c / c.gcd (cubeDivisorRoot g) ∣ c₀ * (c * k ^ 2 / g) := by
  have hcpos : 0 < c := by rw [hc]; exact Nat.mul_pos hc₀ hc₁
  have hQ : 0 < c * k ^ 2 := Nat.mul_pos hcpos (pow_pos hk _)
  have hgpos : 0 < g := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hQ.ne' hg)
  have hqpos : 0 < c * k ^ 2 / g := Nat.div_pos (Nat.le_of_dvd hQ hg) hgpos
  have hperiod : 0 < c / c.gcd (cubeDivisorRoot g) :=
    Nat.div_pos (Nat.gcd_le_left _ hcpos) (Nat.gcd_pos_of_pos_left _ hcpos)
  apply (Nat.factorization_le_iff_dvd hperiod.ne' (Nat.mul_pos hc₀ hqpos).ne').mp
  intro p
  have hcval : c.factorization p = c₀.factorization p + c₁.factorization p := by
    rw [hc, Nat.factorization_mul hc₀.ne' hc₁.ne', Finsupp.add_apply]
  have hmin : min (c₀.factorization p) (c₁.factorization p) = 0 := by
    have he := congrArg (fun n : ℕ => n.factorization p) hcop.gcd_eq_one
    simpa only [Nat.factorization_gcd hc₀.ne' hc₁.ne', Finsupp.inf_apply,
      Nat.factorization_one, Finsupp.zero_apply] using he
  have hsmall : c₁.factorization p ≤ 1 := hs.natFactorization_le_one p
  have hprod := congrArg (fun n : ℕ => n.factorization p) (Nat.div_mul_cancel hg)
  simp only [Nat.factorization_mul hqpos.ne' hgpos.ne',
    Nat.factorization_mul hcpos.ne' (pow_ne_zero 2 hk.ne'),
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hprod
  have hroot := cubeDivisorRoot_factorization hgpos p
  rw [Nat.factorization_div (Nat.gcd_dvd_left c (cubeDivisorRoot g)),
    Finsupp.tsub_apply, Nat.factorization_gcd hcpos.ne' (cubeDivisorRoot_pos g).ne',
    Finsupp.inf_apply, Nat.factorization_mul hc₀.ne' hqpos.ne', Finsupp.add_apply]
  omega

/-- The precise divisibility form of the manuscript's `raw:true-modulus`. -/
theorem true_mellin_modulus_dvd
    {c c₀ c₁ g k e : ℕ} (hc : c = c₀ * c₁)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hcop : c₀.Coprime c₁)
    (hs : Squarefree c₁) (hk : 0 < k) (hg : g ∣ c * k ^ 2)
    (he : e ∣ c / c.gcd (cubeDivisorRoot g)) :
    (c * k ^ 2 / g).lcm (c / c.gcd (cubeDivisorRoot g) / e) ∣
      c₀ * (c * k ^ 2 / g) := by
  apply Nat.lcm_dvd (Nat.dvd_mul_left _ _)
  exact (Nat.div_dvd_of_dvd he).trans
    (cubic_period_quotient_dvd_small_period_mul_denominator hc hc₀ hc₁ hcop hs hk hg)

theorem true_mellin_modulus_le
    {c c₀ c₁ g k e : ℕ} (hc : c = c₀ * c₁)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hcop : c₀.Coprime c₁)
    (hs : Squarefree c₁) (hk : 0 < k) (hg : g ∣ c * k ^ 2)
    (he : e ∣ c / c.gcd (cubeDivisorRoot g)) :
    (c * k ^ 2 / g).lcm (c / c.gcd (cubeDivisorRoot g) / e) ≤
      c₀ * (c * k ^ 2 / g) := by
  have hcpos : 0 < c := by rw [hc]; exact Nat.mul_pos hc₀ hc₁
  have hQ : 0 < c * k ^ 2 := Nat.mul_pos hcpos (pow_pos hk _)
  have hgpos : 0 < g := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hQ.ne' hg)
  have hqpos : 0 < c * k ^ 2 / g := Nat.div_pos (Nat.le_of_dvd hQ hg) hgpos
  exact Nat.le_of_dvd (Nat.mul_pos hc₀ hqpos)
    (true_mellin_modulus_dvd hc hc₀ hc₁ hcop hs hk hg he)

#print axioms cubic_period_quotient_dvd_small_period_mul_denominator
#print axioms true_mellin_modulus_dvd
#print axioms true_mellin_modulus_le

end EllipticFirstMoment
