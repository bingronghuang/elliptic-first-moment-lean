import EllipticFirstMoment.SquarefreeFourier

/-!
# Squarefree coefficient products and nonunit Fourier frequencies

This identifies the Jacobi-sum coefficients with the product of their prime
values and proves the vanishing assertion in `raw:finite-transform`.
-/

namespace EllipticFirstMoment

open scoped BigOperators

/-- The integer-model arithmetic function obtained from the actual Jacobi sums.
The value at zero is only the convention required for an arithmetic function. -/
noncomputable def jacobiIntegerCoefficient (a b : ℤ) : ArithmeticFunction ℂ where
  toFun r := if hr : r = 0 then 0 else
    letI : NeZero r := ⟨hr⟩
    jacobiCubicCoefficient r (a : ZMod r) (b : ZMod r)
  map_zero' := by simp

@[simp] theorem jacobiIntegerCoefficient_apply (a b : ℤ) (r : ℕ) [NeZero r] :
    jacobiIntegerCoefficient a b r =
      jacobiCubicCoefficient r (a : ZMod r) (b : ZMod r) := by
  simp only [jacobiIntegerCoefficient, ArithmeticFunction.coe_mk, dite_eq_right (NeZero.ne r)]

theorem jacobiIntegerCoefficient_isMultiplicative (a b : ℤ) :
    (jacobiIntegerCoefficient a b).IsMultiplicative := by
  constructor
  · simp [jacobiCubicCoefficient, jacobiCubicSum, jacobiChar_apply,
      jacobiResidue]
  · intro m n hc
    by_cases hm : m = 0
    · subst m; simp
    by_cases hn : n = 0
    · subst n; simp
    letI : NeZero m := ⟨hm⟩
    letI : NeZero n := ⟨hn⟩
    simpa only [jacobiIntegerCoefficient_apply, map_intCast] using
      jacobiCubicCoefficient_crt hc (a : ZMod (m * n)) (b : ZMod (m * n))

/-- The coefficient at a squarefree modulus is the product of its prime values. -/
theorem jacobiIntegerCoefficient_prod_primes (a b : ℤ) {r : ℕ} (hr : Squarefree r) :
    jacobiIntegerCoefficient a b r =
      ∏ p ∈ r.primeFactors, jacobiIntegerCoefficient a b p :=
  ((jacobiIntegerCoefficient_isMultiplicative a b).prod_primeFactors hr).symm

/-- Each factor is exactly the prime trace coefficient in `raw:local-trace`. -/
theorem jacobiIntegerCoefficient_prime (a b : ℤ) (p : ℕ) [Fact p.Prime] :
    jacobiIntegerCoefficient a b p =
      normalizedCubicTrace (a : ZMod p) (b : ZMod p) := by
  rw [jacobiIntegerCoefficient_apply, jacobiCubicCoefficient_prime]

variable {m n : ℕ} [NeZero m] [NeZero n]

theorem jacobiCubicCoefficient_fourier_crt (hc : m.Coprime n) (h k : ℤ) :
    (∑ a : ZMod (m * n), ∑ b : ZMod (m * n),
      jacobiCubicCoefficient (m * n) a b *
        ZMod.stdAddChar ((h : ZMod (m * n)) * a + (k : ZMod (m * n)) * b)) =
      (∑ a : ZMod m, ∑ b : ZMod m,
        jacobiCubicCoefficient m a b *
          ZMod.stdAddChar ((n : ZMod m)⁻¹ * ((h : ZMod m) * a + (k : ZMod m) * b))) *
      (∑ a : ZMod n, ∑ b : ZMod n,
        jacobiCubicCoefficient n a b *
          ZMod.stdAddChar ((m : ZMod n)⁻¹ * ((h : ZMod n) * a + (k : ZMod n) * b))) := by
  simp_rw [jacobiCubicCoefficient_crt hc]
  exact periodic_fourier_crt hc (jacobiCubicCoefficient m) (jacobiCubicCoefficient n) h k

theorem prime_gt_three_of_dvd_coprime_six {p r : ℕ}
    (hp : p.Prime) (hpr : p ∣ r) (hr : r.Coprime 6) : 3 < p := by
  have hc : p.Coprime 6 := hr.of_dvd_left hpr
  by_contra h
  have hle : p ≤ 3 := by omega
  have hp2 := hp.two_le
  have hp23 : p = 2 ∨ p = 3 := by omega
  rcases hp23 with rfl | rfl <;> norm_num at hc

/-- The full nonunit-frequency vanishing at squarefree moduli prime to six. -/
theorem jacobiCubicCoefficient_fourier_nonunit (r : ℕ) [NeZero r]
    (hr : Squarefree r) (h6 : r.Coprime 6) (h k : ℤ)
    (hk : ¬ IsUnit (k : ZMod r)) :
    (∑ a : ZMod r, ∑ b : ZMod r, jacobiCubicCoefficient r a b *
      ZMod.stdAddChar ((h : ZMod r) * a + (k : ZMod r) * b)) = 0 := by
  have hcop : ¬ ((k : ZMod r).val).Coprime r := by
    intro hcop
    apply hk
    simpa only [ZMod.natCast_zmod_val] using
      (ZMod.isUnit_iff_coprime (k : ZMod r).val r).mpr hcop
  obtain ⟨p, hp, hpk, hpr⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
  have hp3 := prime_gt_three_of_dvd_coprime_six hp hpr h6
  letI : Fact p.Prime := ⟨hp⟩
  have hkzero : (k : ZMod p) = 0 := by
    have he := congrArg (ZMod.castHom hpr (ZMod p))
      (ZMod.natCast_zmod_val (k : ZMod r))
    have hv : ((k : ZMod r).val : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hpk
    simpa only [map_natCast, map_intCast, hv] using he.symm
  obtain ⟨n, rfl⟩ := hpr
  have hn : n ≠ 0 := by
    intro hn
    apply NeZero.ne (p * n)
    rw [hn, mul_zero]
  letI : NeZero n := ⟨hn⟩
  have hc : p.Coprime n := Nat.coprime_of_squarefree_mul hr
  rw [jacobiCubicCoefficient_fourier_crt hc]
  have hz : (∑ a : ZMod p, ∑ b : ZMod p,
      jacobiCubicCoefficient p a b *
        ZMod.stdAddChar ((n : ZMod p)⁻¹ * ((h : ZMod p) * a + (k : ZMod p) * b))) = 0 := by
    simp only [jacobiCubicCoefficient_prime, hkzero, zero_mul, add_zero]
    have hh := prime_normalizedCubicTrace_fourier hp3
      ((n : ZMod p)⁻¹ * (h : ZMod p)) (0 : ZMod p)
    simpa only [zero_mul, add_zero, ite_true, mul_assoc] using hh
  rw [hz, zero_mul]

#print axioms jacobiIntegerCoefficient_prod_primes
#print axioms jacobiIntegerCoefficient_prime
#print axioms jacobiCubicCoefficient_fourier_nonunit

end EllipticFirstMoment
