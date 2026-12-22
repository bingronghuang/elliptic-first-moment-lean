import EllipticFirstMoment.PoleDenominatorWeight

/-! # Retaining the period in the actual Gauss denominator

The integer denominator is the divisibility ceiling cube root of c²k⁴.
It divides g₀²q whenever gq=ck², without a character-support hypothesis.
For squarefree c, the final comparison retains c and the actual gcd
weight supplied by periodic Fourier inversion. It is the arithmetic
input to the remaining uniform Rankin sum, not that sum itself.

Development source; compilation and complete axiom audit still required.
-/

namespace EllipticFirstMoment

open scoped BigOperators

def rawPrincipalDenominator (c k : ℕ) : ℕ :=
  cubeDivisorRoot (c ^ 2 * k ^ 4)

noncomputable def rawPrincipalDenominatorWeight (c k : ℕ) : ℝ :=
  Real.sqrt (c.gcd k : ℝ) / Real.sqrt (rawPrincipalDenominator c k : ℝ)

theorem rawPrincipalDenominator_pos (c k : ℕ) :
    0 < rawPrincipalDenominator c k :=
  cubeDivisorRoot_pos _

theorem rawPrincipalDenominator_factorization {c k : ℕ}
    (hc : 0 < c) (hk : 0 < k) (p : ℕ) :
    (rawPrincipalDenominator c k).factorization p =
      (2 * c.factorization p + 4 * k.factorization p + 2) / 3 := by
  rw [rawPrincipalDenominator,
    cubeDivisorRoot_factorization (Nat.mul_pos (pow_pos hc _) (pow_pos hk _)),
    Nat.factorization_mul (pow_ne_zero 2 hc.ne') (pow_ne_zero 4 hk.ne')]
  simp only [Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]

/-- The period has not been discarded from gq=ck². -/
theorem rawPrincipalDenominator_dvd {c g q k : ℕ}
    (hc : 0 < c) (hg : 0 < g) (hq : 0 < q) (hk : 0 < k)
    (hprod : g * q = c * k ^ 2) :
    rawPrincipalDenominator c k ∣ cubeDivisorRoot g ^ 2 * q := by
  apply (Nat.factorization_le_iff_dvd (rawPrincipalDenominator_pos c k).ne'
    (Nat.mul_ne_zero (pow_ne_zero 2 (cubeDivisorRoot_pos g).ne') hq.ne')).mp
  intro p
  have he := congrArg (fun n : ℕ => n.factorization p) hprod
  simp only [Nat.factorization_mul hg.ne' hq.ne',
    Nat.factorization_mul hc.ne' (pow_ne_zero 2 hk.ne'),
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at he
  rw [rawPrincipalDenominator_factorization hc hk,
    Nat.factorization_mul (pow_ne_zero 2 (cubeDivisorRoot_pos g).ne') hq.ne',
    Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    cubeDivisorRoot_factorization hg]
  omega

theorem raw_reciprocal_cube_denominator_le {c g q k : ℕ}
    (hc : 0 < c) (hg : 0 < g) (hq : 0 < q) (hk : 0 < k)
    (hprod : g * q = c * k ^ 2) :
    1 / ((cubeDivisorRoot g : ℝ) * Real.sqrt q) ≤
      1 / Real.sqrt (rawPrincipalDenominator c k : ℝ) := by
  have hn := Nat.le_of_dvd
    (Nat.mul_pos (pow_pos (cubeDivisorRoot_pos g) 2) hq)
    (rawPrincipalDenominator_dvd hc hg hq hk hprod)
  have hreal : (rawPrincipalDenominator c k : ℝ) ≤
      (cubeDivisorRoot g : ℝ) ^ 2 * (q : ℝ) := by exact_mod_cast hn
  have hr : Real.sqrt (rawPrincipalDenominator c k : ℝ) ≤
      (cubeDivisorRoot g : ℝ) * Real.sqrt q := by
    have h := Real.sqrt_le_sqrt hreal
    simpa only [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)] using h
  exact one_div_le_one_div_of_le
    (Real.sqrt_pos.mpr (by exact_mod_cast rawPrincipalDenominator_pos c k)) hr

theorem raw_gauss_weight_le_denominator {c g q k : ℕ} [NeZero q]
    (hc : 0 < c) (hg : 0 < g) (hk : 0 < k)
    (hprod : g * q = c * k ^ 2) (χ : DirichletCharacter ℂ q) :
    Real.sqrt (c.gcd k : ℝ) *
        (‖gaussSum χ ZMod.stdAddChar‖ /
          ((q.totient : ℝ) * (cubeDivisorRoot g : ℝ))) ≤
      (q.divisors.card : ℝ) * rawPrincipalDenominatorWeight c k := by
  have hq : 0 < q := NeZero.pos q
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hg0 : (0 : ℝ) < cubeDivisorRoot g := by exact_mod_cast cubeDivisorRoot_pos g
  have hsqrt : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hqR
  have hb : ‖gaussSum χ ZMod.stdAddChar‖ /
        ((q.totient : ℝ) * (cubeDivisorRoot g : ℝ)) ≤
      (q.divisors.card : ℝ) / Real.sqrt (rawPrincipalDenominator c k : ℝ) := by
    calc
      _ ≤ Real.sqrt q / ((q.totient : ℝ) * (cubeDivisorRoot g : ℝ)) :=
        div_le_div_of_nonneg_right (dirichlet_gaussSum_norm_le_sqrt_level χ)
          (mul_pos hφ hg0).le
      _ = ((q : ℝ) / q.totient) *
          (1 / ((cubeDivisorRoot g : ℝ) * Real.sqrt q)) := by
        field_simp [hφ.ne', hg0.ne', hsqrt.ne']
        nlinarith [Real.sq_sqrt hqR.le]
      _ ≤ (q.divisors.card : ℝ) *
          (1 / Real.sqrt (rawPrincipalDenominator c k : ℝ)) :=
        mul_le_mul (div_totient_le_divisors_card hq)
          (raw_reciprocal_cube_denominator_le hc hg hq hk hprod)
          (by positivity) (Nat.cast_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ Real.sqrt (c.gcd k : ℝ) *
        ((q.divisors.card : ℝ) / Real.sqrt (rawPrincipalDenominator c k : ℝ)) :=
      mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)
    _ = _ := by unfold rawPrincipalDenominatorWeight; ring

/-- Integer comparison for a square-times-cube decomposition, including
the squarefree residual factor. Its square roots give the c^(-1/2)
saving with two square-root gcd factors and one ordinary gcd factor. -/
theorem raw_squarefree_denominator_parameters_dvd {c a b r k : ℕ}
    (hc : Squarefree c) (ha : 0 < a) (hb : 0 < b) (hr : Squarefree r)
    (hprod : a ^ 2 * b ^ 3 * r = k) :
    c * c.gcd k * a ^ 2 * b ^ 3 * r ^ 2 ∣
      rawPrincipalDenominator c k * c.gcd a * c.gcd b * c.gcd r ^ 2 := by
  have hcpos : 0 < c := Nat.pos_of_ne_zero hc.ne_zero
  have hrpos : 0 < r := Nat.pos_of_ne_zero hr.ne_zero
  have habpos : 0 < a ^ 2 * b ^ 3 := Nat.mul_pos (pow_pos ha _) (pow_pos hb _)
  have hk : 0 < k := hprod ▸ Nat.mul_pos habpos hrpos
  have hgc (n : ℕ) : 0 < c.gcd n := Nat.gcd_pos_of_pos_left n hcpos
  have hL0 := Nat.mul_pos hcpos (hgc k)
  have hL1 := Nat.mul_pos hL0 (pow_pos ha 2)
  have hL2 := Nat.mul_pos hL1 (pow_pos hb 3)
  have hR0 := Nat.mul_pos (rawPrincipalDenominator_pos c k) (hgc a)
  have hR1 := Nat.mul_pos hR0 (hgc b)
  apply (Nat.factorization_le_iff_dvd (Nat.mul_pos hL2 (pow_pos hrpos 2)).ne'
    (Nat.mul_pos hR1 (pow_pos (hgc r) 2)).ne').mp
  intro p
  have hc1 := hc.natFactorization_le_one p
  have hr1 := hr.natFactorization_le_one p
  have he := congrArg (fun n : ℕ => n.factorization p) hprod
  simp only [Nat.factorization_mul habpos.ne' hr.ne_zero,
    Nat.factorization_mul (pow_ne_zero 2 ha.ne') (pow_ne_zero 3 hb.ne'),
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at he
  simp only [Nat.factorization_mul hL2.ne' (pow_ne_zero 2 hr.ne_zero),
    Nat.factorization_mul hL1.ne' (pow_ne_zero 3 hb.ne'),
    Nat.factorization_mul hL0.ne' (pow_ne_zero 2 ha.ne'),
    Nat.factorization_mul hc.ne_zero (hgc k).ne',
    Nat.factorization_mul hR1.ne' (pow_ne_zero 2 (hgc r).ne'),
    Nat.factorization_mul hR0.ne' (hgc b).ne',
    Nat.factorization_mul (rawPrincipalDenominator_pos c k).ne' (hgc a).ne',
    Nat.factorization_pow, Nat.factorization_gcd hc.ne_zero hk.ne',
    Nat.factorization_gcd hc.ne_zero ha.ne',
    Nat.factorization_gcd hc.ne_zero hb.ne',
    Nat.factorization_gcd hc.ne_zero hr.ne_zero,
    rawPrincipalDenominator_factorization hcpos hk,
    Finsupp.add_apply, Finsupp.smul_apply, Finsupp.inf_apply, smul_eq_mul]
  omega

#print axioms rawPrincipalDenominator
#print axioms rawPrincipalDenominatorWeight
#print axioms rawPrincipalDenominator_pos
#print axioms rawPrincipalDenominator_factorization
#print axioms rawPrincipalDenominator_dvd
#print axioms raw_reciprocal_cube_denominator_le
#print axioms raw_gauss_weight_le_denominator
#print axioms raw_squarefree_denominator_parameters_dvd

end EllipticFirstMoment
