import EllipticFirstMoment.CubeDivisorRoot
import EllipticFirstMoment.DirichletGaussWeight

/-! # The actual denominator weight in the principal residues

The integer denominator has exponent `ceil(4 vₚ(k) / 3)`. Its inverse
square root is exactly the manuscript's multiplicative weight `F(k)`.
The comparison with `|τ(χ)| / (φ(q) g₀)` follows from `gq = ck²` and
the proved Gauss and totient estimates; no principal-character condition
or weight bound is assumed in this pointwise comparison.
-/

namespace EllipticFirstMoment

open scoped BigOperators

def poleDenominator (k : ℕ) : ℕ := cubeDivisorRoot (k ^ 4)

noncomputable def poleLocalExponent (a : ℕ) : ℝ := (((4 * a + 2) / 3 : ℕ) : ℝ) / 2

noncomputable def poleDenominatorWeight (k : ℕ) : ℝ :=
  (Real.sqrt (poleDenominator k : ℝ))⁻¹

theorem poleDenominator_eq_prod (k : ℕ) :
    poleDenominator k =
      ∏ p ∈ k.primeFactors, p ^ ((4 * k.factorization p + 2) / 3) := by
  simp only [poleDenominator, cubeDivisorRoot, Nat.primeFactors_pow k (by decide : 4 ≠ 0),
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]

theorem poleDenominator_pos (k : ℕ) : 0 < poleDenominator k :=
  cubeDivisorRoot_pos (k ^ 4)

theorem poleDenominator_factorization {k : ℕ} (hk : 0 < k) (p : ℕ) :
    (poleDenominator k).factorization p = (4 * k.factorization p + 2) / 3 := by
  rw [poleDenominator, cubeDivisorRoot_factorization (pow_pos hk 4),
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]

theorem poleLocalExponent_three_mul (a : ℕ) :
    poleLocalExponent (3 * a) = 2 * (a : ℝ) := by
  have he : (4 * (3 * a) + 2) / 3 = 4 * a := by omega
  simp only [poleLocalExponent, he, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem poleLocalExponent_three_mul_add_one (a : ℕ) :
    poleLocalExponent (3 * a + 1) = 2 * (a : ℝ) + 1 := by
  have he : (4 * (3 * a + 1) + 2) / 3 = 4 * a + 2 := by omega
  simp only [poleLocalExponent, he, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem poleLocalExponent_three_mul_add_two (a : ℕ) :
    poleLocalExponent (3 * a + 2) = 2 * (a : ℝ) + 3 / 2 := by
  have he : (4 * (3 * a + 2) + 2) / 3 = 4 * a + 3 := by omega
  simp only [poleLocalExponent, he, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- The exact multiplicative weight, with the three residue classes of
its exponent given by the preceding lemmas. -/
theorem poleDenominatorWeight_eq_prod (k : ℕ) :
    poleDenominatorWeight k =
      ∏ p ∈ k.primeFactors, (p : ℝ) ^ (-poleLocalExponent (k.factorization p)) := by
  unfold poleDenominatorWeight
  rw [poleDenominator_eq_prod]
  simp only [Nat.cast_prod, Nat.cast_pow]
  rw [Real.sqrt_prod k.primeFactors (fun p _ => pow_nonneg (Nat.cast_nonneg p) _),
    ← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Real.rpow_neg (Nat.cast_nonneg p)]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (Nat.cast_nonneg p)]
  congr 1
  unfold poleLocalExponent
  ring

theorem poleDenominatorWeight_pos (k : ℕ) : 0 < poleDenominatorWeight k := by
  unfold poleDenominatorWeight
  apply inv_pos.mpr
  apply Real.sqrt_pos.mpr
  exact_mod_cast poleDenominator_pos k

/-- The integer content of the principal-residue weight comparison.
The statement is stronger than needed: it uses neither a character nor
nonvanishing of a Gauss sum. -/
theorem poleDenominator_dvd_cubeDivisorRoot_sq_mul
    {c g q k : ℕ} (hc : 0 < c) (hg : 0 < g) (hq : 0 < q) (hk : 0 < k)
    (hprod : g * q = c * k ^ 2) :
    poleDenominator k ∣ cubeDivisorRoot g ^ 2 * q := by
  apply (Nat.factorization_le_iff_dvd (poleDenominator_pos k).ne'
    (Nat.mul_ne_zero (pow_ne_zero 2 (cubeDivisorRoot_pos g).ne') hq.ne')).mp
  intro p
  have he := congrArg (fun n : ℕ => n.factorization p) hprod
  simp only [Nat.factorization_mul hg.ne' hq.ne',
    Nat.factorization_mul hc.ne' (pow_ne_zero 2 hk.ne'),
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at he
  rw [poleDenominator_factorization hk,
    Nat.factorization_mul (pow_ne_zero 2 (cubeDivisorRoot_pos g).ne') hq.ne',
    Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    cubeDivisorRoot_factorization hg]
  omega

theorem reciprocal_cube_denominator_le_weight
    {c g q k : ℕ} (hc : 0 < c) (hg : 0 < g) (hq : 0 < q) (hk : 0 < k)
    (hprod : g * q = c * k ^ 2) :
    1 / ((cubeDivisorRoot g : ℝ) * Real.sqrt q) ≤ poleDenominatorWeight k := by
  have hdvd := poleDenominator_dvd_cubeDivisorRoot_sq_mul hc hg hq hk hprod
  have hnat := Nat.le_of_dvd
    (Nat.mul_pos (pow_pos (cubeDivisorRoot_pos g) 2) hq) hdvd
  have hreal : (poleDenominator k : ℝ) ≤ (cubeDivisorRoot g : ℝ) ^ 2 * (q : ℝ) := by
    exact_mod_cast hnat
  have hroot : Real.sqrt (poleDenominator k : ℝ) ≤
      (cubeDivisorRoot g : ℝ) * Real.sqrt q := by
    calc
      _ ≤ Real.sqrt ((cubeDivisorRoot g : ℝ) ^ 2 * (q : ℝ)) := Real.sqrt_le_sqrt hreal
      _ = _ := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  have hpos : 0 < Real.sqrt (poleDenominator k : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast poleDenominator_pos k)
  simpa only [poleDenominatorWeight, one_div] using one_div_le_one_div_of_le hpos hroot

/-- The exact pointwise bound in `lf:denominator-weight`, before any
divisor-count loss or summation over principal characters. -/
theorem principal_gauss_weight_le_divisors_mul_poleWeight
    {c g q k : ℕ} [NeZero q] (hc : 0 < c) (hg : 0 < g) (hk : 0 < k)
    (hprod : g * q = c * k ^ 2) (χ : DirichletCharacter ℂ q) :
    ‖gaussSum χ ZMod.stdAddChar‖ / ((q.totient : ℝ) * (cubeDivisorRoot g : ℝ)) ≤
      (q.divisors.card : ℝ) * poleDenominatorWeight k := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hg₀ : (0 : ℝ) < cubeDivisorRoot g := by exact_mod_cast cubeDivisorRoot_pos g
  have hsqrt : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hqR
  calc
    _ ≤ Real.sqrt q / ((q.totient : ℝ) * (cubeDivisorRoot g : ℝ)) :=
      div_le_div_of_nonneg_right (dirichlet_gaussSum_norm_le_sqrt_level χ)
        (mul_pos hφ hg₀).le
    _ = ((q : ℝ) / q.totient) * (1 / ((cubeDivisorRoot g : ℝ) * Real.sqrt q)) := by
      field_simp [hφ.ne', hg₀.ne', hsqrt.ne']
      nlinarith [Real.sq_sqrt hqR.le]
    _ ≤ (q.divisors.card : ℝ) * poleDenominatorWeight k :=
      mul_le_mul (div_totient_le_divisors_card hq)
        (reciprocal_cube_denominator_le_weight hc hg hq hk hprod)
        (by positivity) (Nat.cast_nonneg _)

#print axioms poleDenominatorWeight_eq_prod
#print axioms poleDenominator_dvd_cubeDivisorRoot_sq_mul
#print axioms reciprocal_cube_denominator_le_weight
#print axioms principal_gauss_weight_le_divisors_mul_poleWeight

end EllipticFirstMoment
