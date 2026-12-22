import EllipticFirstMoment.FormalCoefficientBound

set_option autoImplicit false

/-! Periodicity of the complete coefficient system on all integer pairs.
The fixed small-prime period is multiplied by the product of the high
prime divisors of the index;
no prime-power exponent enters the local period. The masked coefficient
is handled separately, without asserting it is multiplicative.
Development draft awaiting compilation. -/

namespace EllipticFirstMoment

open scoped BigOperators

theorem primeCubicCoeff_congr {p : ℕ} [Fact p.Prime] {a b a' b' : ℤ}
    (ha : a ≡ a' [ZMOD (p : ℤ)]) (hb : b ≡ b' [ZMOD (p : ℤ)]) (j : ℕ) :
    primeCubicCoeff p a b j = primeCubicCoeff p a' b' j := by
  have ha' := (ZMod.intCast_eq_intCast_iff a a' p).mpr ha
  have hb' := (ZMod.intCast_eq_intCast_iff b b' p).mpr hb
  simp only [primeCubicCoeff, ha', hb']

theorem primeCubicSeries_congr {p : ℕ} [Fact p.Prime] {a b a' b' : ℤ}
    (ha : a ≡ a' [ZMOD (p : ℤ)]) (hb : b ≡ b' [ZMOD (p : ℤ)]) :
    primeCubicSeries p a b = primeCubicSeries p a' b' := by
  ext j
  rw [primeCubicSeries_coeff, primeCubicSeries_coeff, primeCubicCoeff_congr ha hb]

theorem normalizedExtendedLocalSeries_congr {p : ℕ} [NeZero p]
    {a b a' b' : ℤ} (ha : a ≡ a' [ZMOD (p : ℤ) ^ 7])
    (hb : b ≡ b' [ZMOD (p : ℤ) ^ 7]) :
    normalizedExtendedLocalSeries p a b = normalizedExtendedLocalSeries p a' b' := by
  unfold normalizedExtendedLocalSeries
  rw [SmallPrime.extendedLocalPowerSeries_congr ha hb]

theorem formalLocalSeries_congr (p : Nat.Primes) {a b a' b' : ℤ}
    (ha0 : a ≡ a' [ZMOD SmallPrime.smallPrimePeriod])
    (hb0 : b ≡ b' [ZMOD SmallPrime.smallPrimePeriod])
    (ha : a ≡ a' [ZMOD (p.val : ℤ)]) (hb : b ≡ b' [ZMOD (p.val : ℤ)]) :
    formalLocalSeries p a b = formalLocalSeries p a' b' := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  by_cases hp : p.val = 2 ∨ p.val = 3
  · have hd : (p.val : ℤ) ^ 7 ∣ SmallPrime.smallPrimePeriod := by
      rcases hp with hp | hp <;> simp [hp, SmallPrime.smallPrimePeriod]
    have hκ := SmallPrime.smallKappa_congr ha0 hb0
    have he := normalizedExtendedLocalSeries_congr (ha0.of_dvd hd) (hb0.of_dvd hd)
    simp only [formalLocalSeries, if_pos hp, hκ, he]
  · simp only [formalLocalSeries, if_neg hp, primeCubicSeries_congr ha hb]

/-- The small-prime period is fixed once and for all. Every prime greater
than three dividing n occurs once, independently of its exponent. -/
def formalCoefficientPeriod (n : ℕ) : ℤ :=
  SmallPrime.smallPrimePeriod *
    ((∏ p ∈ n.primeFactors.filter (fun p => 3 < p), p : ℕ) : ℤ)

theorem formalCoefficientPeriod_high_product_squarefree (n : ℕ) :
    Squarefree (∏ p ∈ n.primeFactors.filter (fun p => 3 < p), p) := by
  intro x hx
  apply Nat.squarefree_prod_primeFactors n x
  exact hx.trans
    (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) (Finset.filter_subset _ _))

theorem formalCoefficientPeriod_high_product_coprime_six (n : ℕ) :
    (∏ p ∈ n.primeFactors.filter (fun p => 3 < p), p).Coprime 6 := by
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  obtain ⟨hpn, hp3⟩ := Finset.mem_filter.mp hp
  have hp' := Nat.prime_of_mem_primeFactors hpn
  have h2 : p.Coprime 2 := (Nat.coprime_primes hp' Nat.prime_two).mpr (by omega)
  have h3 : p.Coprime 3 := (Nat.coprime_primes hp' Nat.prime_three).mpr (by omega)
  simpa using h2.mul_right h3

theorem formalCoefficientPeriod_pos (n : ℕ) : 0 < formalCoefficientPeriod n := by
  unfold formalCoefficientPeriod
  apply mul_pos
  · norm_num [SmallPrime.smallPrimePeriod]
  · have hp : 0 < ∏ p ∈ n.primeFactors.filter (fun p => 3 < p), p := by
      apply Finset.prod_pos
      intro p hp
      exact Nat.pos_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    exact_mod_cast hp

theorem smallPrimePeriod_dvd_formalCoefficientPeriod (n : ℕ) :
    SmallPrime.smallPrimePeriod ∣ formalCoefficientPeriod n := dvd_mul_right _ _

theorem prime_dvd_formalCoefficientPeriod {n p : ℕ} (hp : p ∈ n.primeFactors) :
    (p : ℤ) ∣ formalCoefficientPeriod n := by
  by_cases hp3 : 3 < p
  · have hd : p ∣ ∏ q ∈ n.primeFactors.filter (fun q => 3 < q), q :=
      Finset.dvd_prod_of_mem (fun q : ℕ => q) (Finset.mem_filter.mpr ⟨hp, hp3⟩)
    have hd' : (p : ℤ) ∣
        ((∏ q ∈ n.primeFactors.filter (fun q => 3 < q), q : ℕ) : ℤ) := by
      exact_mod_cast hd
    exact dvd_mul_of_dvd_right hd' _
  · have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    have hp23 : p = 2 ∨ p = 3 := by omega
    have hd : (p : ℤ) ∣ SmallPrime.smallPrimePeriod := by
      rcases hp23 with rfl | rfl <;> norm_num [SmallPrime.smallPrimePeriod]
    exact dvd_mul_of_dvd_left hd _

/-- All integer pairs, including singular and nonprimitive pairs, are
covered. The proof factors the actual formal Euler product at n. -/
theorem formalCoefficientModel_congr {a b a' b' : ℤ} (n : ℕ)
    (ha : a ≡ a' [ZMOD formalCoefficientPeriod n])
    (hb : b ≡ b' [ZMOD formalCoefficientPeriod n]) :
    formalCoefficientModel a b n = formalCoefficientModel a' b' n := by
  by_cases hn : n = 0
  · subst n
    simp only [formalCoefficientModel_zero]
  have ha0 := ha.of_dvd (smallPrimePeriod_dvd_formalCoefficientPeriod n)
  have hb0 := hb.of_dvd (smallPrimePeriod_dvd_formalCoefficientPeriod n)
  rw [formalCoefficientModel_factorization a b hn,
    formalCoefficientModel_factorization a' b' hn]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hd := prime_dvd_formalCoefficientPeriod hp
  rw [formalCoefficientModel_apply_prime_pow ⟨p, hp'⟩,
    formalCoefficientModel_apply_prime_pow ⟨p, hp'⟩,
    formalLocalSeries_congr ⟨p, hp'⟩ ha0 hb0 (ha.of_dvd hd) (hb.of_dvd hd)]

theorem formalCoefficient0_congr {a b a' b' : ℤ} (n : ℕ)
    (ha : a ≡ a' [ZMOD formalCoefficientPeriod n])
    (hb : b ≡ b' [ZMOD formalCoefficientPeriod n]) :
    formalCoefficient0 a b n = formalCoefficient0 a' b' n := by
  rw [formalCoefficient0, formalCoefficient0,
    SmallPrime.smallKappa_congr
      (ha.of_dvd (smallPrimePeriod_dvd_formalCoefficientPeriod n))
      (hb.of_dvd (smallPrimePeriod_dvd_formalCoefficientPeriod n)),
    formalCoefficientModel_congr n ha hb]

theorem formalCoefficientModel_periodic_left (b : ℤ) (n : ℕ) :
    Function.Periodic (fun a => formalCoefficientModel a b n) (formalCoefficientPeriod n) := by
  intro a
  exact formalCoefficientModel_congr n (by simp) (Int.ModEq.refl b)

theorem formalCoefficientModel_periodic_right (a : ℤ) (n : ℕ) :
    Function.Periodic (fun b => formalCoefficientModel a b n) (formalCoefficientPeriod n) := by
  intro b
  exact formalCoefficientModel_congr n (Int.ModEq.refl a) (by simp)

theorem formalCoefficient0_periodic_left (b : ℤ) (n : ℕ) :
    Function.Periodic (fun a => formalCoefficient0 a b n) (formalCoefficientPeriod n) := by
  intro a
  exact formalCoefficient0_congr n (by simp) (Int.ModEq.refl b)

theorem formalCoefficient0_periodic_right (a : ℤ) (n : ℕ) :
    Function.Periodic (fun b => formalCoefficient0 a b n) (formalCoefficientPeriod n) := by
  intro b
  exact formalCoefficient0_congr n (Int.ModEq.refl a) (by simp)

#print axioms primeCubicCoeff_congr
#print axioms primeCubicSeries_congr
#print axioms normalizedExtendedLocalSeries_congr
#print axioms formalLocalSeries_congr
#print axioms formalCoefficientPeriod
#print axioms formalCoefficientPeriod_high_product_squarefree
#print axioms formalCoefficientPeriod_high_product_coprime_six
#print axioms formalCoefficientPeriod_pos
#print axioms smallPrimePeriod_dvd_formalCoefficientPeriod
#print axioms prime_dvd_formalCoefficientPeriod
#print axioms formalCoefficientModel_congr
#print axioms formalCoefficient0_congr
#print axioms formalCoefficientModel_periodic_left
#print axioms formalCoefficientModel_periodic_right
#print axioms formalCoefficient0_periodic_left
#print axioms formalCoefficient0_periodic_right

end EllipticFirstMoment
