import EllipticFirstMoment.FormalCoefficientPairAllocation

set_option autoImplicit false

/-! The actual periodic weight for a fixed allocation in the square.
The two head coefficients remain separate. Its normalizer is tau(h)^2,
uniform over all divisor-pair allocations of h. Development draft. -/

namespace EllipticFirstMoment

open scoped BigOperators

theorem formalCoefficientPeriod_dvd_of_dvd {m h : ℕ} (hh : h ≠ 0) (hm : m ∣ h) :
    formalCoefficientPeriod m ∣ formalCoefficientPeriod h := by
  have hsub : m.primeFactors.filter (fun p => 3 < p) ⊆
      h.primeFactors.filter (fun p => 3 < p) := by
    intro p hp
    obtain ⟨hpm, hp3⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hpm, (Nat.dvd_of_mem_primeFactors hpm).trans hm, hh⟩, hp3⟩
  have hd := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hsub
  have hdZ : ((∏ p ∈ m.primeFactors.filter (fun p => 3 < p), p : ℕ) : ℤ) ∣
      ((∏ p ∈ h.primeFactors.filter (fun p => 3 < p), p : ℕ) : ℤ) := by
    exact_mod_cast hd
  obtain ⟨k, hk⟩ := hdZ
  refine ⟨k, ?_⟩
  unfold formalCoefficientPeriod
  rw [hk]
  ring

theorem formalPairHeadCoefficient_congr {h : ℕ} {z : ℕ × ℕ}
    (hz : z ∈ h.divisorsAntidiagonal) {a b a' b' : ℤ}
    (ha : a ≡ a' [ZMOD formalCoefficientPeriod h])
    (hb : b ≡ b' [ZMOD formalCoefficientPeriod h]) :
    formalPairHeadCoefficient a b z.1 z.2 = formalPairHeadCoefficient a' b' z.1 z.2 := by
  have hh := (Nat.mem_divisorsAntidiagonal.mp hz).2
  have hz1 := (Nat.mem_divisors.mp (Nat.fst_mem_divisors_of_mem_antidiagonal hz)).1
  have hz2 := (Nat.mem_divisors.mp (Nat.snd_mem_divisors_of_mem_antidiagonal hz)).1
  have hd1 := formalCoefficientPeriod_dvd_of_dvd hh hz1
  have hd2 := formalCoefficientPeriod_dvd_of_dvd hh hz2
  unfold formalPairHeadCoefficient
  rw [SmallPrime.smallKappa_congr
    (ha.of_dvd (smallPrimePeriod_dvd_formalCoefficientPeriod h))
    (hb.of_dvd (smallPrimePeriod_dvd_formalCoefficientPeriod h)),
    formalCoefficientModel_congr z.1 (ha.of_dvd hd1) (hb.of_dvd hd1),
    formalCoefficientModel_congr z.2 (ha.of_dvd hd2) (hb.of_dvd hd2)]

theorem formalPairHeadCoefficient_abs_le (hH : PrimeCubicHasseInput)
    (a b : ℤ) {h : ℕ} {z : ℕ × ℕ} (hz : z ∈ h.divisorsAntidiagonal) :
    |formalPairHeadCoefficient a b z.1 z.2| ≤ (h.divisors.card : ℝ) ^ 2 := by
  have hh := (Nat.mem_divisorsAntidiagonal.mp hz).2
  have hz1 := (Nat.mem_divisors.mp (Nat.fst_mem_divisors_of_mem_antidiagonal hz)).1
  have hz2 := (Nat.mem_divisors.mp (Nat.snd_mem_divisors_of_mem_antidiagonal hz)).1
  have ht1 : (z.1.divisors.card : ℝ) ≤ h.divisors.card := by
    exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hh hz1)
  have ht2 : (z.2.divisors.card : ℝ) ≤ h.divisors.card := by
    exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hh hz2)
  have hk : |(SmallPrime.smallKappa a b : ℝ)| ≤ 1 := by
    unfold SmallPrime.smallKappa
    split_ifs <;> norm_num
  rw [formalPairHeadCoefficient, abs_mul, abs_mul]
  calc
    _ ≤ (1 * (z.1.divisors.card : ℝ)) * (z.2.divisors.card : ℝ) :=
      mul_le_mul
        (mul_le_mul hk (formalCoefficientModel_abs_le_divisors hH a b z.1)
          (abs_nonneg _) zero_le_one)
        (formalCoefficientModel_abs_le_divisors hH a b z.2)
        (abs_nonneg _) (by positivity)
    _ ≤ (h.divisors.card : ℝ) * h.divisors.card := by
      simpa only [one_mul] using mul_le_mul ht1 ht2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    _ = _ := (pow_two _).symm

noncomputable def formalPairResidueWeight (h : ℕ) (z : ℕ × ℕ)
    (a b : ZMod (formalCoefficientPeriodNat h)) : ℂ :=
  (formalPairHeadCoefficient (a.val : ℤ) (b.val : ℤ) z.1 z.2 : ℂ) /
    (((h.divisors.card : ℝ) ^ 2) : ℂ)

theorem formalPairResidueWeight_intCast {h : ℕ} {z : ℕ × ℕ}
    (hz : z ∈ h.divisorsAntidiagonal) (a b : ℤ) :
    formalPairResidueWeight h z (a : ZMod (formalCoefficientPeriodNat h))
      (b : ZMod (formalCoefficientPeriodNat h)) =
        (formalPairHeadCoefficient a b z.1 z.2 : ℂ) / (((h.divisors.card : ℝ) ^ 2) : ℂ) := by
  have hc (x : ℤ) : (((x : ZMod (formalCoefficientPeriodNat h)).val : ℤ)) ≡ x
      [ZMOD formalCoefficientPeriod h] := by
    rw [← intCast_formalCoefficientPeriodNat]
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  unfold formalPairResidueWeight
  rw [formalPairHeadCoefficient_congr hz (hc a) (hc b)]

theorem formalPairResidueWeight_norm_le_one (hH : PrimeCubicHasseInput)
    {h : ℕ} {z : ℕ × ℕ} (hz : z ∈ h.divisorsAntidiagonal)
    (a b : ZMod (formalCoefficientPeriodNat h)) : ‖formalPairResidueWeight h z a b‖ ≤ 1 := by
  have hh := (Nat.mem_divisorsAntidiagonal.mp hz).2
  have ht : 0 < h.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hh⟩
  have htR : (0 : ℝ) < h.divisors.card := by exact_mod_cast ht
  unfold formalPairResidueWeight
  simp only [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg h.divisors.card : (0 : ℝ) ≤ (h.divisors.card : ℝ))]
  exact (div_le_one (sq_pos_of_pos htR)).mpr (formalPairHeadCoefficient_abs_le hH _ _ hz)

theorem formalPairResidueWeight_reconstruct {h : ℕ} {z : ℕ × ℕ}
    (hz : z ∈ h.divisorsAntidiagonal) (a b : ℤ) :
    (((h.divisors.card : ℝ) ^ 2) : ℂ) *
      formalPairResidueWeight h z (a : ZMod (formalCoefficientPeriodNat h))
        (b : ZMod (formalCoefficientPeriodNat h)) =
          (formalPairHeadCoefficient a b z.1 z.2 : ℂ) := by
  have hh := (Nat.mem_divisorsAntidiagonal.mp hz).2
  have ht : 0 < h.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hh⟩
  have htC : ((h.divisors.card : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [formalPairResidueWeight_intCast hz]
  field_simp [htC]

/-- This is the precise local-coefficient identity used after expanding
the square. It retains the two head allocations and both central weights. -/
theorem formalPairCentralCoefficient_eq (a b : ℤ) {h r : ℕ} [NeZero r]
    (hc : h.Coprime r) (hr : Squarefree r) (hr6 : r.Coprime 6)
    {z t : ℕ × ℕ} (hz : z ∈ h.divisorsAntidiagonal) (ht : t ∈ r.divisorsAntidiagonal) :
    ((formalCoefficient0 a b (z.1 * t.1) * formalCoefficient0 a b (z.2 * t.2) : ℝ) : ℂ) /
        (Real.sqrt (h * r : ℕ) : ℂ) =
      ((((h.divisors.card : ℝ) ^ 2) : ℂ) / (Real.sqrt h : ℂ)) *
        formalPairResidueWeight h z (a : ZMod (formalCoefficientPeriodNat h))
          (b : ZMod (formalCoefficientPeriodNat h)) *
            (jacobiCubicCoefficient r (a : ZMod r) (b : ZMod r) / (Real.sqrt r : ℂ)) := by
  rw [formalCoefficient0_pair_allocation a b hc hr hz ht, Complex.ofReal_mul,
    formalCoefficientModel_squarefree_eq_jacobiCubic a b r hr hr6,
    Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg h), Complex.ofReal_mul]
  rw [← formalPairResidueWeight_reconstruct hz a b]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

#print axioms formalCoefficientPeriod_dvd_of_dvd
#print axioms formalPairHeadCoefficient_congr
#print axioms formalPairHeadCoefficient_abs_le
#print axioms formalPairResidueWeight
#print axioms formalPairResidueWeight_intCast
#print axioms formalPairResidueWeight_norm_le_one
#print axioms formalPairResidueWeight_reconstruct
#print axioms formalPairCentralCoefficient_eq

end EllipticFirstMoment
