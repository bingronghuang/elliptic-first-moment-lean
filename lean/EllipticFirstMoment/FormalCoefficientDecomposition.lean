import EllipticFirstMoment.SquarefreeFormalCoefficients
import EllipticFirstMoment.FormalCoefficientPeriodicity
import EllipticFirstMoment.PowerfulIndexDecomposition

set_option autoImplicit false

/-! The actual factorization n = k₀*s*r is applied to the complete
formal coefficients. The nonsquarefree factors are then an explicitly
defined residue-class weight of norm at most one; its period is coprime
to r. Hasse enters only in the weight bound. Development draft. -/

namespace EllipticFirstMoment

open scoped BigOperators

theorem smallPrimePart_coprime_of_coprime_six {n m : ℕ}
    (hn : 0 < n) (hm : m.Coprime 6) : (smallPrimePart n).Coprime m := by
  apply Nat.coprime_of_dvd
  intro p hp hpn hpm
  have hc := hm.of_dvd_left hpm
  rcases smallPrimePart_support hn hp hpn with rfl | rfl <;> norm_num at hc

theorem smallPrimePart_coprime_powerfulPart {n : ℕ} (hn : 0 < n) :
    (smallPrimePart n).Coprime (powerfulPart n) :=
  smallPrimePart_coprime_of_coprime_six hn (powerfulPart_coprime_six hn)

theorem smallPrimePart_coprime_squarefreePart {n : ℕ} (hn : 0 < n) :
    (smallPrimePart n).Coprime (squarefreePart n) :=
  smallPrimePart_coprime_of_coprime_six hn (squarefreePart_coprime_six hn)

theorem coefficient_head_coprime_squarefreePart {n : ℕ} (hn : 0 < n) :
    (smallPrimePart n * powerfulPart n).Coprime (squarefreePart n) :=
  (smallPrimePart_coprime_squarefreePart hn).mul_left
    (squarefreePart_coprime_powerfulPart hn).symm

theorem formalCoefficientModel_index_decomposition (a b : ℤ) {n : ℕ} (hn : 0 < n) :
    formalCoefficientModel a b n =
      formalCoefficientModel a b (smallPrimePart n) *
        formalCoefficientModel a b (powerfulPart n) *
          formalCoefficientModel a b (squarefreePart n) := by
  calc
    _ = formalCoefficientModel a b
        (smallPrimePart n * powerfulPart n * squarefreePart n) :=
      congrArg (formalCoefficientModel a b) (powerful_index_decomposition hn).symm
    _ = _ := by
      rw [(formalCoefficientModel_isMultiplicative a b).map_mul_of_coprime
        (coefficient_head_coprime_squarefreePart hn),
        (formalCoefficientModel_isMultiplicative a b).map_mul_of_coprime
          (smallPrimePart_coprime_powerfulPart hn)]

theorem formalCoefficient0_index_decomposition (a b : ℤ) {n : ℕ} (hn : 0 < n) :
    formalCoefficient0 a b n = formalCoefficient0 a b (smallPrimePart n) *
      formalCoefficientModel a b (powerfulPart n) *
        formalCoefficientModel a b (squarefreePart n) := by
  unfold formalCoefficient0
  rw [formalCoefficientModel_index_decomposition a b hn]
  ring

theorem formalCoefficient0_head_decomposition (a b : ℤ) {n : ℕ} (hn : 0 < n) :
    formalCoefficient0 a b n =
      formalCoefficient0 a b (smallPrimePart n * powerfulPart n) *
        formalCoefficientModel a b (squarefreePart n) := by
  have hm := (formalCoefficientModel_isMultiplicative a b).map_mul_of_coprime
    (coefficient_head_coprime_squarefreePart hn)
  rw [powerful_index_decomposition hn] at hm
  simp only [formalCoefficient0, hm, mul_assoc]

/-- The natural modulus for the residue-class weight is the same
positive integer as `formalCoefficientPeriod`. -/
def formalCoefficientPeriodNat (n : ℕ) : ℕ :=
  2 ^ 7 * 3 ^ 7 * ∏ p ∈ n.primeFactors.filter (fun p => 3 < p), p

theorem intCast_formalCoefficientPeriodNat (n : ℕ) :
    (formalCoefficientPeriodNat n : ℤ) = formalCoefficientPeriod n := by
  simp only [formalCoefficientPeriodNat, formalCoefficientPeriod,
    SmallPrime.smallPrimePeriod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

theorem formalCoefficientPeriodNat_pos (n : ℕ) : 0 < formalCoefficientPeriodNat n := by
  have h := formalCoefficientPeriod_pos n
  rw [← intCast_formalCoefficientPeriodNat] at h
  exact_mod_cast h

instance formalCoefficientPeriodNat_neZero (n : ℕ) : NeZero (formalCoefficientPeriodNat n) :=
  ⟨(formalCoefficientPeriodNat_pos n).ne'⟩

instance squarefreePart_neZero (n : ℕ) : NeZero (squarefreePart n) :=
  ⟨(squarefreePart_pos n).ne'⟩

theorem formalCoefficientPeriodNat_coprime {m r : ℕ}
    (hmr : m.Coprime r) (hr6 : r.Coprime 6) : (formalCoefficientPeriodNat m).Coprime r := by
  have h2 : Nat.Coprime 2 r := (hr6.of_dvd_right (by decide : 2 ∣ 6)).symm
  have h3 : Nat.Coprime 3 r := (hr6.of_dvd_right (by decide : 3 ∣ 6)).symm
  have hc0 := (h2.pow_left 7).mul_left (h3.pow_left 7)
  apply hc0.mul_left
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  exact hmr.of_dvd_left (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)

theorem coefficient_head_period_coprime_squarefreePart {n : ℕ} (hn : 0 < n) :
    (formalCoefficientPeriodNat (smallPrimePart n * powerfulPart n)).Coprime
      (squarefreePart n) :=
  formalCoefficientPeriodNat_coprime (coefficient_head_coprime_squarefreePart hn)
    (squarefreePart_coprime_six hn)

/-- A concrete function on the finite residue classes, with the divisor
bound removed as an outer factor. No free weight G is postulated. -/
noncomputable def formalHeadResidueWeight (m : ℕ)
    (a b : ZMod (formalCoefficientPeriodNat m)) : ℂ :=
  (formalCoefficient0 (a.val : ℤ) (b.val : ℤ) m : ℂ) /
    ((m.divisors.card : ℝ) : ℂ)

theorem formalHeadResidueWeight_intCast (m : ℕ) (a b : ℤ) :
    formalHeadResidueWeight m (a : ZMod (formalCoefficientPeriodNat m))
      (b : ZMod (formalCoefficientPeriodNat m)) =
        (formalCoefficient0 a b m : ℂ) / ((m.divisors.card : ℝ) : ℂ) := by
  have hc (x : ℤ) :
      (((x : ZMod (formalCoefficientPeriodNat m)).val : ℤ)) ≡ x
        [ZMOD formalCoefficientPeriod m] := by
    rw [← intCast_formalCoefficientPeriodNat]
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  unfold formalHeadResidueWeight
  rw [formalCoefficient0_congr m (hc a) (hc b)]

theorem formalHeadResidueWeight_norm_le_one (hH : PrimeCubicHasseInput)
    {m : ℕ} (hm : 0 < m) (a b : ZMod (formalCoefficientPeriodNat m)) :
    ‖formalHeadResidueWeight m a b‖ ≤ 1 := by
  have hc : 0 < m.divisors.card :=
    Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm.ne'⟩
  have hcR : (0 : ℝ) < m.divisors.card := by exact_mod_cast hc
  unfold formalHeadResidueWeight
  rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg m.divisors.card :
      (0 : ℝ) ≤ (m.divisors.card : ℝ))]
  exact (div_le_one hcR).mpr (formalCoefficient0_abs_le_divisors hH _ _ m)

theorem formalHeadResidueWeight_reconstruct {m : ℕ} (hm : 0 < m) (a b : ℤ) :
    ((m.divisors.card : ℝ) : ℂ) *
      formalHeadResidueWeight m (a : ZMod (formalCoefficientPeriodNat m))
        (b : ZMod (formalCoefficientPeriodNat m)) = (formalCoefficient0 a b m : ℂ) := by
  have hc : 0 < m.divisors.card :=
    Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm.ne'⟩
  have hcC : ((m.divisors.card : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [formalHeadResidueWeight_intCast]
  field_simp

/-- Exact reduction of every positive coefficient to the squarefree
Jacobi object and its actual coprime periodic weight. -/
theorem formalCoefficient0_eq_periodic_head_jacobi (a b : ℤ) {n : ℕ} (hn : 0 < n) :
    (formalCoefficient0 a b n : ℂ) =
      (((smallPrimePart n * powerfulPart n).divisors.card : ℝ) : ℂ) *
        formalHeadResidueWeight (smallPrimePart n * powerfulPart n)
          (a : ZMod (formalCoefficientPeriodNat (smallPrimePart n * powerfulPart n)))
          (b : ZMod (formalCoefficientPeriodNat (smallPrimePart n * powerfulPart n))) *
            jacobiCubicCoefficient (squarefreePart n)
              (a : ZMod (squarefreePart n)) (b : ZMod (squarefreePart n)) := by
  rw [formalHeadResidueWeight_reconstruct
    (mul_pos (smallPrimePart_pos n) (powerfulPart_pos n)),
    formalCoefficient0_head_decomposition a b hn, Complex.ofReal_mul,
    formalCoefficientModel_squarefree_eq_jacobiCubic _ _ _
      (squarefreePart_squarefree n) (squarefreePart_coprime_six hn)]

/-- The additional 1/sqrt(n) in the polynomial is also split exactly;
the head divisor bound and head square root are scalar outer factors. -/
theorem formalCentralCoefficient_eq_periodic_head_jacobi (a b : ℤ)
    {n : ℕ} (hn : 0 < n) :
    (formalCoefficient0 a b n : ℂ) / (Real.sqrt n : ℂ) =
      ((((smallPrimePart n * powerfulPart n).divisors.card : ℝ) : ℂ) /
          (Real.sqrt (smallPrimePart n * powerfulPart n : ℕ) : ℂ)) *
        formalHeadResidueWeight (smallPrimePart n * powerfulPart n)
          (a : ZMod (formalCoefficientPeriodNat (smallPrimePart n * powerfulPart n)))
          (b : ZMod (formalCoefficientPeriodNat (smallPrimePart n * powerfulPart n))) *
            (jacobiCubicCoefficient (squarefreePart n)
              (a : ZMod (squarefreePart n)) (b : ZMod (squarefreePart n)) /
                (Real.sqrt (squarefreePart n) : ℂ)) := by
  have hs : Real.sqrt n = Real.sqrt (smallPrimePart n * powerfulPart n : ℕ) *
      Real.sqrt (squarefreePart n) := by
    conv_lhs => rw [← powerful_index_decomposition hn]
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  rw [formalCoefficient0_eq_periodic_head_jacobi a b hn, hs, Complex.ofReal_mul]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

#print axioms smallPrimePart_coprime_of_coprime_six
#print axioms smallPrimePart_coprime_powerfulPart
#print axioms smallPrimePart_coprime_squarefreePart
#print axioms coefficient_head_coprime_squarefreePart
#print axioms formalCoefficientModel_index_decomposition
#print axioms formalCoefficient0_index_decomposition
#print axioms formalCoefficient0_head_decomposition
#print axioms formalCoefficientPeriodNat
#print axioms intCast_formalCoefficientPeriodNat
#print axioms formalCoefficientPeriodNat_pos
#print axioms formalCoefficientPeriodNat_neZero
#print axioms squarefreePart_neZero
#print axioms formalCoefficientPeriodNat_coprime
#print axioms coefficient_head_period_coprime_squarefreePart
#print axioms formalHeadResidueWeight
#print axioms formalHeadResidueWeight_intCast
#print axioms formalHeadResidueWeight_norm_le_one
#print axioms formalHeadResidueWeight_reconstruct
#print axioms formalCoefficient0_eq_periodic_head_jacobi
#print axioms formalCentralCoefficient_eq_periodic_head_jacobi

end EllipticFirstMoment
