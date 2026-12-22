import EllipticFirstMoment.SmallPrimeLocalPeriodicity

/-!
# Periodic extensions and the small-prime primitivity indicator

The extension is defined by the finite selected reduction for every
integer pair. Its agreement with the actual local factor is asserted only
on primitive nonsingular pairs and proved from the preceding comparison.
The common modulus for the factors at two and three is 2^7 * 3^7.
-/

namespace EllipticFirstMoment.SmallPrime

open WeierstrassCurve Polynomial

noncomputable def extendedLocalPolynomial (p : ℕ) [NeZero p] (a b : ℤ) : ℤ[X] :=
  finiteReductionPolynomial p (weierstrassCoefficient (selectedCurve p a b))

noncomputable def extendedLocalPowerSeries (p : ℕ) [NeZero p] (a b : ℤ) : PowerSeries ℤ :=
  PowerSeries.invOfUnit (extendedLocalPolynomial p a b) 1

noncomputable def extendedLocalCoefficient (p : ℕ) [NeZero p] (a b : ℤ) (j : ℕ) : ℤ :=
  PowerSeries.coeff j (extendedLocalPowerSeries p a b)

theorem extendedLocalPolynomial_congr {p : ℕ} [NeZero p] {a b a' b' : ℤ}
    (ha : a ≡ a' [ZMOD (p : ℤ) ^ 7]) (hb : b ≡ b' [ZMOD (p : ℤ) ^ 7]) :
    extendedLocalPolynomial p a b = extendedLocalPolynomial p a' b' := by
  unfold extendedLocalPolynomial
  rw [selectedCurve_congr (Nat.pos_of_ne_zero (NeZero.ne p)) ha hb]

theorem extendedLocalPowerSeries_congr {p : ℕ} [NeZero p] {a b a' b' : ℤ}
    (ha : a ≡ a' [ZMOD (p : ℤ) ^ 7]) (hb : b ≡ b' [ZMOD (p : ℤ) ^ 7]) :
    extendedLocalPowerSeries p a b = extendedLocalPowerSeries p a' b' := by
  unfold extendedLocalPowerSeries
  rw [extendedLocalPolynomial_congr ha hb]

theorem extendedLocalCoefficient_congr {p : ℕ} [NeZero p] {a b a' b' : ℤ}
    (ha : a ≡ a' [ZMOD (p : ℤ) ^ 7]) (hb : b ≡ b' [ZMOD (p : ℤ) ^ 7]) (j : ℕ) :
    extendedLocalCoefficient p a b j = extendedLocalCoefficient p a' b' j := by
  unfold extendedLocalCoefficient
  rw [extendedLocalPowerSeries_congr ha hb]

variable {p : ℕ} [Fact p.Prime]

theorem actual_localPowerSeries_eq_extended (a b : ℤ) (hp : p = 2 ∨ p = 3)
    (hprim : PrimitiveAt p a b) (hΔ : (padicShortCurve (p := p) a b).Δ ≠ 0) :
    (padicShortCurve (p := p) a b).localPowerSeries ℤ_[p] =
      extendedLocalPowerSeries p a b := by
  unfold WeierstrassCurve.localPowerSeries extendedLocalPowerSeries extendedLocalPolynomial
  rw [localPolynomial_eq_selected_finite_data a b hp hprim hΔ]

theorem padicShortCurve_discriminant (a b : ℤ) :
    (padicShortCurve (p := p) a b).Δ =
      -16 * (4 * (a : ℚ_[p]) ^ 3 + 27 * (b : ℚ_[p]) ^ 2) := by
  simp only [padicShortCurve, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
  ring

theorem padicShortCurve_nonsingular (a b : ℤ) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (padicShortCurve (p := p) a b).Δ ≠ 0 := by
  rw [padicShortCurve_discriminant]
  have hc : 4 * (a : ℚ_[p]) ^ 3 + 27 * (b : ℚ_[p]) ^ 2 ≠ 0 := by
    exact_mod_cast hΔ
  exact mul_ne_zero (by norm_num) hc

theorem nonsingular_lift_realizes_extended_factor (a b : ℤ) (hp : p = 2 ∨ p = 3)
    (hprim : PrimitiveAt p a b) :
    ∃ b' : ℤ, b' ≡ b [ZMOD (p : ℤ) ^ 7] ∧
      4 * a ^ 3 + 27 * b' ^ 2 ≠ 0 ∧ PrimitiveAt p a b' ∧
      (padicShortCurve (p := p) a b').localPowerSeries ℤ_[p] =
        extendedLocalPowerSeries p a b := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨b', hb', hΔ'⟩ := nonsingular_lift (pow_ne_zero 7 hp0) a b
  have hprim' := (primitiveAt_congr (Int.ModEq.refl a) hb'.symm).mp hprim
  refine ⟨b', hb', hΔ', hprim', ?_⟩
  rw [actual_localPowerSeries_eq_extended a b' hp hprim'
    (padicShortCurve_nonsingular a b' hΔ')]
  exact extendedLocalPowerSeries_congr (Int.ModEq.refl a) hb'

def smallPrimePeriod : ℤ := (2 : ℤ) ^ 7 * (3 : ℤ) ^ 7

noncomputable def smallKappa (a b : ℤ) : ℤ := by
  classical
  exact if PrimitiveAt 2 a b ∧ PrimitiveAt 3 a b then 1 else 0

noncomputable def smallArithmeticFactor (a b : ℤ) (j₂ j₃ : ℕ) : ℤ :=
  smallKappa a b * extendedLocalCoefficient 2 a b j₂ * extendedLocalCoefficient 3 a b j₃

theorem smallKappa_congr {a b a' b' : ℤ}
    (ha : a ≡ a' [ZMOD smallPrimePeriod]) (hb : b ≡ b' [ZMOD smallPrimePeriod]) :
    smallKappa a b = smallKappa a' b' := by
  classical
  have h2 : (2 : ℤ) ^ 7 ∣ smallPrimePeriod := dvd_mul_right _ _
  have h3 : (3 : ℤ) ^ 7 ∣ smallPrimePeriod := dvd_mul_left _ _
  have hiff : (PrimitiveAt 2 a b ∧ PrimitiveAt 3 a b) ↔
      (PrimitiveAt 2 a' b' ∧ PrimitiveAt 3 a' b') :=
    and_congr (primitiveAt_congr (p := 2) (ha.of_dvd h2) (hb.of_dvd h2))
      (primitiveAt_congr (p := 3) (ha.of_dvd h3) (hb.of_dvd h3))
  by_cases hp : PrimitiveAt 2 a b ∧ PrimitiveAt 3 a b
  · have hp' := hiff.mp hp
    simp only [smallKappa, hp, hp', ite_true]
  · have hp' : ¬ (PrimitiveAt 2 a' b' ∧ PrimitiveAt 3 a' b') :=
      fun h => hp (hiff.mpr h)
    simp only [smallKappa, hp, hp', ite_false]

theorem smallArithmeticFactor_congr {a b a' b' : ℤ}
    (ha : a ≡ a' [ZMOD smallPrimePeriod]) (hb : b ≡ b' [ZMOD smallPrimePeriod])
    (j₂ j₃ : ℕ) : smallArithmeticFactor a b j₂ j₃ = smallArithmeticFactor a' b' j₂ j₃ := by
  have h2 : (2 : ℤ) ^ 7 ∣ smallPrimePeriod := dvd_mul_right _ _
  have h3 : (3 : ℤ) ^ 7 ∣ smallPrimePeriod := dvd_mul_left _ _
  rw [smallArithmeticFactor, smallArithmeticFactor, smallKappa_congr ha hb,
    extendedLocalCoefficient_congr (p := 2) (ha.of_dvd h2) (hb.of_dvd h2),
    extendedLocalCoefficient_congr (p := 3) (ha.of_dvd h3) (hb.of_dvd h3)]

#print axioms extendedLocalPolynomial_congr
#print axioms extendedLocalPowerSeries_congr
#print axioms extendedLocalCoefficient_congr
#print axioms actual_localPowerSeries_eq_extended
#print axioms padicShortCurve_discriminant
#print axioms padicShortCurve_nonsingular
#print axioms nonsingular_lift_realizes_extended_factor
#print axioms smallKappa_congr
#print axioms smallArithmeticFactor_congr

end EllipticFirstMoment.SmallPrime
