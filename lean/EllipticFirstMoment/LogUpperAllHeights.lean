import EllipticFirstMoment.LogActualFirstMomentUpper

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace EllipticFirstMoment

theorem heightFamily_mono_log {X Y : ℝ} (hXY : X ≤ Y) : heightFamily X ⊆ heightFamily Y := by
  intro E hE
  obtain ⟨hΔ, hp, hh⟩ := (mem_heightFamily X E).mp hE
  exact (mem_heightFamily Y E).mpr ⟨hΔ, hp, hh.trans hXY⟩

theorem actual_centralMoment_mono_log (hN : EllipticCentralNonnegativityInput)
    {X Y : ℝ} (hXY : X ≤ Y) :
    centralMoment ellipticCentralValue X ≤ centralMoment ellipticCentralValue Y := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (heightFamily_mono_log hXY)
    (fun E hE _ => hN _ (E.curve_isElliptic ((mem_heightFamily Y E).mp hE).1))

/-- Extend the already proved eventual upper bound across the fixed
bounded-height range. This is needed for the large-scaling central tail. -/
theorem actual_first_moment_logarithmic_upper_all_ge_two
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hLS : GallagherHybridLargeSieveInput) (hOLS : GallagherOrdinaryLargeSieveInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (hGamma : ClassicalGammaVerticalLogInput) (hcond : EllipticArithmeticConductorInput)
    (hAFE : EllipticAsymmetricAFEInput) (hFE : EllipticFunctionalEquationInput)
    (hN : EllipticCentralNonnegativityInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
      centralMoment ellipticCentralValue X ≤ C * X ^ (5 / 6 : ℝ) * logUpperLoss X := by
  obtain ⟨C, X₀, hC, hX₀, hb⟩ := actual_first_moment_logarithmic_upper_loss
    poisson hMS hLS hOLS hH hMertens hGamma hcond hAFE hFE hN
  let C' := C + |centralMoment ellipticCentralValue X₀| + 1
  have hC' : 0 < C' := by dsimp [C']; positivity
  have hCC : C ≤ C' := by
    dsimp [C']
    linarith only [abs_nonneg (centralMoment ellipticCentralValue X₀)]
  refine ⟨C', hC', ?_⟩
  intro X hX
  have hX1 : 1 ≤ X := (by norm_num : (1 : ℝ) ≤ 2).trans hX
  have hX0 : 0 ≤ X := zero_le_one.trans hX1
  have hvol : 1 ≤ X ^ (5 / 6 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
  have hloss : 1 ≤ logUpperLoss X := logUpperLoss_ge_one hX
  by_cases hXX : X₀ ≤ X
  · exact (hb X hXX).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCC (Real.rpow_nonneg hX0 _)) (zero_le_one.trans hloss))
  · have hmono := actual_centralMoment_mono_log hN (le_of_not_ge hXX)
    calc
      _ ≤ centralMoment ellipticCentralValue X₀ := hmono
      _ ≤ |centralMoment ellipticCentralValue X₀| := le_abs_self _
      _ ≤ C' := by dsimp [C']; linarith only [hC]
      _ ≤ C' * (X ^ (5 / 6 : ℝ) * logUpperLoss X) :=
        le_mul_of_one_le_right hC'.le
          (by simpa only [one_mul] using mul_le_mul hvol hloss zero_le_one (zero_le_one.trans hvol))
      _ = _ := by ring

#print axioms heightFamily_mono_log
#print axioms actual_centralMoment_mono_log
#print axioms actual_first_moment_logarithmic_upper_all_ge_two

end EllipticFirstMoment
