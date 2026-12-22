import EllipticFirstMoment.LogUpperScalingSum
import EllipticFirstMoment.LogUpperScaleChoice
import EllipticFirstMoment.UntwistedLongSmoothedBound
import EllipticFirstMoment.RawCanonicalDualSum
import EllipticFirstMoment.UpperCoverWeight
import EllipticFirstMoment.LogTargets

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! The stronger logarithmic upper endpoint for actual central L-values.
Every polynomial mean, cutoff, deletion sum and numerical parameter
bound is supplied by a project theorem. Only named classical inputs
remain explicit. This source is not a certification until compiled. -/

namespace EllipticFirstMoment
open scoped BigOperators Classical SchwartzMap

theorem logUpperScaleChoice_proved : LogUpperScaleChoiceStatement := by
  intro D hD
  obtain ⟨C, X₀, hC, hX₀, hb⟩ := LogUpperScales.choice_bounds D hD
  exact ⟨2, C, X₀, hC, hX₀, hb⟩

theorem actual_conductor_logarithmic_v_sum
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (hGamma : ClassicalGammaVerticalLogInput) (hFE : EllipticFunctionalEquationInput)
    (hcond : EllipticArithmeticConductorInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∀ S : Finset ℕ, (∀ v ∈ S, 0 < v ∧ v.Coprime 6) →
      (∑ v ∈ S, ActualDeletedDualBound.weightedDeletedMean w (X / (v : ℝ) ^ 12) v
        (fun k E => (ellipticFEConductor E.curve : ℝ) * k /
          X ^ (2 / 3 + 1 / 1000 : ℝ)) (fun _ => 1)) ≤
        C * X ^ (5 / 6 : ℝ) * logUpperLoss X :=
  actual_conductor_logarithmic_v_sum_of_scale_bounds poisson hMS hH hMertens hGamma hFE
    hcond logUpperScaleChoice_proved w hw hw0 hc

theorem actual_centralMoment_logarithmic_upper_of_cover
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hLS : GallagherHybridLargeSieveInput) (hOLS : GallagherOrdinaryLargeSieveInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (hGamma : ClassicalGammaVerticalLogInput) (hcond : EllipticArithmeticConductorInput)
    (hAFE : EllipticAsymmetricAFEInput) (hFE : EllipticFunctionalEquationInput)
    (hN : EllipticCentralNonnegativityInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ))
    (hcover : ∀ X : ℝ, 2 ≤ X → ∀ E ∈ heightFamily X,
      1 ≤ (ActualCompactUpper.heightModelWeight w X E).re) :
    ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      centralMoment ellipticCentralValue X ≤ C * X ^ (5 / 6 : ℝ) * logUpperLoss X := by
  obtain ⟨C₀, hC₀, hfirst⟩ := formalSmoothedNonsingularSum_long_height_bound
    poisson hMS hLS hOLS hH w hc
  obtain ⟨C₁, X₀, hC₁, hX₀, hdual⟩ := actual_conductor_logarithmic_v_sum
    poisson hMS hH hMertens hGamma hFE hcond w hw hw0 hc
  refine ⟨C₀ + C₁, X₀, add_pos hC₀ hC₁, hX₀, ?_⟩
  intro X hXt
  have hX : 2 ≤ X := hX₀.trans hXt
  have hXpos : 0 < X := by linarith
  have hUpos : 0 < X ^ (2 / 3 + 1 / 1000 : ℝ) := by positivity
  obtain ⟨S, hS, hreindex⟩ := rawCanonicalDualSum_le_weightedDeletedMeans
    hFE w hw0 hc hXpos (X ^ (2 / 3 + 1 / 1000 : ℝ))
  have hbase := actual_centralMoment_le_formal_first_mean_add_dual
    hAFE hFE hH hN w hw hw0 hc hXpos hUpos (hcover X hX)
  have hraw := hfirst X (by linarith)
  have hraw' := hraw.trans
    (le_mul_of_one_le_right (by positivity) (logUpperLoss_ge_one hX))
  have hdual' := hdual X hXt S hS
  exact (hbase.trans (add_le_add le_rfl hreindex)).trans
    ((add_le_add hraw' hdual').trans_eq (by ring))

/-- The actual upper bound with the explicitly constructed covering weight. -/
theorem actual_first_moment_logarithmic_upper_loss
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hLS : GallagherHybridLargeSieveInput) (hOLS : GallagherOrdinaryLargeSieveInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (hGamma : ClassicalGammaVerticalLogInput) (hcond : EllipticArithmeticConductorInput)
    (hAFE : EllipticAsymmetricAFEInput) (hFE : EllipticFunctionalEquationInput)
    (hN : EllipticCentralNonnegativityInput) :
    ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      centralMoment ellipticCentralValue X ≤ C * X ^ (5 / 6 : ℝ) * logUpperLoss X := by
  apply actual_centralMoment_logarithmic_upper_of_cover poisson hMS hLS hOLS hH hMertens
    hGamma hcond hAFE hFE hN UpperCoverWeight.weight UpperCoverWeight.weight_real
    UpperCoverWeight.weight_nonneg UpperCoverWeight.weight_hasCompactSupport
  intro X hX
  exact UpperCoverWeight.weight_covers_heightFamily (by linarith)

/-- The displayed optimized upper theorem; no paper estimate occurs
among its hypotheses. Axiom and signature review remain mandatory. -/
theorem actual_first_moment_logarithmic_upper
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hLS : GallagherHybridLargeSieveInput) (hOLS : GallagherOrdinaryLargeSieveInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (hGamma : ClassicalGammaVerticalLogInput) (hcond : EllipticArithmeticConductorInput)
    (hAFE : EllipticAsymmetricAFEInput) (hFE : EllipticFunctionalEquationInput)
    (hN : EllipticCentralNonnegativityInput) : LogFirstMomentUpperStatement := by
  obtain ⟨C, X₀, hC, hX₀, hb⟩ := actual_first_moment_logarithmic_upper_loss
    poisson hMS hLS hOLS hH hMertens hGamma hcond hAFE hFE hN
  obtain ⟨X₁, hX₁, hlog⟩ := logUpperLoss_eventually_le_displayed
  refine ⟨C * (3 * Real.sqrt 2), max X₀ X₁, by positivity,
    hX₁.trans (le_max_right _ _), ?_⟩
  intro X hX
  have hX0 : X₀ ≤ X := (le_max_left _ _).trans hX
  have hX1 : X₁ ≤ X := (le_max_right _ _).trans hX
  have hpos : 0 < X := lt_of_lt_of_le (by linarith : 0 < X₀) hX0
  exact (hb X hX0).trans ((mul_le_mul_of_nonneg_left (hlog X hX1)
    (by positivity : 0 ≤ C * X ^ (5 / 6 : ℝ))).trans_eq (by ring))

#print axioms logUpperScaleChoice_proved
#print axioms actual_conductor_logarithmic_v_sum
#print axioms actual_centralMoment_logarithmic_upper_of_cover
#print axioms actual_first_moment_logarithmic_upper_loss
#print axioms actual_first_moment_logarithmic_upper

end EllipticFirstMoment
