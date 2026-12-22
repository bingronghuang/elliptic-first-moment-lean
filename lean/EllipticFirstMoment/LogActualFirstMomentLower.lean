import EllipticFirstMoment.LogActualRawSignedDual
import EllipticFirstMoment.LogRawLowerAssembly
import EllipticFirstMoment.LogLowerFromSmallScaling
import EllipticFirstMoment.LowerPositiveWeight

set_option autoImplicit false
set_option maxHeartbeats 700000

/-! The actual revised lower endpoint. This development source is not
certified until its entire dependency chain and printed type have passed
the coordinated build. Every paper estimate is supplied by a project
theorem; the explicit parameters below are the named classical inputs. -/

namespace EllipticFirstMoment
open scoped SchwartzMap

theorem actual_first_moment_logarithmic_lower
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hLS : GallagherHybridLargeSieveInput) (hOLS : GallagherOrdinaryLargeSieveInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (hGamma : ClassicalGammaVerticalLogInput) (hdivisor : LogDivisorMeanInput)
    (hcond : EllipticArithmeticConductorInput) (hAFE : EllipticAsymmetricAFEInput)
    (hFE : EllipticFunctionalEquationInput) (hTw : EllipticPrimeQuadraticTwistInput)
    (hN : EllipticCentralNonnegativityInput) (hPNT : FixedModTwentyFourPNTInput)
    (hMean : ClassicalPrimeProductMeanInput) (hAbel : ClassicalPositiveAbelTailInput) :
    LogFirstMomentLowerStatement := by
  intro ε hε
  let δ : ℝ := min (ε / 10) (1 / 100)
  obtain ⟨hδ0, hδsmall, hδε⟩ := LogLowerParameters.delta_range hε
  change 0 < δ at hδ0
  change δ ≤ 1 / 100 at hδsmall
  change (9 / 2 : ℝ) * δ ≤ ε at hδε
  have hi : 0 < (fourierTwo LowerPositiveWeight.weight 0 0).re := by
    rw [fourierTwo_zero_zero_eq_integral]
    exact LowerPositiveWeight.complex_integral_re_pos
  obtain ⟨c, Y₀, hc, _, hlower⟩ := actual_smallScaling_raw_lower_logarithmic_of_dual
    poisson hMS hLS hOLS hH hMertens hGamma hcond hAFE hFE hTw hN hMean hAbel hPNT
    LowerPositiveWeight.weight LowerPositiveWeight.weight_real
    LowerPositiveWeight.weight_nonneg LowerPositiveWeight.weight_hasCompactSupport
    LowerPositiveWeight.support_first_positive hi hδ0
    (fun η hη => actual_rawTwist_dual_logarithmic_negligible
      poisson hMS hH hMertens hGamma hdivisor hFE hTw hcond hPNT hMean hAbel
      LowerPositiveWeight.weight LowerPositiveWeight.weight_real
      LowerPositiveWeight.weight_nonneg LowerPositiveWeight.weight_hasCompactSupport
      LowerPositiveWeight.support_first_positive hδ0 (by linarith only [hδsmall]) hη)
  exact actual_first_moment_log_lower_of_small_scaling hH hN hMean hPNT
    LowerPositiveWeight.weight LowerPositiveWeight.weight.continuous
    LowerPositiveWeight.weight_hasCompactSupport LowerPositiveWeight.support_first_positive
    hc hδ0 (by linarith only [hδε]) hlower

#check @actual_first_moment_logarithmic_lower
#print axioms actual_first_moment_logarithmic_lower

end EllipticFirstMoment
