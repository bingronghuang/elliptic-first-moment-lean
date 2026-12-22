import EllipticFirstMoment.LogActualFirstMomentLower
import EllipticFirstMoment.LogActualFirstMomentUpper
import EllipticFirstMoment.LogConsequences

set_option autoImplicit false

/-! Joint endpoint and the unchanged PPVW application. Awaiting a
successful complete build and independent final-type audit. -/

namespace EllipticFirstMoment

section
variable
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hLS : GallagherHybridLargeSieveInput) (hOLS : GallagherOrdinaryLargeSieveInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (hGamma : ClassicalGammaVerticalLogInput) (hdivisor : LogDivisorMeanInput)
    (hcond : EllipticArithmeticConductorInput) (hAFE : EllipticAsymmetricAFEInput)
    (hFE : EllipticFunctionalEquationInput) (hTw : EllipticPrimeQuadraticTwistInput)
    (hN : EllipticCentralNonnegativityInput) (hPNT : FixedModTwentyFourPNTInput)
    (hMean : ClassicalPrimeProductMeanInput) (hAbel : ClassicalPositiveAbelTailInput)

include poisson hMS hLS hOLS hH hMertens hGamma hdivisor hcond hAFE hFE hTw hN hPNT hMean hAbel in
theorem actual_first_moment_logarithmic_statement : LogFirstMomentStatement := by
  exact ⟨actual_first_moment_logarithmic_lower
      poisson hMS hLS hOLS hH hMertens hGamma hdivisor hcond hAFE hFE hTw hN hPNT hMean hAbel,
    actual_first_moment_logarithmic_upper
      poisson hMS hLS hOLS hH hMertens hGamma hcond hAFE hFE hN⟩

universe u

include poisson hMS hLS hOLS hH hMertens hGamma hdivisor hcond hAFE hFE hTw hN hPNT hMean hAbel in
theorem actual_logarithmic_first_moment_external_sha_application
    (data : ExternalShaFamily.{u}) (BSD : Prop) (hcount : HeightFamilyCountInput)
    (hfinite : ExternalBSDFinitenessInput data BSD)
    (hPPVW : PPVWTheorem642cExternalInput data BSD) (hBSD : BSD) :
    (∀ E : PPVWModel, Finite (data.group E)) ∧ ExternalShaAverageEpsilonStatement data :=
  externalShaAverage_of_logarithmic_firstMoment data BSD hFE.continuation hcount
    (actual_first_moment_logarithmic_statement
      poisson hMS hLS hOLS hH hMertens hGamma hdivisor hcond hAFE hFE hTw hN hPNT hMean hAbel)
    hfinite hPPVW hBSD

end

#check @actual_first_moment_logarithmic_statement
#print axioms actual_first_moment_logarithmic_statement
#check @actual_logarithmic_first_moment_external_sha_application
#print axioms actual_logarithmic_first_moment_external_sha_application

end EllipticFirstMoment
