import EllipticFirstMoment.ActualUpperChoice
import EllipticFirstMoment.RawCanonicalDualSum
import EllipticFirstMoment.UpperCoverWeight

set_option autoImplicit false

/-!
# The actual first-moment upper endpoint

The actual central moment is enlarged using central nonnegativity,
written as the signed formal first mean plus the explicit canonical dual
term, and reindexed by the proved primitive normalization. The manuscript
moment estimates, actual conductor lengths, full scaling sum, and choice
U=X^(2/3) then give the epsilon upper bound.

The final theorem uses the fixed library-constructed Schwartz cutoff.
Only the named classical Poisson, Dirichlet mean square, Hasse, arithmetic
conductor, asymmetric AFE, functional equation, and central nonnegativity
inputs remain. No covering-weight existence, polynomial moment, dual-sum
bound, or family-count estimate is a premise.

This is the upper half of thm:first-moment, not its lower half or the BSD
application. Source review and compilation are distinct: this source
awaits root-controlled compilation and printed-axiom review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem actual_centralMoment_upper_bound_of_cover
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hcond : EllipticArithmeticConductorInput)
    (hAFE : EllipticAsymmetricAFEInput) (hFE : EllipticFunctionalEquationInput)
    (hN : EllipticCentralNonnegativityInput) {ε : ℝ} (hε : 0 < ε)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ))
    (hcover : ∀ X : ℝ, 2 ≤ X → ∀ E ∈ heightFamily X,
      1 ≤ (ActualCompactUpper.heightModelWeight w X E).re) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
      centralMoment ellipticCentralValue X ≤ C * X ^ (5 / 6 + ε : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := actual_formal_first_mean_add_conductor_dual_upper_choice
    poisson hMS hH hcond hε w hw hw0 hc
  refine ⟨C, hC, ?_⟩
  intro X hX
  have hXpos : 0 < X := by linarith
  have hUpos : 0 < X ^ (2 / 3 : ℝ) := by positivity
  obtain ⟨R, hR, hreindex⟩ := rawCanonicalDualSum_le_weightedDeletedMeans
    hFE w hw0 hc hXpos (X ^ (2 / 3 : ℝ))
  have hbase := actual_centralMoment_le_formal_first_mean_add_dual
    hAFE hFE hH hN w hw hw0 hc hXpos hUpos (hcover X hX)
  exact hbase.trans ((add_le_add le_rfl hreindex).trans
    (hbound X hX R hR (fun _ => 1) (by intro n; norm_num)))

/-- The upper bound in thm:first-moment for the actual analytic central values.
The weight is constructed, and the constant is chosen before X. -/
theorem actual_first_moment_upper_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hcond : EllipticArithmeticConductorInput)
    (hAFE : EllipticAsymmetricAFEInput) (hFE : EllipticFunctionalEquationInput)
    (hN : EllipticCentralNonnegativityInput) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
      centralMoment ellipticCentralValue X ≤ C * X ^ (5 / 6 + ε : ℝ) := by
  apply actual_centralMoment_upper_bound_of_cover poisson hMS hH hcond hAFE hFE hN hε
    UpperCoverWeight.weight UpperCoverWeight.weight_real UpperCoverWeight.weight_nonneg
    UpperCoverWeight.weight_hasCompactSupport
  intro X hX
  exact UpperCoverWeight.weight_covers_heightFamily (by linarith)

#print axioms actual_centralMoment_upper_bound_of_cover
#print axioms actual_first_moment_upper_bound

end EllipticFirstMoment
