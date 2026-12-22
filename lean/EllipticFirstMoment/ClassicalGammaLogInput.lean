import EllipticFirstMoment.GammaVerticalIntegral

set_option autoImplicit false

/-! Classical uniform Gamma-line estimate, recorded as an explicit
upstream proposition rather than a project axiom. This contains no
elliptic-curve object, moment estimate, or manuscript conclusion.

The uniform bound is the standard consequence of the simple pole at zero,
the Gamma recurrence, and vertical Stirling (NIST DLMF 5.2, 5.5.1, 5.11.9).
Its exact use and the unformalized classical specialization are recorded
in revision_20261222/CLASSICAL_ANALYTIC_INPUTS_ZH.md. -/

namespace EllipticFirstMoment

open MeasureTheory

def ClassicalGammaVerticalLogInput : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
    (∫ t : ℝ, ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖) ≤
      C * (1 + Real.log (1 / σ))

end EllipticFirstMoment
