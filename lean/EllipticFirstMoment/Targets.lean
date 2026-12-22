import EllipticFirstMoment.Family
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Exact statement bookkeeping, NOT a proof of the main theorem.

`centralValue` is an explicit, still-unrealized input. In particular, the
raw `WeierstrassCurve.LSeries` tsum at the central point is not used as an
analytic continuation. This file contains no assumption that the target
statement holds, and no theorem named as the paper's main theorem.
-/

namespace EllipticFirstMoment

noncomputable def heightFamily (X : ℝ) : Finset ShortModel :=
  (ShortModel.family_finite X).toFinset

@[simp] theorem mem_heightFamily (X : ℝ) (E : ShortModel) :
    E ∈ heightFamily X ↔ E.InFamily X := Set.Finite.mem_toFinset _

noncomputable def centralMoment
    (centralValue : WeierstrassCurve ℚ → ℝ) (X : ℝ) : ℝ :=
  ∑ E ∈ heightFamily X, centralValue E.curve

/-- The complete epsilon statement required by `thm:first-moment`.
No instance of this proposition is proved in the current development. -/
def FirstMomentEpsilonStatement (centralValue : WeierstrassCurve ℚ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c C X₀ : ℝ,
    0 < c ∧ 0 < C ∧ 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      c * X ^ ((5 : ℝ) / 6 - ε) ≤ centralMoment centralValue X ∧
      centralMoment centralValue X ≤ C * X ^ ((5 : ℝ) / 6 + ε)

end EllipticFirstMoment
