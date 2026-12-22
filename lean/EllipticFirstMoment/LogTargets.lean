import EllipticFirstMoment.AnalyticCentralValue

set_option autoImplicit false

/-! Exact targets for the revised manuscript frozen on 2026-12-22.
These definitions state the stronger logarithmic bounds. They are not
proofs, nor are they introduced as assumptions for the project proof. -/

namespace EllipticFirstMoment

def LogFirstMomentUpperStatement : Prop :=
  ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
    centralMoment ellipticCentralValue X ≤
      C * X ^ (5 / 6 : ℝ) * Real.sqrt (Real.log X) * Real.log (Real.log X)

def LogFirstMomentLowerStatement : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c X₀ : ℝ, 0 < c ∧ 3 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
    c * X ^ (5 / 6 : ℝ) / (Real.log X) ^ (101 / 18 + ε : ℝ) ≤
      centralMoment ellipticCentralValue X

def LogFirstMomentStatement : Prop :=
  LogFirstMomentLowerStatement ∧ LogFirstMomentUpperStatement

def GRHFirstMomentStatement : Prop :=
  ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
    centralMoment ellipticCentralValue X ≤ C * X ^ (5 / 6 : ℝ)

end EllipticFirstMoment
