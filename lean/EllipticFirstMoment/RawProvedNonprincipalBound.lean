import EllipticFirstMoment.YoungCubicCompactBound
import EllipticFirstMoment.RawNonprincipalDivisorTotal

set_option autoImplicit false

/-!
# The complete nonprincipal finite block with the kernel input discharged

The independent integral proof supplies the Young kernel estimate.
The complete original block, constants, scales, support and coefficient
range, including C_b = 0, are unchanged. The ordinary Dirichlet mean
square remains an explicit upstream theorem parameter.

Development source awaiting actual compilation and axiom audit.
-/

namespace EllipticFirstMoment

open MeasureTheory Set DirichletCharacter
open scoped BigOperators Classical SchwartzMap ContDiff

theorem rawNonprincipalPointwiseBlock_complete_bound_proved
    (hMS : DirichletMeanSquareInput)
    (c₀ : ℕ) (hc₀ : 0 < c₀) (divisorPower J : ℕ) {η δ : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) (hδ₁ : 2 * δ ≤ 1) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ X Y εK : ℝ, 0 ≤ X → 0 ≤ Y → (εK = 1 ∨ εK = -1) →
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ H P K : ℝ, 0 < H → 1 ≤ P → 0 < K →
      ∀ (c c₁ : ℕ) [NeZero c], c = c₀ * c₁ → 0 < c₁ →
        c₀.Coprime c₁ → Squarefree c₁ →
      ∀ ε : ℤ, (ε = 1 ∨ ε = -1) → ∀ T : Finset ℤ, ∀ R : Finset ℕ,
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ Squarefree r ∧ r.Coprime 6) →
      ∀ C_b : ℝ, 0 ≤ C_b → ∀ b : ℕ → ℂ,
        (∀ r ∈ R, ‖b r‖ ≤ C_b * (r.divisors.card : ℝ) ^ divisorPower) →
      ∀ G : ZMod c → ZMod c → ℂ, (∀ x y, ‖G x y‖ ≤ 1) →
      ‖rawNonprincipalPointwiseBlock w X Y (ε : ℝ) εK H P K G
          (rawSignedCompleteSupport H ε) T R b‖ ≤
        ((1 / (2 * Real.pi)) ^ 2 : ℝ) *
          (C * C_b * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
            (1 + X + Y) ^ J) * (Real.sqrt H / P) *
          (1 + H ^ 3 / ((c : ℝ) * P * K ^ 2)) ^ (1 / 2 + 2 * δ) * P ^ δ *
          K * (c : ℝ) ^ (2 * η) * (16 * (c : ℝ) * K ^ 2) ^ (η + 2 * δ) *
          Real.sqrt (16 * (c : ℝ) * K ^ 2 + P) := by
  exact rawNonprincipalPointwiseBlock_complete_bound
    youngCubicMellinKernelInput_proved hMS c₀ hc₀ divisorPower J hη hδ hδ₁

#print axioms rawNonprincipalPointwiseBlock_complete_bound_proved

end EllipticFirstMoment
