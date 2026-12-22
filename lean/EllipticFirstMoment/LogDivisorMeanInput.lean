import EllipticFirstMoment.TailSmallDivisor

set_option autoImplicit false

/-!
# Classical divisor means used by logarithmic estimates

These are explicit, unproved classical inputs, not new Lean axioms.
They involve only the ordinary divisor function on integers, never an
elliptic curve, a conductor, a norm equation or a manuscript tail bound.

The squarefree estimates follow from tau(r)^2 = d_4(r) on squarefree r;
the cube estimate from tau(q*n^3) <= tau(q)*d_4(n); the last two from
the standard d_2 mean. Weighted forms are partial summation. The source
and the exact finite-set adaptations are recorded in LOG_DIVISOR_INPUTS_ZH.md.
Awaiting root-controlled compilation and source audit.
-/

namespace EllipticFirstMoment

open scoped BigOperators

structure LogDivisorMeanInput : Prop where
  squarefree_sum : ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 1 ≤ Z → ∀ R : Finset ℕ,
    (∀ r ∈ R, 0 < r ∧ (r : ℝ) ≤ Z ∧ Squarefree r) →
    (∑ r ∈ R, (r.divisors.card : ℝ) ^ 2) ≤ C * Z * (1 + Real.log Z) ^ 3
  squarefree_tail : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T → ∀ R : Finset ℕ,
    (∀ r ∈ R, T < (r : ℝ) ∧ Squarefree r) →
    (∑ r ∈ R, (r.divisors.card : ℝ) ^ 2 / (r : ℝ) ^ 2) ≤
      C / T * (1 + Real.log T) ^ 3
  cube_sum : ∀ q : ℕ, 0 < q → ∃ C : ℝ, 0 < C ∧
    ∀ A : ℝ, 1 ≤ A → ∀ S : Finset ℤ,
    (∀ a ∈ S, a ≠ 0 ∧ |(a : ℝ)| ≤ A) →
    (∑ a ∈ S, ((q * a.natAbs ^ 3).divisors.card : ℝ)) ≤
      C * A * (1 + Real.log A) ^ 3
  divisor_sum : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T → ∀ R : Finset ℕ,
    (∀ r ∈ R, 0 < r ∧ (r : ℝ) ≤ T) →
    (∑ r ∈ R, (r.divisors.card : ℝ)) ≤ C * T * (1 + Real.log T)
  divisor_harmonic : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T → ∀ R : Finset ℕ,
    (∀ r ∈ R, 0 < r ∧ (r : ℝ) ≤ T) →
    (∑ r ∈ R, (r.divisors.card : ℝ) / (r : ℝ)) ≤ C * (1 + Real.log T) ^ 2

end EllipticFirstMoment
