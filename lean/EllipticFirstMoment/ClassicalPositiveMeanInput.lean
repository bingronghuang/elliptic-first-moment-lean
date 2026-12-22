import EllipticFirstMoment.DeletionGrowth

set_option autoImplicit false

namespace EllipticFirstMoment

open scoped BigOperators

/-! Two generic classical summation facts, with no elliptic object or
manuscript estimate in their types. The prime-product fact follows by
nonnegative divisor expansion and absolute Euler-product convergence;
the tail fact is Abel summation of a linear summatory bound. Their exact
unformalized upstream boundary is recorded in
revision_20261222/CLASSICAL_POSITIVE_MEANS_ZH.md. -/

def ClassicalPrimeProductMeanInput : Prop :=
  ∀ (a : ℕ → ℝ) (δ A : ℝ), 0 < δ → 0 ≤ A →
    (∀ p : ℕ, p.Prime → 0 ≤ a p ∧ a p ≤ A / (p : ℝ) ^ δ) →
    ∃ C : ℝ, 0 < C ∧ ∀ W : ℝ, 1 ≤ W → ∀ S : Finset ℕ,
      (∀ n ∈ S, 0 < n ∧ (n : ℝ) ≤ W) →
      (∑ n ∈ S, ∏ p ∈ n.primeFactors, (1 + a p)) ≤ C * W

def ClassicalPositiveAbelTailInput : Prop :=
  ∀ f : ℕ → ℝ, (∀ n : ℕ, 0 ≤ f n) →
    (∃ C : ℝ, 0 < C ∧ ∀ W : ℝ, 1 ≤ W → ∀ S : Finset ℕ,
      (∀ n ∈ S, 0 < n ∧ (n : ℝ) ≤ W) → (∑ n ∈ S, f n) ≤ C * W) →
    ∀ s : ℝ, 1 < s → ∃ C : ℝ, 0 < C ∧ ∀ W : ℝ, 1 ≤ W →
      ∀ S : Finset ℕ, (∀ n ∈ S, W < (n : ℝ)) →
        (∑ n ∈ S, f n / (n : ℝ) ^ s) ≤ C * W ^ (1 - s)

end EllipticFirstMoment
