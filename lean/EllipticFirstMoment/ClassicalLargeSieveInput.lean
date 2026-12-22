import EllipticFirstMoment.DirichletPolynomialMoment
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Explicit, unimplemented classical large-sieve inputs.

Source: P. X. Gallagher, A large sieve density estimate near sigma=1,
Invent. Math. 11 (1970), 329-339, p. 332, Lemma 3 (14) and Theorem 3 (15).
These propositions are parameters, not project axioms or proved theorems.
They contain no elliptic-curve family, conductor fiber, additional period,
Gauss weight, Mellin kernel, or conclusion of the present manuscript.

The arbitrary finite subsets of primitive characters are the subset form
of Gallagher's nonnegative sums. The hybrid convention uses `n^(-it)`;
it is the original `n^(it)` after reflection of the symmetric interval.
The original strict range `T > 1` is retained.
-/

namespace EllipticFirstMoment

open Finset MeasureTheory Set

abbrev PrimitiveCharacterLabel := Σ q : ℕ, DirichletCharacter ℂ q

def IsPrimitiveCharacterRange (Q : ℕ) (χs : Finset PrimitiveCharacterLabel) : Prop :=
  ∀ d ∈ χs, 0 < d.1 ∧ d.1 ≤ Q ∧ d.2.IsPrimitive

/-- The restricted interval `[1,N]` instance of Gallagher, Lemma 3 (14).
Existence of this absolute constant is not proved in this project. -/
def GallagherOrdinaryLargeSieveInput : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ Q N : ℕ, 0 < Q → 0 < N →
    ∀ χs : Finset PrimitiveCharacterLabel, IsPrimitiveCharacterRange Q χs →
    ∀ s : Finset ℕ, s ⊆ Finset.Icc 1 N → ∀ a : ℕ → ℂ,
      (∑ d ∈ χs, ‖dirichletPolynomial d.2 a s 0‖ ^ 2) ≤
        C * ((Q : ℝ) ^ 2 + N) * ∑ n ∈ s, ‖a n‖ ^ 2

/-- Gallagher, Theorem 3 (15), for a finite Dirichlet polynomial.
Existence of this absolute constant is not proved in this project. -/
def GallagherHybridLargeSieveInput : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 0 < Q → ∀ T : ℝ, 1 < T →
    ∀ χs : Finset PrimitiveCharacterLabel, IsPrimitiveCharacterRange Q χs →
    ∀ s : Finset ℕ, (∀ n ∈ s, 0 < n) → ∀ a : ℕ → ℂ,
      (∑ d ∈ χs, ∫ t : ℝ in Set.Icc (-T) T,
        ‖dirichletPolynomial d.2 a s ((t : ℂ) * Complex.I)‖ ^ 2) ≤
      C * ∑ n ∈ s, ((Q : ℝ) ^ 2 * T + n) * ‖a n‖ ^ 2

end EllipticFirstMoment
