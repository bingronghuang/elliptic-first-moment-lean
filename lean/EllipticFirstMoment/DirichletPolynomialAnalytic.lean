import EllipticFirstMoment.DirichletPolynomialMoment
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The analytic operations on the actual finite Dirichlet polynomial.
In particular, vertical shifts are absorbed into one common coefficient
sequence, with its critical-line norm proved in DirichletPolynomialMoment. -/

namespace EllipticFirstMoment

open Finset MeasureTheory Set

theorem dirichletPolynomial_add {q : ℕ} (χ : DirichletCharacter ℂ q)
    (a : ℕ → ℂ) (s : Finset ℕ) (z w : ℂ) :
    dirichletPolynomial χ a s (z + w) =
      dirichletPolynomial χ (LSeries.term a z) s w := by
  unfold dirichletPolynomial
  apply sum_congr rfl
  intro n _
  by_cases hn : n = 0
  · simp [hn]
  · simp only [LSeries.term_of_ne_zero hn]
    rw [Complex.cpow_add z w (Nat.cast_ne_zero.mpr hn)]
    ring

theorem dirichletPolynomial_continuous {q : ℕ} (χ : DirichletCharacter ℂ q)
    (a : ℕ → ℂ) (s : Finset ℕ) :
    Continuous (dirichletPolynomial χ a s) := by
  unfold dirichletPolynomial
  apply continuous_finsetSum
  intro n _
  by_cases hn : n = 0
  · simp only [hn, LSeries.term_zero]
    exact continuous_const
  · simp only [LSeries.term_of_ne_zero hn]
    exact continuous_const.div
      (continuous_const_cpow' (Nat.cast_ne_zero.mpr hn))
      (fun _ => Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn)))

theorem dirichletPolynomial_vertical_continuous {q : ℕ}
    (χ : DirichletCharacter ℂ q) (a : ℕ → ℂ) (s : Finset ℕ) (z : ℂ) :
    Continuous (fun t : ℝ => dirichletPolynomial χ a s (z + (t : ℂ) * Complex.I)) :=
  (dirichletPolynomial_continuous χ a s).comp
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))

theorem dirichletPolynomial_vertical_sq_integrableOn {q : ℕ}
    (χ : DirichletCharacter ℂ q) (a : ℕ → ℂ) (s : Finset ℕ) (z : ℂ) (u v : ℝ) :
    IntegrableOn (fun t : ℝ => ‖dirichletPolynomial χ a s
      (z + (t : ℂ) * Complex.I)‖ ^ 2) (Set.Icc u v) := by
  have hcont := ((dirichletPolynomial_vertical_continuous χ a s z).norm).pow 2
  exact hcont.integrableOn_Icc

end EllipticFirstMoment
