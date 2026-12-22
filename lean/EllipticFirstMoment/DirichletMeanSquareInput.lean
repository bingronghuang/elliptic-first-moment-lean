import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The actual Dirichlet L-function on the critical line, its local
integrability, and the precise classical mean-square input.

Static draft: not yet compiled or imported by the root target.
Source for the unimplemented input: Baier--Zhao, Adv. Math. 219 (2008),
952-985, Lemma 6 with r=2, restricted to q>=1 and T>=1; it cites
Montgomery, Topics in Multiplicative Number Theory, Theorem 10.1, p. 75.
The L-function here is mathlib's constructed meromorphic continuation,
not the uncontinued Dirichlet series and not an arbitrary function.
-/

namespace EllipticFirstMoment

open Finset MeasureTheory Set
open scoped Classical

noncomputable def dirichletCriticalL {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  DirichletCharacter.LFunction χ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)

theorem dirichletCriticalL_continuous {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) : Continuous (dirichletCriticalL χ) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hs : (1 / 2 : ℂ) + (t : ℂ) * Complex.I ≠ 1 := by
    intro he
    have hre := congrArg Complex.re he
    norm_num at hre
  have hline : Continuous (fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  exact ContinuousAt.comp (f := fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)
    (x := t) (DirichletCharacter.differentiableAt_LFunction χ _ (Or.inl hs)).continuousAt
    hline.continuousAt

theorem dirichletCriticalL_sq_integrableOn {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (u v : ℝ) :
    IntegrableOn (fun t => ‖dirichletCriticalL χ t‖ ^ 2) (Set.Icc u v) :=
  ((dirichletCriticalL_continuous χ).norm.pow 2).integrableOn_Icc

/-- An explicitly unimplemented classical theorem, including all characters
and an epsilon-dependent constant selected before q and T. -/
def DirichletMeanSquareInput : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q], ∀ T : ℝ, 1 ≤ T →
      (∑ χ : DirichletCharacter ℂ q, ∫ t : ℝ in Set.Icc (-T) T,
        ‖dirichletCriticalL χ t‖ ^ 2) ≤ C * ((q : ℝ) * T) ^ (1 + η)

theorem dirichletCriticalL_fiber_moment {ι : Type*} {q : ℕ} [NeZero q]
    (s : Finset ι) (ρ : ι → DirichletCharacter ℂ q) (M : ℝ)
    (hM : ∀ χ : DirichletCharacter ℂ q,
      ((s.filter (fun i => ρ i = χ)).card : ℝ) ≤ M) (T : ℝ) :
    (∑ i ∈ s, ∫ t : ℝ in Set.Icc (-T) T, ‖dirichletCriticalL (ρ i) t‖ ^ 2) ≤
      M * ∑ χ : DirichletCharacter ℂ q, ∫ t : ℝ in Set.Icc (-T) T,
        ‖dirichletCriticalL χ t‖ ^ 2 := by
  classical
  let w : DirichletCharacter ℂ q → ℝ := fun χ =>
    ∫ t : ℝ in Set.Icc (-T) T, ‖dirichletCriticalL χ t‖ ^ 2
  have hw (χ : DirichletCharacter ℂ q) : 0 ≤ w χ :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hMnonneg : 0 ≤ M := (Nat.cast_nonneg _).trans (hM 1)
  change (∑ i ∈ s, w (ρ i)) ≤ M * ∑ χ, w χ
  calc
    _ = ∑ χ ∈ s.image ρ, ((s.filter (fun i => ρ i = χ)).card : ℝ) * w χ := by
      rw [Finset.sum_comp]
      simp only [nsmul_eq_mul]
    _ ≤ ∑ χ ∈ s.image ρ, M * w χ :=
      sum_le_sum (fun χ _ => mul_le_mul_of_nonneg_right (hM χ) (hw χ))
    _ = M * ∑ χ ∈ s.image ρ, w χ := by rw [← mul_sum]
    _ ≤ M * ∑ χ, w χ := by
      apply mul_le_mul_of_nonneg_left _ hMnonneg
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun χ _ _ => hw χ)

end EllipticFirstMoment
