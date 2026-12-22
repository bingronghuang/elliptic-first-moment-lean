import EllipticFirstMoment.CharacterMoment
import Mathlib.NumberTheory.LSeries.Basic

/-! The finite Dirichlet-polynomial moment on the actual critical line.
This completes the passage from residue orthogonality to
`raw:finite-dp-moment`, uniformly in the imaginary part. -/

namespace EllipticFirstMoment

open Finset

noncomputable def dirichletPolynomial {q : ℕ} (χ : DirichletCharacter ℂ q)
    (a : ℕ → ℂ) (s : Finset ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ s, LSeries.term (fun n => a n * χ (n : ZMod q)) z n

theorem dirichletPolynomial_eq_sum {q : ℕ} (χ : DirichletCharacter ℂ q)
    (a : ℕ → ℂ) (s : Finset ℕ) (z : ℂ) :
    dirichletPolynomial χ a s z =
      ∑ n ∈ s, LSeries.term a z n * χ (n : ZMod q) := by
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : n = 0
  · simp [hn]
  · simp only [LSeries.term_of_ne_zero hn]
    ring

theorem norm_LSeries_term_sq_of_re_half (a : ℕ → ℂ) {z : ℂ}
    (hz : z.re = 1 / 2) {n : ℕ} (hn : 0 < n) :
    ‖LSeries.term a z n‖ ^ 2 = ‖a n‖ ^ 2 / (n : ℝ) := by
  rw [LSeries.norm_term_eq, if_neg hn.ne', hz, ← Real.sqrt_eq_rpow,
    div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

theorem dirichletPolynomial_coefficient_energy {P : ℕ} (hP : 0 < P)
    (s : Finset ℕ) (hs : s ⊆ Finset.Ioc P (2 * P)) (a : ℕ → ℂ)
    {A : ℝ} (hA : 0 ≤ A) (ha : ∀ n ∈ s, ‖a n‖ ≤ A)
    {z : ℂ} (hz : z.re = 1 / 2) :
    (∑ n ∈ s, ‖LSeries.term a z n‖ ^ 2) ≤ A ^ 2 := by
  have hPR : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  have hcard : (s.card : ℝ) ≤ P := by
    exact_mod_cast (Finset.card_le_card hs).trans_eq (by
      rw [Nat.card_Ioc]
      omega)
  calc
    (∑ n ∈ s, ‖LSeries.term a z n‖ ^ 2) ≤ ∑ _n ∈ s, A ^ 2 / (P : ℝ) := by
      apply sum_le_sum
      intro n hn
      have hPn : P < n := (Finset.mem_Ioc.mp (hs hn)).1
      rw [norm_LSeries_term_sq_of_re_half a hz (lt_trans hP hPn)]
      apply div_le_div₀ (sq_nonneg _) ?_ hPR ?_
      · exact (sq_le_sq₀ (norm_nonneg _) hA).mpr (ha n hn)
      · exact_mod_cast hPn.le
    _ = (s.card : ℝ) * (A ^ 2 / (P : ℝ)) := by simp
    _ ≤ (P : ℝ) * (A ^ 2 / (P : ℝ)) :=
      mul_le_mul_of_nonneg_right hcard (div_nonneg (sq_nonneg _) hPR.le)
    _ = A ^ 2 := by field_simp

/-- The constant is explicit and independent of the imaginary part, coefficients,
modulus, dyadic length and subset of indices. -/
theorem dirichletPolynomial_moment_dyadic {q P : ℕ} [NeZero q]
    (hP : 0 < P) (s : Finset ℕ) (hs : s ⊆ Finset.Ioc P (2 * P))
    (a : ℕ → ℂ) {A : ℝ} (hA : 0 ≤ A) (ha : ∀ n ∈ s, ‖a n‖ ≤ A)
    {z : ℂ} (hz : z.re = 1 / 2) :
    (∑ χ : DirichletCharacter ℂ q, ‖dirichletPolynomial χ a s z‖ ^ 2) ≤
      3 * ((q : ℝ) + P) * A ^ 2 := by
  have hsr : s ⊆ Finset.range (2 * P + 1) := by
    intro n hn
    exact Finset.mem_range.mpr (by have := (Finset.mem_Ioc.mp (hs hn)).2; omega)
  have hcoeff : ((q + (2 * P + 1) : ℕ) : ℝ) ≤ 3 * ((q : ℝ) + P) := by
    have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    exact_mod_cast (show q + (2 * P + 1) ≤ 3 * (q + P) by omega)
  simp_rw [dirichletPolynomial_eq_sum]
  calc
    _ ≤ ((q + (2 * P + 1) : ℕ) : ℝ) *
        ∑ n ∈ s, ‖LSeries.term a z n‖ ^ 2 :=
      dirichlet_character_moment_range_le s (2 * P + 1) hsr (LSeries.term a z)
    _ ≤ ((q + (2 * P + 1) : ℕ) : ℝ) * A ^ 2 :=
      mul_le_mul_of_nonneg_left
        (dirichletPolynomial_coefficient_energy hP s hs a hA ha hz) (by positivity)
    _ ≤ 3 * ((q : ℝ) + P) * A ^ 2 :=
      mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)

end EllipticFirstMoment
