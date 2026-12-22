import EllipticFirstMoment.ClassicalLargeSieveInput
import EllipticFirstMoment.DirichletPolynomialAnalytic

/-! Proved critical-line and vertical-shift applications of the explicitly
declared classical large sieves. Neither conclusion includes the manuscript's
conductor fibers or its joint block; those require further project proofs. -/

namespace EllipticFirstMoment

open Finset MeasureTheory Set

theorem gallagher_ordinary_criticalLine
    (hLS : GallagherOrdinaryLargeSieveInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q P : ℕ, 0 < Q → 0 < P →
      ∀ χs : Finset PrimitiveCharacterLabel, IsPrimitiveCharacterRange Q χs →
      ∀ s : Finset ℕ, s ⊆ Finset.Ioc P (2 * P) →
      ∀ a : ℕ → ℂ, ∀ A : ℝ, 0 ≤ A → (∀ n ∈ s, ‖a n‖ ≤ A) →
      ∀ z : ℂ, z.re = 1 / 2 →
      (∑ d ∈ χs, ‖dirichletPolynomial d.2 a s z‖ ^ 2) ≤
        C * ((Q : ℝ) ^ 2 + 2 * P) * A ^ 2 := by
  obtain ⟨C, hC, hLS⟩ := hLS
  refine ⟨C, hC, ?_⟩
  intro Q P hQ hP χs hχs s hs a A hA ha z hz
  have hs' : s ⊆ Finset.Icc 1 (2 * P) := by
    intro n hn
    obtain ⟨hnl, hnu⟩ := Finset.mem_Ioc.mp (hs hn)
    exact Finset.mem_Icc.mpr ⟨by omega, hnu⟩
  have hbound := hLS Q (2 * P) hQ (by omega) χs hχs s hs' (LSeries.term a z)
  have hpoly (d : PrimitiveCharacterLabel) : dirichletPolynomial d.2 a s z =
      dirichletPolynomial d.2 (LSeries.term a z) s 0 := by
    simpa only [add_zero] using dirichletPolynomial_add d.2 a s z 0
  simp_rw [hpoly]
  calc
    _ ≤ C * ((Q : ℝ) ^ 2 + 2 * P) * ∑ n ∈ s, ‖LSeries.term a z n‖ ^ 2 := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hbound
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (dirichletPolynomial_coefficient_energy hP s hs a hA ha hz) (by positivity)

/-- This allows an arbitrary center `z` on the critical line. The coefficient
sequence is common to every character, and its energy is independent of `z.im`. -/
theorem gallagher_hybrid_criticalLine
    (hLS : GallagherHybridLargeSieveInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q P : ℕ, 0 < Q → 0 < P → ∀ T : ℝ, 1 < T →
      ∀ χs : Finset PrimitiveCharacterLabel, IsPrimitiveCharacterRange Q χs →
      ∀ s : Finset ℕ, s ⊆ Finset.Ioc P (2 * P) →
      ∀ a : ℕ → ℂ, ∀ A : ℝ, 0 ≤ A → (∀ n ∈ s, ‖a n‖ ≤ A) →
      ∀ z : ℂ, z.re = 1 / 2 →
      (∑ d ∈ χs, ∫ t : ℝ in Set.Icc (-T) T,
        ‖dirichletPolynomial d.2 a s (z + (t : ℂ) * Complex.I)‖ ^ 2) ≤
        C * ((Q : ℝ) ^ 2 * T + 2 * P) * A ^ 2 := by
  obtain ⟨C, hC, hLS⟩ := hLS
  refine ⟨C, hC, ?_⟩
  intro Q P hQ hP T hT χs hχs s hs a A hA ha z hz
  have hspos : ∀ n ∈ s, 0 < n := by
    intro n hn
    exact lt_trans hP (Finset.mem_Ioc.mp (hs hn)).1
  have hbound := hLS Q hQ T hT χs hχs s hspos (LSeries.term a z)
  simp_rw [dirichletPolynomial_add]
  refine hbound.trans ?_
  calc
    C * ∑ n ∈ s, ((Q : ℝ) ^ 2 * T + n) * ‖LSeries.term a z n‖ ^ 2 ≤
        C * ∑ n ∈ s, ((Q : ℝ) ^ 2 * T + 2 * P) * ‖LSeries.term a z n‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply sum_le_sum
      intro n hn
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact add_le_add le_rfl (by exact_mod_cast (Finset.mem_Ioc.mp (hs hn)).2)
    _ = C * (((Q : ℝ) ^ 2 * T + 2 * P) * ∑ n ∈ s, ‖LSeries.term a z n‖ ^ 2) := by
      rw [← mul_sum]
    _ ≤ C * (((Q : ℝ) ^ 2 * T + 2 * P) * A ^ 2) := by
      have hTpos : 0 < T := by linarith
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact mul_le_mul_of_nonneg_left
        (dirichletPolynomial_coefficient_energy hP s hs a hA ha hz) (by positivity)
    _ = _ := by ring

end EllipticFirstMoment
