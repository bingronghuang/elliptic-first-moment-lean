import EllipticFirstMoment.ClassicalLargeSieveConsequences

/-! # Large-sieve applications at every positive real dyadic length

The support is a genuine finite subset of `P < n ≤ 2P`, with real `P > 0`.
This includes lengths below one. The hybrid result includes `T = 1` by
enlarging the interval to `[-2T,2T]` before applying the classical input.
-/

namespace EllipticFirstMoment

open Finset MeasureTheory

theorem real_dyadic_subset_Icc_floor {P : ℝ} (hP : 0 < P) (s : Finset ℕ)
    (hs : ∀ n ∈ s, P < (n : ℝ) ∧ (n : ℝ) ≤ 2 * P) :
    s ⊆ Finset.Icc 1 ⌊2 * P⌋₊ := by
  intro n hn
  exact Finset.mem_Icc.mpr
    ⟨Nat.cast_pos.mp (hP.trans (hs n hn).1),
      (Nat.le_floor_iff (by positivity)).mpr (hs n hn).2⟩

/-- Even for `P < 1`, excluding zero gives at most `2P` natural indices.
The critical-line coefficient energy is therefore at most `2A²`. -/
theorem dirichletPolynomial_coefficient_energy_real {P : ℝ} (hP : 0 < P)
    (s : Finset ℕ) (hs : ∀ n ∈ s, P < (n : ℝ) ∧ (n : ℝ) ≤ 2 * P)
    (a : ℕ → ℂ) {A : ℝ} (hA : 0 ≤ A) (ha : ∀ n ∈ s, ‖a n‖ ≤ A)
    {z : ℂ} (hz : z.re = 1 / 2) :
    (∑ n ∈ s, ‖LSeries.term a z n‖ ^ 2) ≤ 2 * A ^ 2 := by
  have hcardNat : s.card ≤ ⌊2 * P⌋₊ := by
    simpa using Finset.card_le_card (real_dyadic_subset_Icc_floor hP s hs)
  have hcard : (s.card : ℝ) ≤ 2 * P :=
    (Nat.cast_le.mpr hcardNat).trans (Nat.floor_le (by positivity))
  calc
    _ ≤ ∑ _n ∈ s, A ^ 2 / P := by
      apply Finset.sum_le_sum
      intro n hn
      have hnpos : 0 < n := Nat.cast_pos.mp (hP.trans (hs n hn).1)
      rw [norm_LSeries_term_sq_of_re_half a hz hnpos]
      exact div_le_div₀ (sq_nonneg _)
        ((sq_le_sq₀ (norm_nonneg _) hA).mpr (ha n hn)) hP (hs n hn).1.le
    _ = (s.card : ℝ) * (A ^ 2 / P) := by simp
    _ ≤ (2 * P) * (A ^ 2 / P) :=
      mul_le_mul_of_nonneg_right hcard (div_nonneg (sq_nonneg _) hP.le)
    _ = 2 * A ^ 2 := by field_simp

theorem gallagher_ordinary_real_dyadic
    (hLS : GallagherOrdinaryLargeSieveInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 0 < Q → ∀ P : ℝ, 0 < P →
      ∀ χs : Finset PrimitiveCharacterLabel, IsPrimitiveCharacterRange Q χs →
      ∀ s : Finset ℕ, (∀ n ∈ s, P < (n : ℝ) ∧ (n : ℝ) ≤ 2 * P) →
      ∀ a : ℕ → ℂ, ∀ A : ℝ, 0 ≤ A → (∀ n ∈ s, ‖a n‖ ≤ A) →
      ∀ z : ℂ, z.re = 1 / 2 →
      (∑ d ∈ χs, ‖dirichletPolynomial d.2 a s z‖ ^ 2) ≤
        C * ((Q : ℝ) ^ 2 + P) * A ^ 2 := by
  obtain ⟨C, hC, hLS⟩ := hLS
  refine ⟨4 * C, by positivity, ?_⟩
  intro Q hQ P hP χs hχs s hs a A hA ha z hz
  by_cases hempty : s = ∅
  · simpa [hempty, dirichletPolynomial] using
      (show 0 ≤ (4 * C) * ((Q : ℝ) ^ 2 + P) * A ^ 2 by positivity)
  obtain ⟨n₀, hn₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  let N := ⌊2 * P⌋₊
  have hsN : s ⊆ Finset.Icc 1 N := real_dyadic_subset_Icc_floor hP s hs
  have hN : 0 < N := lt_of_lt_of_le
    (Nat.cast_pos.mp (hP.trans (hs n₀ hn₀).1)) (Finset.mem_Icc.mp (hsN hn₀)).2
  have hNR : (N : ℝ) ≤ 2 * P := Nat.floor_le (by positivity)
  have hbound := hLS Q N hQ hN χs hχs s hsN (LSeries.term a z)
  have hpoly (d : PrimitiveCharacterLabel) :
      dirichletPolynomial d.2 a s z =
        dirichletPolynomial d.2 (LSeries.term a z) s 0 := by
    simpa only [add_zero] using dirichletPolynomial_add d.2 a s z 0
  simp_rw [hpoly]
  calc
    _ ≤ C * ((Q : ℝ) ^ 2 + N) * ∑ n ∈ s, ‖LSeries.term a z n‖ ^ 2 := hbound
    _ ≤ C * ((Q : ℝ) ^ 2 + 2 * P) * (2 * A ^ 2) := by
      apply mul_le_mul
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hNR) hC.le)
        (dirichletPolynomial_coefficient_energy_real hP s hs a hA ha hz)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ ≤ C * (2 * ((Q : ℝ) ^ 2 + P)) * (2 * A ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hC.le
      nlinarith [sq_nonneg (Q : ℝ)]
    _ = _ := by ring

theorem gallagher_hybrid_real_dyadic
    (hLS : GallagherHybridLargeSieveInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 0 < Q → ∀ P T : ℝ, 0 < P → 1 ≤ T →
      ∀ χs : Finset PrimitiveCharacterLabel, IsPrimitiveCharacterRange Q χs →
      ∀ s : Finset ℕ, (∀ n ∈ s, P < (n : ℝ) ∧ (n : ℝ) ≤ 2 * P) →
      ∀ a : ℕ → ℂ, ∀ A : ℝ, 0 ≤ A → (∀ n ∈ s, ‖a n‖ ≤ A) →
      ∀ z : ℂ, z.re = 1 / 2 →
      (∑ d ∈ χs, ∫ t : ℝ in Set.Icc (-T) T,
        ‖dirichletPolynomial d.2 a s (z + (t : ℂ) * Complex.I)‖ ^ 2) ≤
        C * ((Q : ℝ) ^ 2 * T + P) * A ^ 2 := by
  obtain ⟨C, hC, hLS⟩ := hLS
  refine ⟨4 * C, by positivity, ?_⟩
  intro Q hQ P T hP hT χs hχs s hs a A hA ha z hz
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hspos : ∀ n ∈ s, 0 < n := fun n hn =>
    Nat.cast_pos.mp (hP.trans (hs n hn).1)
  have hbound := hLS Q hQ (2 * T) (by linarith) χs hχs s hspos (LSeries.term a z)
  simp_rw [← dirichletPolynomial_add] at hbound
  have hsubset : Set.Icc (-T) T ⊆ Set.Icc (-(2 * T)) (2 * T) :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  calc
    _ ≤ ∑ d ∈ χs, ∫ t : ℝ in Set.Icc (-(2 * T)) (2 * T),
        ‖dirichletPolynomial d.2 a s (z + (t : ℂ) * Complex.I)‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro d hd
      exact setIntegral_mono_set
        (dirichletPolynomial_vertical_sq_integrableOn d.2 a s z (-(2 * T)) (2 * T))
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) hsubset.eventuallySubset
    _ ≤ C * ∑ n ∈ s, ((Q : ℝ) ^ 2 * (2 * T) + n) *
        ‖LSeries.term a z n‖ ^ 2 := hbound
    _ ≤ C * ∑ n ∈ s, ((Q : ℝ) ^ 2 * (2 * T) + 2 * P) *
        ‖LSeries.term a z n‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply Finset.sum_le_sum
      intro n hn
      exact mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (hs n hn).2) (sq_nonneg _)
    _ = C * (2 * ((Q : ℝ) ^ 2 * T + P)) *
        ∑ n ∈ s, ‖LSeries.term a z n‖ ^ 2 := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ C * (2 * ((Q : ℝ) ^ 2 * T + P)) * (2 * A ^ 2) :=
      mul_le_mul_of_nonneg_left
        (dirichletPolynomial_coefficient_energy_real hP s hs a hA ha hz) (by positivity)
    _ = _ := by ring

#print axioms dirichletPolynomial_coefficient_energy_real
#print axioms gallagher_ordinary_real_dyadic
#print axioms gallagher_hybrid_real_dyadic

end EllipticFirstMoment
