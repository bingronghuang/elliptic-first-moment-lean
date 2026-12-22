import EllipticFirstMoment.ActualCompactUpper

set_option autoImplicit false

/-!
# Varying-length moments at the raw-model weight normalization

The lower-bound argument uses w(a/Y^(1/3),b/Y^(1/2)). A fixed inverse
rescaling of the Schwartz function changes the existing actual height
moment to exactly this weight. The finite primitive nonsingular family,
its actual coefficients and its varying smoothing lengths are retained.
No moment bound is an input. Development source awaiting compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

noncomputable def rawHeightTestWeight (w : 𝓢(ℝ × ℝ, ℂ)) : 𝓢(ℝ × ℝ, ℂ) :=
  scaledSchwartzTwo w ((4 : ℝ) ^ (1 / 3 : ℝ))⁻¹ (Real.sqrt 27)⁻¹
    (by positivity) (by positivity)

theorem heightModelWeight_rawHeightTestWeight (w : 𝓢(ℝ × ℝ, ℂ))
    {Y : ℝ} (hY : 0 < Y) :
    ActualCompactUpper.heightModelWeight (rawHeightTestWeight w) Y =
      scaledModelWeight w Y := by
  rw [ActualCompactUpper.heightModelWeight_eq_scaled _ hY]
  funext E
  have hc : (4 : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := ne_of_gt (by positivity)
  have hd : Real.sqrt (27 : ℝ) ≠ 0 := ne_of_gt (by positivity)
  simp only [scaledModelWeight, rawHeightTestWeight, scaledSchwartzTwo_apply,
    ← mul_assoc, inv_mul_cancel₀ hc, inv_mul_cancel₀ hd, one_mul]

theorem actual_varyingLength_square_scaled_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) {η : ℝ} (hη : 0 < η)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y → ∀ V : ℝ, 0 < V →
      ∀ s : Finset ShortModel, (∀ E ∈ s, E.Primitive ∧ E.discriminant ≠ 0) →
      ∀ T : ShortModel → ℝ, (∀ E ∈ s, 0 < T E) → (∀ E ∈ s, T E ≤ V) →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      (∑ E ∈ s, (scaledModelWeight w Y E).re *
        ‖actualSmoothedPolynomial E α (T E)‖ ^ 2) ≤
        C * Y ^ (5 / 6 : ℝ) * (Y * V) ^ η *
          (1 + Y ^ (-(2 / 3 : ℝ)) * V ^ 2 + Y ^ (-(1 / 3 : ℝ)) * V +
            Y ^ (-(7 / 6 : ℝ)) * V ^ 3) := by
  have hw' : ∀ z, rawHeightTestWeight w z = ((rawHeightTestWeight w z).re : ℂ) := by
    rintro ⟨x, y⟩
    exact hw _
  have hw0' : ∀ z, 0 ≤ (rawHeightTestWeight w z).re := by
    rintro ⟨x, y⟩
    exact hw0 _
  obtain ⟨C, hC, hbound⟩ := actual_varyingLength_square_height_bound
    poisson hMS hH hη (rawHeightTestWeight w) hw' hw0'
  refine ⟨C, hC, ?_⟩
  intro Y hY V hV s hs T hT hTV α hα
  have h := hbound Y hY V hV s hs T hT hTV α hα
  change (∑ E ∈ s, (ActualCompactUpper.heightModelWeight (rawHeightTestWeight w) Y E).re *
    ‖actualSmoothedPolynomial E α (T E)‖ ^ 2) ≤ _ at h
  rw [heightModelWeight_rawHeightTestWeight w (by linarith : 0 < Y)] at h
  exact h

theorem actual_varyingLength_sqrt_scaled_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) {η : ℝ} (hη : 0 < η)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y → ∀ V : ℝ, 0 < V →
      ∀ s : Finset ShortModel, (∀ E ∈ s, E.Primitive ∧ E.discriminant ≠ 0) →
      ∀ T : ShortModel → ℝ, (∀ E ∈ s, 0 < T E) → (∀ E ∈ s, T E ≤ V) →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      Real.sqrt (∑ E ∈ s, (scaledModelWeight w Y E).re *
        ‖actualSmoothedPolynomial E α (T E)‖ ^ 2) ≤
        C * Y ^ (5 / 12 : ℝ) * (Y * (1 + V)) ^ η *
          (1 + Y ^ (-(1 / 3 : ℝ)) * V + Y ^ (-(1 / 6 : ℝ)) * Real.sqrt V +
            Y ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ)) := by
  have hw' : ∀ z, rawHeightTestWeight w z = ((rawHeightTestWeight w z).re : ℂ) := by
    rintro ⟨x, y⟩
    exact hw _
  have hw0' : ∀ z, 0 ≤ (rawHeightTestWeight w z).re := by
    rintro ⟨x, y⟩
    exact hw0 _
  obtain ⟨C, hC, hbound⟩ := actual_varyingLength_sqrt_height_bound_one_add
    poisson hMS hH hη (rawHeightTestWeight w) hw' hw0'
  refine ⟨C, hC, ?_⟩
  intro Y hY V hV s hs T hT hTV α hα
  have h := hbound Y hY V hV s hs T hT hTV α hα
  change Real.sqrt (∑ E ∈ s,
    (ActualCompactUpper.heightModelWeight (rawHeightTestWeight w) Y E).re *
      ‖actualSmoothedPolynomial E α (T E)‖ ^ 2) ≤ _ at h
  rw [heightModelWeight_rawHeightTestWeight w (by linarith : 0 < Y)] at h
  exact h

#print axioms rawHeightTestWeight
#print axioms heightModelWeight_rawHeightTestWeight
#print axioms actual_varyingLength_square_scaled_bound
#print axioms actual_varyingLength_sqrt_scaled_bound

end EllipticFirstMoment
