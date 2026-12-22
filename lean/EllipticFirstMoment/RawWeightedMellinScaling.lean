import EllipticFirstMoment.RawWeightedMellinKernel
import EllipticFirstMoment.DirichletPolynomialScaling

set_option autoImplicit false

/-!
# Restoring the coefficient constant in the actual weighted Mellin integral

The constant is linear in the original bound C_b, including C_b = 0.
One common normalized sequence is chosen for the entire character family.
The finite r set, character weights, actual dyadic amplitude and phase
denominator are unchanged. The analytic premises are exactly the existing
compact-kernel proposition and the separately cited Dirichlet mean square.

Development source awaiting compilation; no enlargement of certified scope.
-/

namespace EllipticFirstMoment.RawDyadic

open MeasureTheory Set
open scoped BigOperators Classical SchwartzMap ContDiff

/-- Homogeneity of the actual weighted central integral. The constant C
and seminorm family are chosen before C_b, all coefficients and moduli. -/
theorem actualMellinKernel_weighted_vertical_bound_with_constant
    (hYoung : YoungCubicMellinKernelInput) (hMS : DirichletMeanSquareInput)
    (c₀ : ℕ) (hc₀ : 0 < c₀) (divisorPower J : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδ₁ : 2 * δ ≤ 1) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ X Y κ εH εK : ℝ, 0 ≤ X → 0 ≤ Y → κ ∈ Icc (1 : ℝ) 4 →
        (εH = 1 ∨ εH = -1) → (εK = 1 ∨ εK = -1) →
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ U V : ℝ, 0 < U → 0 < V →
      ∀ phaseDenom : ℚ, phaseDenom ≠ 0 →
      ∀ (q ℓ : ℕ) [NeZero q] [NeZero ℓ], ∀ hq : q ∣ ℓ, ℓ ≤ c₀ * q →
      ∀ P : ℝ, 1 ≤ P → ∀ ns : Finset ℕ,
        (∀ n ∈ ns, P < (n : ℝ) ∧ (n : ℝ) ≤ 2 * P) →
      ∀ C_b : ℝ, 0 ≤ C_b → ∀ a : ℕ → ℂ,
        (∀ n ∈ ns, ‖a n‖ ≤ C_b * (n.divisors.card : ℝ) ^ divisorPower) →
      ∀ s : Finset (DirichletCharacter ℂ q), ∀ ξ : DirichletCharacter ℂ ℓ,
      ∀ weight : DirichletCharacter ℂ q → ℂ, (∀ χ ∈ s, ‖weight χ‖ ≤ 1) →
      let G := weightedActualMellinIntegrand w X Y κ εH εK U V phaseDenom
        hq ns a s ξ weight
      Integrable G (volume.prod volume) ∧
      ‖∫ z : ℝ × ℝ, G z ∂(volume.prod volume)‖ ≤
        (C * C_b * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
          (1 + X + Y) ^ J) * Real.sqrt (U * V) *
          (1 + U ^ 3 / (V * |(phaseDenom : ℝ)|)) ^ (1 / 2 + 2 * δ) *
          Real.sqrt ((q : ℝ) + P) * (q : ℝ) ^ (2 * δ) * P ^ δ := by
  obtain ⟨S, C, hC, hbound⟩ := actualMellinKernel_weighted_vertical_bound
    hYoung hMS c₀ hc₀ divisorPower J hδ hδ₁
  refine ⟨S, C, hC, ?_⟩
  intro X Y κ εH εK hX hY hκ hεH hεK w U V hU hV phaseDenom hphase
    q ℓ _ _ hq hℓ P hP ns hns C_b hC_b a ha s ξ weight hweight
  obtain ⟨a₀, ha₀, hpoly⟩ :=
    exists_normalized_divisor_polynomials ns a divisorPower hC_b ha
  obtain ⟨hInt, hBound, _hFubini⟩ :=
    hbound X Y κ εH εK hX hY hκ hεH hεK w U V hU hV phaseDenom hphase
      q ℓ hq hℓ P hP ns hns a₀ ha₀ s ξ weight hweight
  let G := weightedActualMellinIntegrand w X Y κ εH εK U V phaseDenom
    hq ns a s ξ weight
  let G₀ := weightedActualMellinIntegrand w X Y κ εH εK U V phaseDenom
    hq ns a₀ s ξ weight
  have heq : G = fun z => (C_b : ℂ) * G₀ z := by
    funext z
    dsimp only [G, G₀, weightedActualMellinIntegrand]
    simp_rw [hpoly q]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χ _
    ring
  change Integrable G (volume.prod volume) ∧ _
  constructor
  · rw [heq]
    exact hInt.const_mul (C_b : ℂ)
  · change ‖∫ z : ℝ × ℝ, G z ∂(volume.prod volume)‖ ≤ _
    rw [heq, integral_const_mul, norm_mul, Complex.norm_of_nonneg hC_b]
    calc
      _ ≤ C_b *
          ((C * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
            (1 + X + Y) ^ J) * Real.sqrt (U * V) *
            (1 + U ^ 3 / (V * |(phaseDenom : ℝ)|)) ^ (1 / 2 + 2 * δ) *
            Real.sqrt ((q : ℝ) + P) * (q : ℝ) ^ (2 * δ) * P ^ δ) :=
        mul_le_mul_of_nonneg_left hBound hC_b
      _ = _ := by ring

#print axioms actualMellinKernel_weighted_vertical_bound_with_constant

end EllipticFirstMoment.RawDyadic
