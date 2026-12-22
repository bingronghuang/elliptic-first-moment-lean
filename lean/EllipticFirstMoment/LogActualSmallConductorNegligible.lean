import EllipticFirstMoment.LogActualSmallConductorSummation
import EllipticFirstMoment.LogSmallConductorDecay

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

/-! The actual signed small-conductor contribution is negligible at the
paper's logarithmic twist and scaling parameters.  The first moment is
not an input: this applies the complete model and smoothing proof chain. -/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem actual_smallConductor_small_scaling_logarithmic_negligible
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hHasse : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (hG : ClassicalGammaVerticalLogInput) (hdivisor : LogDivisorMeanInput)
    (hFE : EllipticFunctionalEquationInput) (hTw : EllipticPrimeQuadraticTwistInput)
    (hcond : EllipticArithmeticConductorInput) (hPNT : FixedModTwentyFourPNTInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ))
    (hwa : ∀ z, w z ≠ 0 → 0 < z.1) {δ ε : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) :
    ∃ H₀ : ℝ, 4 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ J : Finset ℕ,
      (∀ v ∈ J, 0 < v ∧ v.Coprime 6 ∧
        (v : ℝ) ≤ (Real.log H) ^ (11 / 18 + δ / 2)) →
      ∀ s : ℕ → Finset ShortModel, (∀ v ∈ J, ∀ E ∈ s v, E.Primitive) →
      (∀ v ∈ J, ∀ E ∈ s v, scaledModelWeight w (H / (v : ℝ) ^ 12) E ≠ 0) →
      (∀ v ∈ J, ∀ E ∈ s v,
        (conductorSquarefreePart E : ℝ) ≤ (Real.log H) ^ (1 + δ)) →
      ‖∑ v ∈ J, ∑ E ∈ s v, ((scaledModelWeight w (H / (v : ℝ) ^ 12) E).re : ℂ) *
        ∑ d ∈ (primesOneModTwentyFourDyadic ((Real.log H) ^ (1 + δ))).filter
            (fun d => v.Coprime d ∧ ¬ (d : ℤ) ∣ E.discriminant),
          actualTwistedDeletedDual E d v (H ^ (2 / 3 + 1 / 1000 : ℝ))‖ ≤
        ε * H ^ (5 / 6 : ℝ) *
          (primesOneModTwentyFourDyadic ((Real.log H) ^ (1 + δ))).card := by
  obtain ⟨C, H₁, hC, hH₁, hsum⟩ := actual_smallConductor_small_scaling_logarithmic
    poisson hMS hHasse hMertens hG hdivisor hFE hTw hcond w hw hw0 hc hwa
  obtain ⟨H₂, hH₂, hsmall⟩ := log_small_conductor_error_eventually_le hPNT hδ hδ1 hC hε
  refine ⟨max H₁ H₂, hH₁.trans (le_max_left _ _), ?_⟩
  intro H hH J hJ s hs hweight hclass
  have h₁ : H₁ ≤ H := (le_max_left _ _).trans hH
  have h₂ : H₂ ≤ H := (le_max_right _ _).trans hH
  have hHpos : 0 < H := (by norm_num : (0 : ℝ) < 4).trans_le (hH₁.trans h₁)
  obtain ⟨hD, hcard, hDheight, hWheight, herr⟩ := hsmall H h₂
  let D : ℝ := (Real.log H) ^ (1 + δ)
  let F : Finset ℕ := primesOneModTwentyFourDyadic D
  have hDnonneg : 0 ≤ D := (by norm_num : (0 : ℝ) ≤ 2).trans hD
  have hF : ∀ p ∈ F, p.Prime ∧ p % 24 = 1 ∧ D < (p : ℝ) ∧ (p : ℝ) ≤ 2 * D := by
    intro p hp
    exact (mem_primesOneModTwentyFourDyadic hDnonneg p).mp hp
  have hvbound : ∀ v ∈ J, 0 < v ∧ v.Coprime 6 ∧ (v : ℝ) ≤ H ^ (1 / 100000000 : ℝ) := by
    intro v hv
    exact ⟨(hJ v hv).1, (hJ v hv).2.1, (hJ v hv).2.2.trans hWheight⟩
  have hd := hsum H D D h₁ hD (by linarith : 1 ≤ D) hDheight F hcard hF
    J hvbound s hs hweight hclass
  let B : ℝ := (1 + Real.log (Real.log (2 * H))) *
      Real.sqrt ((F.card : ℝ) * Real.log (2 * H)) *
        ((1 + Real.log D) ^ 2 + H ^ (-(1 / 4 : ℝ)) * D * (1 + Real.log D)) +
      (F.card : ℝ) * H ^ (-(1 : ℝ))
  change C * B ≤ ε * (F.card : ℝ) at herr
  calc
    _ ≤ C * H ^ (5 / 6 : ℝ) * B := hd
    _ = H ^ (5 / 6 : ℝ) * (C * B) := by ring
    _ ≤ H ^ (5 / 6 : ℝ) * (ε * (F.card : ℝ)) :=
      mul_le_mul_of_nonneg_left herr (Real.rpow_nonneg hHpos.le _)
    _ = _ := by ring

#print axioms actual_smallConductor_small_scaling_logarithmic_negligible

end EllipticFirstMoment
