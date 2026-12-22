import EllipticFirstMoment.LogDualScaleRanges
import EllipticFirstMoment.LogVeryShortRows

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace EllipticFirstMoment

open scoped BigOperators Classical

/-- The short-length branch for any previously chosen positive length
constant K. A separate valid support constant is absorbed into H^(1/8000).
Thus no identification of existential constants is assumed. -/
theorem actual_short_scaling_support_arbitrary_power
    (hHasse : PrimeCubicHasseInput) (hFE : EllipticFunctionalEquationInput)
    (hTw : EllipticPrimeQuadraticTwistInput) (hcond : EllipticArithmeticConductorInput)
    (hMean : ClassicalPrimeProductMeanInput)
    (w : ℝ × ℝ → ℂ) (hw : Continuous w) (hw0 : ∀ z, 0 ≤ (w z).re)
    (hc : HasCompactSupport w) (K : ℝ) (hK : 0 < K) (A : ℝ) :
    ∃ C H₀ : ℝ, 0 < C ∧ 4 ≤ H₀ ∧ ∀ H D : ℝ, H₀ ≤ H → 0 < D →
      ∀ J : Finset ℕ, (∀ v ∈ J, 0 < v ∧ v.Coprime 6) →
      (∀ v ∈ J, (K * H ^ (1 / 3 - 1 / 1000 : ℝ) * D ^ 2 / (v : ℝ) ^ 10) *
        H ^ (1 / 4000 : ℝ) ≤ 1) →
      ∀ s : ℕ → Finset ShortModel,
      (∀ v ∈ J, ∀ E ∈ s v, E.Primitive ∧ E.discriminant ≠ 0) →
      (∀ v ∈ J, ∀ E ∈ s v, scaledModelWeight w (H / (v : ℝ) ^ 12) E ≠ 0) →
      ∀ P : Finset ℕ, ∀ Pv : ℕ → Finset ℕ, (∀ v ∈ J, Pv v ⊆ P) →
      (∀ d ∈ P, d.Prime ∧ d % 24 = 1 ∧ (d : ℝ) ≤ 2 * D) →
      ‖∑ v ∈ J, ∑ d ∈ Pv v, ∑ E ∈ (s v).filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
        ((scaledModelWeight w (H / (v : ℝ) ^ 12) E).re : ℂ) *
          actualTwistedDeletedDual E d v (H ^ (2 / 3 + 1 / 1000 : ℝ))‖ ≤
        C * (P.card : ℝ) * H ^ (-A) := by
  obtain ⟨S, hS, hlength⟩ := actualDeletedCovarianceTwistScale_on_support hcond w hw hc
  obtain ⟨H₀, hH₀, hrange⟩ := log_dual_constants_eventually K S hK
  obtain ⟨C, hC, hshort⟩ := actual_veryShort_scaling_dual_arbitrary_power_any
    hHasse hFE hTw hMean w hw hw0 hc (ξ := 1 / 8000) (A := A) (by norm_num)
  refine ⟨C, H₀, hC, hH₀, ?_⟩
  intro H D hH hD J hJ hsmall s hs hweight P Pv hsub hP
  have hH4 := hH₀.trans hH
  have hHpos : 0 < H := by linarith
  have hU : 0 < H ^ (2 / 3 + 1 / 1000 : ℝ) := by positivity
  have hratio := (hrange H hH).2
  apply hshort H (H ^ (2 / 3 + 1 / 1000 : ℝ)) (by linarith) hU
    J hJ s hs hweight P Pv hsub (fun d hd => ⟨(hP d hd).1, (hP d hd).2.1⟩)
  intro v hv k hk d hd E hE
  have hvpos : (0 : ℝ) < v := Nat.cast_pos.mpr (hJ v hv).1
  have hdP : d ∈ P := hsub v hv hd
  have hl := (hlength H (H ^ (2 / 3 + 1 / 1000 : ℝ)) D hHpos hU hD
    v (hJ v hv).1 k hk d (hP d hdP).1.pos (hP d hdP).2.2
    E (hs v hv E hE).2 (hweight v hv E hE)).2
  rw [log_dual_length_identity hHpos] at hl
  exact (mul_le_mul_of_nonneg_right hl (by positivity)).trans
    (log_short_scale_change_constant hHpos hK hS.le hvpos hratio (hsmall v hv))

#print axioms actual_short_scaling_support_arbitrary_power

end EllipticFirstMoment
