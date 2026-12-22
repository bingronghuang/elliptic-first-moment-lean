import EllipticFirstMoment.LogVeryShortScalingDual

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace EllipticFirstMoment

open scoped BigOperators Classical

/-- Empty rows are removed by a finite identity, so the very short bound
applies to arbitrary model subfamilies, including conductor filters. -/
theorem actual_veryShort_scaling_dual_arbitrary_power_any
    (hHasse : PrimeCubicHasseInput) (hFE : EllipticFunctionalEquationInput)
    (hTw : EllipticPrimeQuadraticTwistInput) (hMean : ClassicalPrimeProductMeanInput)
    (w : ℝ × ℝ → ℂ) (hw : Continuous w) (hw0 : ∀ z, 0 ≤ (w z).re)
    (hc : HasCompactSupport w) {ξ A : ℝ} (hξ : 0 < ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H U : ℝ, 1 ≤ H → 0 < U →
      ∀ J : Finset ℕ, (∀ v ∈ J, 0 < v ∧ v.Coprime 6) →
      ∀ s : ℕ → Finset ShortModel,
      (∀ v ∈ J, ∀ E ∈ s v, E.Primitive ∧ E.discriminant ≠ 0) →
      (∀ v ∈ J, ∀ E ∈ s v, scaledModelWeight w (H / (v : ℝ) ^ 12) E ≠ 0) →
      ∀ P : Finset ℕ, ∀ Pv : ℕ → Finset ℕ, (∀ v ∈ J, Pv v ⊆ P) →
      (∀ d ∈ P, d.Prime ∧ d % 24 = 1) →
      (∀ v ∈ J, ∀ k ∈ (EulerDeletion.radical v ^ 2).divisors,
        ∀ d ∈ Pv v, ∀ E ∈ s v,
        (actualDeletedCovarianceScale E k U * (d : ℝ) ^ 2) * H ^ ξ ≤ 1) →
      ‖∑ v ∈ J, ∑ d ∈ Pv v, ∑ E ∈ (s v).filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
        ((scaledModelWeight w (H / (v : ℝ) ^ 12) E).re : ℂ) *
          actualTwistedDeletedDual E d v U‖ ≤ C * (P.card : ℝ) * H ^ (-A) := by
  obtain ⟨C, hC, hb⟩ := actual_veryShort_scaling_dual_arbitrary_power
    hHasse hFE hTw hMean w hw hw0 hc (A := A) hξ
  refine ⟨C, hC, ?_⟩
  intro H U hH hU J hJ s hs hweight P Pv hsub hP hsmall
  let J₀ := J.filter (fun v => (s v).Nonempty)
  have hJ₀ (v : ℕ) (hv : v ∈ J₀) : v ∈ J ∧ (s v).Nonempty := Finset.mem_filter.mp hv
  have heq : (∑ v ∈ J₀, ∑ d ∈ Pv v,
      ∑ E ∈ (s v).filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
        ((scaledModelWeight w (H / (v : ℝ) ^ 12) E).re : ℂ) * actualTwistedDeletedDual E d v U) =
      ∑ v ∈ J, ∑ d ∈ Pv v,
      ∑ E ∈ (s v).filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
        ((scaledModelWeight w (H / (v : ℝ) ^ 12) E).re : ℂ) * actualTwistedDeletedDual E d v U := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro v hv hvnot
    have hn : ¬ (s v).Nonempty := by
      intro h
      exact hvnot (Finset.mem_filter.mpr ⟨hv, h⟩)
    have he : s v = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp only [he, Finset.filter_empty, Finset.sum_empty, Finset.sum_const_zero]
  rw [← heq]
  exact hb H U hH hU J₀ (fun v hv => hJ v (hJ₀ v hv).1) s
    (fun v hv => (hJ₀ v hv).2)
    (fun v hv E hE => hs v (hJ₀ v hv).1 E hE)
    (fun v hv E hE => hweight v (hJ₀ v hv).1 E hE) P Pv
    (fun v hv => hsub v (hJ₀ v hv).1) hP
    (fun v hv k hk d hd E hE => hsmall v (hJ₀ v hv).1 k hk d hd E hE)

#print axioms actual_veryShort_scaling_dual_arbitrary_power_any

end EllipticFirstMoment
