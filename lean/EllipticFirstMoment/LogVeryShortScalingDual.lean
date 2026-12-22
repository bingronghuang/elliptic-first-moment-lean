import EllipticFirstMoment.LogVeryShortDual

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace EllipticFirstMoment

open scoped BigOperators Classical

/-- Arbitrary power saving for the actual very-short-length branch,
after every scaling integer, deletion index, model and prime is summed.
The nonempty condition only removes zero rows from the finite family. -/
theorem actual_veryShort_scaling_dual_arbitrary_power
    (hHasse : PrimeCubicHasseInput) (hFE : EllipticFunctionalEquationInput)
    (hTw : EllipticPrimeQuadraticTwistInput) (hMean : ClassicalPrimeProductMeanInput)
    (w : ℝ × ℝ → ℂ) (hw : Continuous w) (hw0 : ∀ z, 0 ≤ (w z).re)
    (hc : HasCompactSupport w) {ξ A : ℝ} (hξ : 0 < ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H U : ℝ, 1 ≤ H → 0 < U →
      ∀ J : Finset ℕ, (∀ v ∈ J, 0 < v ∧ v.Coprime 6) →
      ∀ s : ℕ → Finset ShortModel, (∀ v ∈ J, (s v).Nonempty) →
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
  obtain ⟨C₀, hC₀, hshort⟩ := actual_veryShort_twisted_deleted_family
    hHasse hFE hTw w hw hw0 hc (A := A + 11 / 6) hξ
  obtain ⟨K, hK, hscale⟩ := compact_scaledModelWeight_scale_le_height w hw hc
  obtain ⟨C₁, hC₁, hmean⟩ := deletionWeightProduct_mean hMean
  refine ⟨C₀ * C₁ * K, by positivity, ?_⟩
  intro H U hH hU J hJ s hnonempty hs hweight P Pv hsub hP hsmall
  have hHpos : 0 < H := by linarith
  let B := C₀ * (P.card : ℝ) * H ^ (5 / 6 - (A + 11 / 6))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hvbound (v : ℕ) (hvJ : v ∈ J) : (v : ℝ) ≤ K * H := by
    obtain ⟨E, hE⟩ := hnonempty v hvJ
    exact hscale H hHpos v (hJ v hvJ).1 E (hs v hvJ E hE).2 (hweight v hvJ E hE)
  have hpoint (v : ℕ) (hvJ : v ∈ J) :
      ‖∑ d ∈ Pv v, ∑ E ∈ (s v).filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
        ((scaledModelWeight w (H / (v : ℝ) ^ 12) E).re : ℂ) *
          actualTwistedDeletedDual E d v U‖ ≤ B * deletionWeightProduct v := by
    have hvpos : (0 : ℝ) < v := Nat.cast_pos.mpr (hJ v hvJ).1
    have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast (hJ v hvJ).1
    have hY : 0 < H / (v : ℝ) ^ 12 := by positivity
    have hYH : H / (v : ℝ) ^ 12 ≤ H := div_le_self hHpos.le (one_le_pow₀ hv1)
    have hdpoint (d : ℕ) (hd : d ∈ Pv v) :
        ‖∑ E ∈ (s v).filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
          ((scaledModelWeight w (H / (v : ℝ) ^ 12) E).re : ℂ) *
            actualTwistedDeletedDual E d v U‖ ≤
        C₀ * deletionWeightProduct v * H ^ (5 / 6 - (A + 11 / 6)) := by
      let s₀ := (s v).filter (fun E => ¬ (d : ℤ) ∣ E.discriminant)
      have hs₀ (E : ShortModel) (hE : E ∈ s₀) : E ∈ s v ∧ ¬ (d : ℤ) ∣ E.discriminant :=
        Finset.mem_filter.mp hE
      exact hshort H (H / (v : ℝ) ^ 12) hH hY hYH s₀
        (fun E hE => hs v hvJ E (hs₀ E hE).1)
        (fun E hE => hweight v hvJ E (hs₀ E hE).1)
        d v (hP d (hsub v hvJ hd)).1 (hP d (hsub v hvJ hd)).2 (hJ v hvJ).2
        (fun E hE => (hs₀ E hE).2) U hU
        (fun k hk E hE => hsmall v hvJ k hk d hd E (hs₀ E hE).1)
    have hcard : ((Pv v).card : ℝ) ≤ (P.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (hsub v hvJ))
    calc
      _ ≤ ∑ d ∈ Pv v, ‖∑ E ∈ (s v).filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
          ((scaledModelWeight w (H / (v : ℝ) ^ 12) E).re : ℂ) *
            actualTwistedDeletedDual E d v U‖ := norm_sum_le _ _
      _ ≤ ∑ _d ∈ Pv v, C₀ * deletionWeightProduct v * H ^ (5 / 6 - (A + 11 / 6)) :=
        Finset.sum_le_sum hdpoint
      _ = ((Pv v).card : ℝ) * (C₀ * deletionWeightProduct v *
          H ^ (5 / 6 - (A + 11 / 6))) := by simp
      _ ≤ (P.card : ℝ) * (C₀ * deletionWeightProduct v *
          H ^ (5 / 6 - (A + 11 / 6))) :=
        mul_le_mul_of_nonneg_right hcard
          (by have := deletionWeightProduct_nonneg v; positivity)
      _ = _ := by dsimp only [B]; ring
  have hm := hmean (K * H) (one_le_mul_of_one_le_of_one_le hK hH) J
    (fun v hv => ⟨(hJ v hv).1, hvbound v hv⟩)
  have hpow : H ^ (5 / 6 - (A + 11 / 6)) * H = H ^ (-A) := by
    calc
      _ = H ^ (5 / 6 - (A + 11 / 6)) * H ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = H ^ ((5 / 6 - (A + 11 / 6)) + 1) := (Real.rpow_add hHpos _ _).symm
      _ = _ := by congr 1; ring
  calc
    _ ≤ ∑ v ∈ J, ‖∑ d ∈ Pv v,
        ∑ E ∈ (s v).filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
          ((scaledModelWeight w (H / (v : ℝ) ^ 12) E).re : ℂ) *
            actualTwistedDeletedDual E d v U‖ := norm_sum_le _ _
    _ ≤ ∑ v ∈ J, B * deletionWeightProduct v := Finset.sum_le_sum hpoint
    _ = B * ∑ v ∈ J, deletionWeightProduct v := (Finset.mul_sum _ _ _).symm
    _ ≤ B * (C₁ * (K * H)) := mul_le_mul_of_nonneg_left hm hB
    _ = (C₀ * C₁ * K) * (P.card : ℝ) *
        (H ^ (5 / 6 - (A + 11 / 6)) * H) := by dsimp only [B]; ring
    _ = _ := by rw [hpow]

#print axioms actual_veryShort_scaling_dual_arbitrary_power

end EllipticFirstMoment
