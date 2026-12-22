import EllipticFirstMoment.LogActualLargeConductorChoice
import EllipticFirstMoment.LogConductorTailSummation

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

/-- The large conductor-squareclass contribution summed over all actual
scales under consideration. The prime cardinality, logarithmic tail,
and H^(-1) truncation saving are all retained. -/
theorem actual_largeConductor_scaling_log_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hHasse : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (hGamma : ClassicalGammaVerticalLogInput) (hdivisor : LogDivisorMeanInput)
    (hFE : EllipticFunctionalEquationInput) (hTw : EllipticPrimeQuadraticTwistInput)
    (hcond : EllipticArithmeticConductorInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ K C H₀ : ℝ, 0 < K ∧ 0 < C ∧ 2 ≤ H₀ ∧ ∀ H D T : ℝ, H₀ ≤ H →
      1 ≤ D → D ≤ H ^ (1 / 100000000 : ℝ) → 1 ≤ T →
      ∀ J : Finset ℕ, (∀ v ∈ J, 0 < v ∧ v.Coprime 6 ∧ 2 ≤ H / (v : ℝ) ^ 12) →
      (∀ v ∈ J, 1 ≤ (K * H ^ (1 / 3 - 1 / 1000 : ℝ) * D ^ 2 / (v : ℝ) ^ 10) *
        H ^ (1 / 4000 : ℝ)) →
      ∀ s : ℕ → Finset ShortModel,
      (∀ v ∈ J, ∀ E ∈ s v, E.Primitive ∧ E.discriminant ≠ 0) →
      (∀ v ∈ J, ∀ E ∈ s v, scaledModelWeight w (H / (v : ℝ) ^ 12) E ≠ 0) →
      (∀ v ∈ J, ∀ E ∈ s v, T < (conductorSquarefreePart E : ℝ)) →
      ∀ P : Finset ℕ, ∀ Pv : ℕ → Finset ℕ, (∀ v ∈ J, Pv v ⊆ P) →
      (∀ d ∈ P, d.Prime ∧ d % 24 = 1 ∧ (d : ℝ) ≤ 2 * D) →
      ‖∑ v ∈ J, ∑ d ∈ Pv v, ∑ E ∈ (s v).filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
        ((scaledModelWeight w (H / (v : ℝ) ^ 12) E).re : ℂ) *
          actualTwistedDeletedDual E d v (H ^ (2 / 3 + 1 / 1000 : ℝ))‖ ≤
        C * H ^ (5 / 6 : ℝ) * (P.card : ℝ) *
          (logUpperLoss H * (Real.sqrt ((1 + Real.log T) ^ 3 / T) +
            H ^ (-(1 / 12 : ℝ)) * (1 + Real.log H) ^ 2) + H ^ (-1 : ℝ)) := by
  obtain ⟨K, C₀, H₀, hK, hC₀, hH₀, hdual⟩ := actual_largeConductor_prime_log_choice
    poisson hMS hHasse hMertens hGamma hdivisor hFE hTw hcond w hw hw0 hc
  obtain ⟨C₁, hC₁, htail⟩ := log_scaled_tail_sqrt_sum_bound
  obtain ⟨C₂, hC₂, hseries⟩ := deletionWeightProduct_rpow_sum_bound (s := 10) (by norm_num)
  refine ⟨K, C₀ * (C₁ + C₂), H₀, hK, by positivity, hH₀, ?_⟩
  intro H D T hH hD hDH hT J hJ hlarge s hs hweight hclass P Pv hsub hP
  have hH2 := hH₀.trans hH
  have hHpos : 0 < H := by linarith
  have hLoss : 0 ≤ logUpperLoss H := zero_le_one.trans (logUpperLoss_ge_one hH2)
  have hPow : 0 ≤ H ^ (5 / 6 : ℝ) := Real.rpow_nonneg hHpos.le _
  have hInv : 0 ≤ H ^ (-1 : ℝ) := Real.rpow_nonneg hHpos.le _
  have hCard : 0 ≤ (P.card : ℝ) := Nat.cast_nonneg _
  let A (v : ℕ) :=
    Real.sqrt ((H / (v : ℝ) ^ 12) ^ (5 / 6 : ℝ) / T * (1 + Real.log T) ^ 3 +
      (H / (v : ℝ) ^ 12) ^ (2 / 3 : ℝ) * (1 + Real.log (H / (v : ℝ) ^ 12)) ^ 4) *
      (H / (v : ℝ) ^ 12) ^ (5 / 12 : ℝ)
  let B (v : ℕ) := (H / (v : ℝ) ^ 12) ^ (5 / 6 : ℝ)
  let Q := Real.sqrt ((1 + Real.log T) ^ 3 / T) +
    H ^ (-(1 / 12 : ℝ)) * (1 + Real.log H) ^ 2
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hA (v : ℕ) : 0 ≤ A v := by dsimp only [A]; positivity
  have hB (v : ℕ) : 0 ≤ B v := by dsimp only [B]; positivity
  have hsumA : (∑ v ∈ J, deletionWeightProduct v * A v) ≤ C₁ * H ^ (5 / 6 : ℝ) * Q :=
    htail H T hHpos hT J (fun v hv => ⟨(hJ v hv).1, by have := (hJ v hv).2.2; linarith⟩)
  have hsumB : (∑ v ∈ J, deletionWeightProduct v * B v) ≤ C₂ * H ^ (5 / 6 : ℝ) := by
    calc
      _ = H ^ (5 / 6 : ℝ) * ∑ v ∈ J, deletionWeightProduct v * (v : ℝ) ^ (-10 : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v hv
        have hvpos : (0 : ℝ) < v := Nat.cast_pos.mpr (hJ v hv).1
        have hy : B v = H ^ (5 / 6 : ℝ) * (v : ℝ) ^ (-10 : ℝ) := by
          convert ActualDeletedDualBound.scaled_div_rpow hHpos.le hvpos 12 (5 / 6 : ℝ) using 1 <;>
            norm_num
        rw [hy]
        ring
      _ ≤ H ^ (5 / 6 : ℝ) * C₂ :=
        mul_le_mul_of_nonneg_left (hseries J (fun v hv => (hJ v hv).1)) (by positivity)
      _ = _ := by ring
  have hpoint (v : ℕ) (hvJ : v ∈ J) :
      ‖∑ d ∈ Pv v, ∑ E ∈ (s v).filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
        ((scaledModelWeight w (H / (v : ℝ) ^ 12) E).re : ℂ) *
          actualTwistedDeletedDual E d v (H ^ (2 / 3 + 1 / 1000 : ℝ))‖ ≤
      C₀ * (P.card : ℝ) *
        (logUpperLoss H * (deletionWeightProduct v * A v) +
          H ^ (-1 : ℝ) * (deletionWeightProduct v * B v)) := by
    have hb := hdual H D T hH hD hDH hT v (hJ v hvJ).1 (hJ v hvJ).2.1
      (hJ v hvJ).2.2 (hlarge v hvJ) (s v) (hs v hvJ) (hweight v hvJ)
      (hclass v hvJ) (Pv v) (fun d hd => hP d (hsub v hvJ hd))
    dsimp only at hb
    have hcard : ((Pv v).card : ℝ) ≤ (P.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (hsub v hvJ))
    apply hb.trans
    calc
      _ ≤ C₀ * deletionWeightProduct v * (P.card : ℝ) *
          (A v * logUpperLoss H + B v * H ^ (-1 : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard
          (mul_nonneg hC₀.le (deletionWeightProduct_nonneg v))) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ v ∈ J, ‖∑ d ∈ Pv v,
        ∑ E ∈ (s v).filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
          ((scaledModelWeight w (H / (v : ℝ) ^ 12) E).re : ℂ) *
            actualTwistedDeletedDual E d v (H ^ (2 / 3 + 1 / 1000 : ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ v ∈ J, C₀ * (P.card : ℝ) *
        (logUpperLoss H * (deletionWeightProduct v * A v) +
          H ^ (-1 : ℝ) * (deletionWeightProduct v * B v)) := Finset.sum_le_sum hpoint
    _ = (C₀ * (P.card : ℝ)) *
        (logUpperLoss H * (∑ v ∈ J, deletionWeightProduct v * A v) +
          H ^ (-1 : ℝ) * (∑ v ∈ J, deletionWeightProduct v * B v)) := by
      simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (C₀ * (P.card : ℝ)) *
        (logUpperLoss H * (C₁ * H ^ (5 / 6 : ℝ) * Q) +
          H ^ (-1 : ℝ) * (C₂ * H ^ (5 / 6 : ℝ))) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hsumA hLoss)
        (mul_le_mul_of_nonneg_left hsumB hInv)) (mul_nonneg hC₀.le hCard)
    _ ≤ (C₀ * (C₁ + C₂)) * H ^ (5 / 6 : ℝ) * (P.card : ℝ) *
        (logUpperLoss H * Q + H ^ (-1 : ℝ)) := by
      have h₁ : 0 ≤ C₀ * C₁ * H ^ (5 / 6 : ℝ) * (P.card : ℝ) * H ^ (-1 : ℝ) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC₀.le hC₁.le) hPow) hCard) hInv
      have h₂ : 0 ≤ C₀ * C₂ * H ^ (5 / 6 : ℝ) * (P.card : ℝ) * logUpperLoss H * Q :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC₀.le hC₂.le)
          hPow) hCard) hLoss) hQ
      apply sub_nonneg.mp
      convert add_nonneg h₁ h₂ using 1 <;> ring
    _ = _ := by rfl

#print axioms actual_largeConductor_scaling_log_bound

end EllipticFirstMoment
