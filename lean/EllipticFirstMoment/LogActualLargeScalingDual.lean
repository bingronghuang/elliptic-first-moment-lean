import EllipticFirstMoment.LogActualCompactDual
import EllipticFirstMoment.LogIndividualParameters

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! The large-scaling dual with exact W^(-9) loss. All sums below are
over actual primitive models, actual prime twists and actual deleted
dual series. Classical positive means enter only through the generic
deletion-product tail. Awaiting coordinated compilation. -/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem actual_compact_prime_log_choice
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hHasse : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (hGamma : ClassicalGammaVerticalLogInput) (hFE : EllipticFunctionalEquationInput)
    (hTw : EllipticPrimeQuadraticTwistInput) (hcond : EllipticArithmeticConductorInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ K C H₀ : ℝ, 0 < K ∧ 0 < C ∧ 2 ≤ H₀ ∧ ∀ H D : ℝ, H₀ ≤ H →
      1 ≤ D → D ≤ H ^ (1 / 100000000 : ℝ) →
      ∀ v : ℕ, 0 < v → v.Coprime 6 → 2 ≤ H / (v : ℝ) ^ 12 →
      1 ≤ (K * H ^ (1 / 3 - 1 / 1000 : ℝ) * D ^ 2 / (v : ℝ) ^ 10) *
        H ^ (1 / 4000 : ℝ) →
      ∀ s : Finset ShortModel, (∀ E ∈ s, E.Primitive ∧ E.discriminant ≠ 0) →
      (∀ E ∈ s, scaledModelWeight w (H / (v : ℝ) ^ 12) E ≠ 0) →
      ∀ P : Finset ℕ,
      (∀ d ∈ P, d.Prime ∧ d % 24 = 1 ∧ (d : ℝ) ≤ 2 * D) →
      ‖∑ d ∈ P, ∑ E ∈ s.filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
        ((scaledModelWeight w (H / (v : ℝ) ^ 12) E).re : ℂ) *
          actualTwistedDeletedDual E d v (H ^ (2 / 3 + 1 / 1000 : ℝ))‖ ≤
        C * deletionWeightProduct v * (P.card : ℝ) *
          (H / (v : ℝ) ^ 12) ^ (5 / 6 : ℝ) * logUpperLoss H := by
  obtain ⟨K, hK, hlength⟩ := actualDeletedCovarianceTwistScale_on_support
    hcond w w.continuous hc
  obtain ⟨C₀, hC₀, hdual⟩ := actual_compact_twisted_deleted_log_mean
    poisson hMS hHasse hMertens hGamma hFE hTw w hw hw0 hc
    (κ := 1 / 100000) (by norm_num) 2
  obtain ⟨C₁, H₀, hC₁, hH₀, hchoice⟩ := log_individual_choice_bounds K hK
  refine ⟨K, C₀ * C₁, H₀, hK, mul_pos hC₀ hC₁, hH₀, ?_⟩
  intro H D hH hD hDH v hv hv6 hY hlarge s hs hweight P hP
  let Y := H / (v : ℝ) ^ 12
  let U := H ^ (2 / 3 + 1 / 1000 : ℝ)
  let V := K * H ^ (1 / 3 - 1 / 1000 : ℝ) * D ^ 2 / (v : ℝ) ^ 10
  let R := max 2 (V * H ^ (1 / 4000 : ℝ))
  have hH2 := hH₀.trans hH
  have hHpos : 0 < H := by linarith
  have hDpos : 0 < D := by linarith
  have hvpos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hU : 0 < U := by dsimp only [U]; positivity
  have hV : 0 < V := by dsimp only [V]; positivity
  obtain ⟨hR, hVB, hb⟩ := hchoice H D hH hD hDH v hv hY hlarge
  have hpoint (d : ℕ) (hdP : d ∈ P) :
      ‖∑ E ∈ s.filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
        ((scaledModelWeight w Y E).re : ℂ) * actualTwistedDeletedDual E d v U‖ ≤
      (C₀ * C₁) * deletionWeightProduct v * Y ^ (5 / 6 : ℝ) * logUpperLoss H := by
    let s₀ := s.filter (fun E => ¬ (d : ℤ) ∣ E.discriminant)
    have hs₀ (E : ShortModel) (hE : E ∈ s₀) : E ∈ s ∧ ¬ (d : ℤ) ∣ E.discriminant :=
      Finset.mem_filter.mp hE
    have hscale (k : ℕ) (hk : k ∈ (EulerDeletion.radical v ^ 2).divisors)
        (E : ShortModel) (hE : E ∈ s₀) :
        actualDeletedCovarianceScale E k U * (d : ℝ) ^ 2 ≤ V := by
      have hh := (hlength H U D hHpos hU hDpos v hv k hk d (hP d hdP).1.pos
        (hP d hdP).2.2 E (hs E (hs₀ E hE).1).2 (hweight E (hs₀ E hE).1)).2
      simpa only [U, log_dual_length_identity hHpos] using hh
    have hh := hdual H Y R hH2 hY hR s₀ (fun E hE => hs E (hs₀ E hE).1)
      (fun E hE => hweight E (hs₀ E hE).1) d v (hP d hdP).1 (hP d hdP).2.1 hv6
      (fun E hE => (hs₀ E hE).2) U V hU hV hVB hscale
    apply hh.trans
    have hh' := mul_le_mul_of_nonneg_left hb
      (show 0 ≤ C₀ * deletionWeightProduct v * Y ^ (5 / 6 : ℝ)
        by have := deletionWeightProduct_nonneg v; positivity)
    convert hh' using 1 <;> ring
  calc
    _ ≤ ∑ d ∈ P, ‖∑ E ∈ s.filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
        ((scaledModelWeight w Y E).re : ℂ) * actualTwistedDeletedDual E d v U‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ P, (C₀ * C₁) * deletionWeightProduct v * Y ^ (5 / 6 : ℝ) *
        logUpperLoss H := Finset.sum_le_sum hpoint
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; dsimp only [Y]; ring

/-- The manuscript's W^(-9) dual tail on all nonnegligible scales.
The separate very-short-length branch is not asserted by this theorem. -/
theorem actual_largeScaling_nonnegligible_dual_log_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hHasse : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (hGamma : ClassicalGammaVerticalLogInput) (hFE : EllipticFunctionalEquationInput)
    (hTw : EllipticPrimeQuadraticTwistInput) (hcond : EllipticArithmeticConductorInput)
    (hMean : ClassicalPrimeProductMeanInput) (hAbel : ClassicalPositiveAbelTailInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ K C H₀ : ℝ, 0 < K ∧ 0 < C ∧ 2 ≤ H₀ ∧ ∀ H D W : ℝ, H₀ ≤ H →
      1 ≤ D → D ≤ H ^ (1 / 100000000 : ℝ) → 1 ≤ W →
      ∀ J : Finset ℕ,
      (∀ v ∈ J, W < (v : ℝ) ∧ v.Coprime 6 ∧ 2 ≤ H / (v : ℝ) ^ 12) →
      (∀ v ∈ J, 1 ≤ (K * H ^ (1 / 3 - 1 / 1000 : ℝ) * D ^ 2 / (v : ℝ) ^ 10) *
        H ^ (1 / 4000 : ℝ)) →
      ∀ s : ℕ → Finset ShortModel,
      (∀ v ∈ J, ∀ E ∈ s v, E.Primitive ∧ E.discriminant ≠ 0) →
      (∀ v ∈ J, ∀ E ∈ s v, scaledModelWeight w (H / (v : ℝ) ^ 12) E ≠ 0) →
      ∀ P : Finset ℕ, ∀ Pv : ℕ → Finset ℕ, (∀ v ∈ J, Pv v ⊆ P) →
      (∀ d ∈ P, d.Prime ∧ d % 24 = 1 ∧ (d : ℝ) ≤ 2 * D) →
      ‖∑ v ∈ J, ∑ d ∈ Pv v, ∑ E ∈ (s v).filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
        ((scaledModelWeight w (H / (v : ℝ) ^ 12) E).re : ℂ) *
          actualTwistedDeletedDual E d v (H ^ (2 / 3 + 1 / 1000 : ℝ))‖ ≤
        C * H ^ (5 / 6 : ℝ) * (P.card : ℝ) * logUpperLoss H * W ^ (-9 : ℝ) := by
  obtain ⟨K, C₀, H₀, hK, hC₀, hH₀, hdual⟩ := actual_compact_prime_log_choice
    poisson hMS hHasse hMertens hGamma hFE hTw hcond w hw hw0 hc
  obtain ⟨C₁, hC₁, htail⟩ := deletionWeightProduct_tail_ten hMean hAbel
  refine ⟨K, C₀ * C₁, H₀, hK, mul_pos hC₀ hC₁, hH₀, ?_⟩
  intro H D W hH hD hDH hW J hJ hlarge s hs hweight P Pv hsub hP
  have hH2 := hH₀.trans hH
  have hHpos : 0 < H := by linarith
  have hLoss : 0 ≤ logUpperLoss H := (logUpperLoss_ge_one hH2).trans' zero_le_one
  let B := C₀ * H ^ (5 / 6 : ℝ) * (P.card : ℝ) * logUpperLoss H
  have hB : 0 ≤ B :=
    mul_nonneg (mul_nonneg (mul_nonneg hC₀.le
      (Real.rpow_nonneg hHpos.le _)) (Nat.cast_nonneg _)) hLoss
  have hpoint (v : ℕ) (hvJ : v ∈ J) :
      ‖∑ d ∈ Pv v, ∑ E ∈ (s v).filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
        ((scaledModelWeight w (H / (v : ℝ) ^ 12) E).re : ℂ) *
          actualTwistedDeletedDual E d v (H ^ (2 / 3 + 1 / 1000 : ℝ))‖ ≤
      B * (deletionWeightProduct v / (v : ℝ) ^ 10) := by
    have hvpos : (0 : ℝ) < v := by have := (hJ v hvJ).1; linarith
    have hv : 0 < v := Nat.cast_pos.mp hvpos
    have hcard : ((Pv v).card : ℝ) ≤ (P.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (hsub v hvJ))
    have hy : (H / (v : ℝ) ^ 12) ^ (5 / 6 : ℝ) =
        H ^ (5 / 6 : ℝ) / (v : ℝ) ^ 10 := by
      have hh := ActualDeletedDualBound.scaled_div_rpow hHpos.le hvpos 12 (5 / 6 : ℝ)
      norm_num at hh
      simpa only [Real.rpow_neg hvpos.le, Real.rpow_ofNat, ← div_eq_mul_inv] using hh
    have hb := hdual H D hH hD hDH v hv (hJ v hvJ).2.1 (hJ v hvJ).2.2
      (hlarge v hvJ) (s v) (hs v hvJ) (hweight v hvJ) (Pv v)
      (fun d hd => hP d (hsub v hvJ hd))
    apply hb.trans
    calc
      _ ≤ C₀ * deletionWeightProduct v * (P.card : ℝ) *
          (H / (v : ℝ) ^ 12) ^ (5 / 6 : ℝ) * logUpperLoss H := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard
            (mul_nonneg hC₀.le (deletionWeightProduct_nonneg v))) (by positivity)) hLoss
      _ = _ := by rw [hy]; dsimp only [B]; ring
  have ht := htail W hW J (fun v hv => (hJ v hv).1)
  calc
    _ ≤ ∑ v ∈ J, ‖∑ d ∈ Pv v,
        ∑ E ∈ (s v).filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
          ((scaledModelWeight w (H / (v : ℝ) ^ 12) E).re : ℂ) *
            actualTwistedDeletedDual E d v (H ^ (2 / 3 + 1 / 1000 : ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ v ∈ J, B * (deletionWeightProduct v / (v : ℝ) ^ 10) := Finset.sum_le_sum hpoint
    _ = B * ∑ v ∈ J, deletionWeightProduct v / (v : ℝ) ^ 10 := (Finset.mul_sum _ _ _).symm
    _ ≤ B * (C₁ * W ^ (-9 : ℝ)) := mul_le_mul_of_nonneg_left ht hB
    _ = _ := by dsimp only [B]; ring

#print axioms actual_compact_prime_log_choice
#print axioms actual_largeScaling_nonnegligible_dual_log_bound

end EllipticFirstMoment
