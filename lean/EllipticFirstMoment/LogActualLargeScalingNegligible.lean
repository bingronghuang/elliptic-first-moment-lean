import EllipticFirstMoment.LogActualLargeScalingDual
import EllipticFirstMoment.LogShortScaleSupport
import EllipticFirstMoment.LogLargeDualDecay

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem actual_large_scaling_logarithmic_negligible
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hHasse : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (hGamma : ClassicalGammaVerticalLogInput) (hFE : EllipticFunctionalEquationInput)
    (hTw : EllipticPrimeQuadraticTwistInput) (hcond : EllipticArithmeticConductorInput)
    (hMean : ClassicalPrimeProductMeanInput) (hAbel : ClassicalPositiveAbelTailInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ))
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) :
    ∃ H₀ : ℝ, 4 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ J : Finset ℕ,
      (∀ v ∈ J, 0 < v ∧ v.Coprime 6 ∧ (Real.log H) ^ (11 / 18 + δ / 2) < (v : ℝ)) →
      ∀ s : ℕ → Finset ShortModel,
      (∀ v ∈ J, ∀ E ∈ s v, E.Primitive ∧ E.discriminant ≠ 0) →
      (∀ v ∈ J, ∀ E ∈ s v, scaledModelWeight w (H / (v : ℝ) ^ 12) E ≠ 0) →
      ∀ Pv : ℕ → Finset ℕ,
      (∀ v ∈ J, Pv v ⊆ primesOneModTwentyFourDyadic ((Real.log H) ^ (1 + δ))) →
      ‖∑ v ∈ J, ∑ d ∈ Pv v, ∑ E ∈ (s v).filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
        ((scaledModelWeight w (H / (v : ℝ) ^ 12) E).re : ℂ) *
          actualTwistedDeletedDual E d v (H ^ (2 / 3 + 1 / 1000 : ℝ))‖ ≤
        ε * H ^ (5 / 6 : ℝ) *
          (primesOneModTwentyFourDyadic ((Real.log H) ^ (1 + δ))).card := by
  obtain ⟨K, C₀, H₁, hK, hC₀, hH₁, hlarge⟩ := actual_largeScaling_nonnegligible_dual_log_bound
    poisson hMS hHasse hMertens hGamma hFE hTw hcond hMean hAbel w hw hw0 hc
  obtain ⟨C₁, H₂, hC₁, hH₂, hshort⟩ := actual_short_scaling_support_arbitrary_power
    hHasse hFE hTw hcond hMean w w.continuous hw0 hc K hK 1
  obtain ⟨H₃, hH₃, hdecay⟩ := log_large_scaling_error_eventually_le hδ hC₀
    (by positivity : 0 < ε / 2)
  obtain ⟨H₄, hH₄, hconstant⟩ := log_dual_constants_eventually K 0 hK
  obtain ⟨H₅, hH₅, hparams⟩ := log_small_parameters_eventually
    (α := 1 + δ) (β := 11 / 18 + δ / 2)
  obtain ⟨H₆, hH₆, htail⟩ := log_power_mul_rpow_neg_eventually_le
    0 (c := 1) (by norm_num) hC₁ (by positivity : 0 < ε / 2)
  refine ⟨max 4 (max (Real.exp 1) (max H₁ (max H₂ (max H₃ (max H₄ (max H₅ H₆)))))),
    le_max_left _ _, ?_⟩
  intro H hH J hJ s hs hweight Pv hsub
  have hH4 : 4 ≤ H := (le_max_left _ _).trans hH
  have hH1 : 1 ≤ H := by linarith
  have hHpos : 0 < H := by linarith
  have hb := (le_max_right _ _).trans hH
  have he : Real.exp 1 ≤ H := (le_max_left _ _).trans hb
  have hb₁ := (le_max_right _ _).trans hb
  have h₁ : H₁ ≤ H := (le_max_left _ _).trans hb₁
  have hb₂ := (le_max_right _ _).trans hb₁
  have h₂ : H₂ ≤ H := (le_max_left _ _).trans hb₂
  have hb₃ := (le_max_right _ _).trans hb₂
  have h₃ : H₃ ≤ H := (le_max_left _ _).trans hb₃
  have hb₄ := (le_max_right _ _).trans hb₃
  have h₄ : H₄ ≤ H := (le_max_left _ _).trans hb₄
  have hb₅ := (le_max_right _ _).trans hb₄
  have h₅ : H₅ ≤ H := (le_max_left _ _).trans hb₅
  have h₆ : H₆ ≤ H := (le_max_right _ _).trans hb₅
  let D := (Real.log H) ^ (1 + δ)
  let W := (Real.log H) ^ (11 / 18 + δ / 2)
  let P := primesOneModTwentyFourDyadic D
  let L (v : ℕ) := (K * H ^ (1 / 3 - 1 / 1000 : ℝ) * D ^ 2 / (v : ℝ) ^ 10) *
    H ^ (1 / 4000 : ℝ)
  let J₀ := J.filter (fun v => 1 ≤ L v)
  let J₁ := J.filter (fun v => ¬ 1 ≤ L v)
  let F (v : ℕ) := ∑ d ∈ Pv v,
    ∑ E ∈ (s v).filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
      ((scaledModelWeight w (H / (v : ℝ) ^ 12) E).re : ℂ) *
        actualTwistedDeletedDual E d v (H ^ (2 / 3 + 1 / 1000 : ℝ))
  have hlog1 : 1 ≤ Real.log H := (Real.le_log_iff_exp_le hHpos).mpr he
  have hD : 1 ≤ D := Real.one_le_rpow hlog1 (by linarith)
  have hW : 1 ≤ W := Real.one_le_rpow hlog1 (by linarith)
  have hDH : D ≤ H ^ (1 / 100000000 : ℝ) := (hparams H h₅).1
  have hP : ∀ d ∈ P, d.Prime ∧ d % 24 = 1 ∧ (d : ℝ) ≤ 2 * D := by
    intro d hd
    have hh := (mem_primesOneModTwentyFourDyadic (by linarith : 0 ≤ D) d).mp hd
    exact ⟨hh.1, hh.2.1, hh.2.2.2⟩
  have hJ₀ (v : ℕ) (hv : v ∈ J₀) : v ∈ J ∧ 1 ≤ L v := Finset.mem_filter.mp hv
  have hJ₁ (v : ℕ) (hv : v ∈ J₁) : v ∈ J ∧ L v ≤ 1 :=
    ⟨(Finset.mem_filter.mp hv).1, (lt_of_not_ge (Finset.mem_filter.mp hv).2).le⟩
  have hBig : ‖∑ v ∈ J₀, F v‖ ≤ (ε / 2) * H ^ (5 / 6 : ℝ) * (P.card : ℝ) := by
    have hj : ∀ v ∈ J₀, W < (v : ℝ) ∧ v.Coprime 6 ∧ 2 ≤ H / (v : ℝ) ^ 12 := by
      intro v hv
      have hvs := hJ v (hJ₀ v hv).1
      refine ⟨hvs.2.2, hvs.2.1, ?_⟩
      exact log_nonnegligible_scale_height hH4 hK (hconstant H h₄).1
        (by linarith) hDH (by exact_mod_cast hvs.1) (hJ₀ v hv).2
    have hh := hlarge H D W h₁ hD hDH hW J₀ hj (fun v hv => (hJ₀ v hv).2) s
      (fun v hv E hE => hs v (hJ₀ v hv).1 E hE)
      (fun v hv E hE => hweight v (hJ₀ v hv).1 E hE) P Pv
      (fun v hv => hsub v (hJ₀ v hv).1) hP
    have hd := hdecay H h₃
    calc
      _ ≤ C₀ * H ^ (5 / 6 : ℝ) * (P.card : ℝ) * logUpperLoss H * W ^ (-9 : ℝ) := hh
      _ = (H ^ (5 / 6 : ℝ) * (P.card : ℝ)) *
          (C₀ * logUpperLoss H * W ^ (-9 : ℝ)) := by ring
      _ ≤ (H ^ (5 / 6 : ℝ) * (P.card : ℝ)) * (ε / 2) :=
        mul_le_mul_of_nonneg_left hd
          (mul_nonneg (Real.rpow_nonneg hHpos.le _) (Nat.cast_nonneg _))
      _ = _ := by ring
  have hSmall : ‖∑ v ∈ J₁, F v‖ ≤ (ε / 2) * H ^ (5 / 6 : ℝ) * (P.card : ℝ) := by
    have hh := hshort H D h₂ (by linarith) J₁
      (fun v hv => ⟨(hJ v (hJ₁ v hv).1).1, (hJ v (hJ₁ v hv).1).2.1⟩)
      (fun v hv => (hJ₁ v hv).2) s
      (fun v hv E hE => hs v (hJ₁ v hv).1 E hE)
      (fun v hv E hE => hweight v (hJ₁ v hv).1 E hE) P Pv
      (fun v hv => hsub v (hJ₁ v hv).1) hP
    have ht : C₁ * H ^ (-1 : ℝ) ≤ ε / 2 := by
      simpa only [Real.rpow_zero, mul_one] using htail H h₆
    have hp : 1 ≤ H ^ (5 / 6 : ℝ) := Real.one_le_rpow hH1 (by norm_num)
    calc
      _ ≤ C₁ * (P.card : ℝ) * H ^ (-1 : ℝ) := hh
      _ = (C₁ * H ^ (-1 : ℝ)) * (P.card : ℝ) := by ring
      _ ≤ (ε / 2) * (P.card : ℝ) := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by nlinarith : ε / 2 ≤ (ε / 2) * H ^ (5 / 6 : ℝ)) (Nat.cast_nonneg _)
  change ‖∑ v ∈ J, F v‖ ≤ _
  have hsplit : (∑ v ∈ J, F v) = (∑ v ∈ J₀, F v) + ∑ v ∈ J₁, F v :=
    (Finset.sum_filter_add_sum_filter_not J (fun v => 1 ≤ L v) F).symm
  rw [hsplit]
  exact ((norm_add_le _ _).trans (add_le_add hBig hSmall)).trans_eq (by ring)

#print axioms actual_large_scaling_logarithmic_negligible

end EllipticFirstMoment
