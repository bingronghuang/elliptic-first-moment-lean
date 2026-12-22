import EllipticFirstMoment.LogActualLargeConductorSum
import EllipticFirstMoment.LogShortScaleSupport
import EllipticFirstMoment.LogSmallConductorParameters
import EllipticFirstMoment.LogLargeDualDecay

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

/-! The actual large-conductor contribution over every positive scaling.
The very short branch is removed by its proved exponential decay, while
the other branch forces scaled height at least two. -/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem actual_largeConductor_all_scaling_logarithmic_negligible
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hHasse : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (hGamma : ClassicalGammaVerticalLogInput) (hdivisor : LogDivisorMeanInput)
    (hFE : EllipticFunctionalEquationInput) (hTw : EllipticPrimeQuadraticTwistInput)
    (hcond : EllipticArithmeticConductorInput) (hMean : ClassicalPrimeProductMeanInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ))
    {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) :
    ∃ H₀ : ℝ, 4 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
      ∀ J : Finset ℕ, (∀ v ∈ J, 0 < v ∧ v.Coprime 6) →
      ∀ s : ℕ → Finset ShortModel,
      (∀ v ∈ J, ∀ E ∈ s v, E.Primitive ∧ E.discriminant ≠ 0) →
      (∀ v ∈ J, ∀ E ∈ s v, scaledModelWeight w (H / (v : ℝ) ^ 12) E ≠ 0) →
      (∀ v ∈ J, ∀ E ∈ s v,
        (Real.log H) ^ (1 + δ) < (conductorSquarefreePart E : ℝ)) →
      ∀ Pv : ℕ → Finset ℕ,
      (∀ v ∈ J, Pv v ⊆ primesOneModTwentyFourDyadic ((Real.log H) ^ (1 + δ))) →
      ‖∑ v ∈ J, ∑ d ∈ Pv v, ∑ E ∈ (s v).filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
        ((scaledModelWeight w (H / (v : ℝ) ^ 12) E).re : ℂ) *
          actualTwistedDeletedDual E d v (H ^ (2 / 3 + 1 / 1000 : ℝ))‖ ≤
        ε * H ^ (5 / 6 : ℝ) *
          (primesOneModTwentyFourDyadic ((Real.log H) ^ (1 + δ))).card := by
  obtain ⟨K, C, H₁, hK, hC, hH₁, hlarge⟩ := actual_largeConductor_scaling_log_bound
    poisson hMS hHasse hMertens hGamma hdivisor hFE hTw hcond w hw hw0 hc
  obtain ⟨Ct, H₂, hCt, hH₂, hshort⟩ := actual_short_scaling_support_arbitrary_power
    hHasse hFE hTw hcond hMean w w.continuous hw0 hc K hK 1
  obtain ⟨H₃, hH₃, hconst⟩ := log_dual_constants_eventually K 0 hK
  obtain ⟨H₄, hH₄, hparams⟩ := log_small_parameters_eventually (α := 1 + δ) (β := 0)
  obtain ⟨H₅, hH₅, hlogs⟩ := dual_log_ranges_eventually
  obtain ⟨H₆, hH₆, hdecay⟩ := log_large_conductor_error_eventually_le
    hδ hδ1 hC (by positivity : 0 < ε / 2)
  obtain ⟨H₇, hH₇, htail⟩ := log_power_mul_rpow_neg_eventually_le 0
    (c := 1) (C := Ct) (by norm_num) hCt (by positivity : 0 < ε / 2)
  refine ⟨max 4 (max H₁ (max H₂ (max H₃ (max H₄ (max H₅ (max H₆ H₇)))))),
    le_max_left _ _, ?_⟩
  intro H hH J hJ s hs hweight hclass Pv hsub
  obtain ⟨hH4, hb₁⟩ := max_le_iff.mp hH
  obtain ⟨h₁, hb₂⟩ := max_le_iff.mp hb₁
  obtain ⟨h₂, hb₃⟩ := max_le_iff.mp hb₂
  obtain ⟨h₃, hb₄⟩ := max_le_iff.mp hb₃
  obtain ⟨h₄, hb₅⟩ := max_le_iff.mp hb₄
  obtain ⟨h₅, hb₆⟩ := max_le_iff.mp hb₅
  obtain ⟨h₆, h₇⟩ := max_le_iff.mp hb₆
  have hH1 : 1 ≤ H := by linarith
  have hHpos : 0 < H := by linarith
  have hL : 1 ≤ Real.log H := (hlogs H h₅).2.1
  let D : ℝ := (Real.log H) ^ (1 + δ)
  let P : Finset ℕ := primesOneModTwentyFourDyadic D
  have hD : 1 ≤ D := Real.one_le_rpow hL (by linarith : 0 ≤ 1 + δ)
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hDH : D ≤ H ^ (1 / 100000000 : ℝ) := (hparams H h₄).1
  have hKH : K ≤ H ^ (1 / 12 : ℝ) := (hconst H h₃).1
  have hP : ∀ d ∈ P, d.Prime ∧ d % 24 = 1 ∧ (d : ℝ) ≤ 2 * D := by
    intro d hd
    have hp := (mem_primesOneModTwentyFourDyadic hDpos.le d).mp hd
    exact ⟨hp.1, hp.2.1, hp.2.2.2⟩
  let f : ℕ → Prop := fun v =>
    1 ≤ (K * H ^ (1 / 3 - 1 / 1000 : ℝ) * D ^ 2 / (v : ℝ) ^ 10) * H ^ (1 / 4000 : ℝ)
  let J₁ : Finset ℕ := J.filter f
  let J₂ : Finset ℕ := J.filter (fun v => ¬ f v)
  let G : ℕ → ℂ := fun v => ∑ d ∈ Pv v,
    ∑ E ∈ (s v).filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
      ((scaledModelWeight w (H / (v : ℝ) ^ 12) E).re : ℂ) *
        actualTwistedDeletedDual E d v (H ^ (2 / 3 + 1 / 1000 : ℝ))
  have hJ₁ (v : ℕ) (hv : v ∈ J₁) : v ∈ J ∧ f v := Finset.mem_filter.mp hv
  have hJ₂ (v : ℕ) (hv : v ∈ J₂) : v ∈ J ∧ ¬ f v := Finset.mem_filter.mp hv
  have hscaled : ∀ v ∈ J₁, 0 < v ∧ v.Coprime 6 ∧ 2 ≤ H / (v : ℝ) ^ 12 := by
    intro v hv
    have hvJ := (hJ₁ v hv).1
    refine ⟨(hJ v hvJ).1, (hJ v hvJ).2, ?_⟩
    exact log_nonnegligible_scale_height hH4 hK hKH hDpos.le hDH
      (by exact_mod_cast (hJ v hvJ).1) (hJ₁ v hv).2
  have hm := hlarge H D D h₁ hD hDH hD J₁ hscaled
    (fun v hv => (hJ₁ v hv).2) s
    (fun v hv E hE => hs v (hJ₁ v hv).1 E hE)
    (fun v hv E hE => hweight v (hJ₁ v hv).1 E hE)
    (fun v hv E hE => hclass v (hJ₁ v hv).1 E hE) P Pv
    (fun v hv => hsub v (hJ₁ v hv).1) hP
  have hmain : ‖∑ v ∈ J₁, G v‖ ≤ (ε / 2) * H ^ (5 / 6 : ℝ) * (P.card : ℝ) := by
    apply hm.trans
    have he := mul_le_mul_of_nonneg_right (hdecay H h₆)
      (mul_nonneg (Real.rpow_nonneg hHpos.le (5 / 6 : ℝ)) (Nat.cast_nonneg P.card))
    convert he using 1 <;> (try dsimp only [D]) <;> ring
  have ht := hshort H D h₂ hDpos J₂ (fun v hv => hJ v (hJ₂ v hv).1)
    (fun v hv => (lt_of_not_ge (hJ₂ v hv).2).le) s
    (fun v hv E hE => hs v (hJ₂ v hv).1 E hE)
    (fun v hv E hE => hweight v (hJ₂ v hv).1 E hE) P Pv
    (fun v hv => hsub v (hJ₂ v hv).1) hP
  have hsmall : ‖∑ v ∈ J₂, G v‖ ≤ (ε / 2) * H ^ (5 / 6 : ℝ) * (P.card : ℝ) := by
    have htail' : Ct * H ^ (-(1 : ℝ)) ≤ ε / 2 := by
      simpa only [Real.rpow_zero, mul_one] using htail H h₇
    have hHp : 1 ≤ H ^ (5 / 6 : ℝ) := Real.one_le_rpow hH1 (by norm_num)
    calc
      _ ≤ Ct * (P.card : ℝ) * H ^ (-(1 : ℝ)) := ht
      _ = (Ct * H ^ (-(1 : ℝ))) * (P.card : ℝ) := by ring
      _ ≤ (ε / 2) * (P.card : ℝ) := mul_le_mul_of_nonneg_right htail' (Nat.cast_nonneg _)
      _ = ((ε / 2) * 1) * (P.card : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hHp (by positivity)) (Nat.cast_nonneg _)
  have hsplit : (∑ v ∈ J₁, G v) + (∑ v ∈ J₂, G v) = ∑ v ∈ J, G v :=
    Finset.sum_filter_add_sum_filter_not J f G
  change ‖∑ v ∈ J, G v‖ ≤ ε * H ^ (5 / 6 : ℝ) * (P.card : ℝ)
  rw [← hsplit]
  exact (norm_add_le _ _).trans ((add_le_add hmain hsmall).trans_eq (by ring))

#print axioms actual_largeConductor_all_scaling_logarithmic_negligible

end EllipticFirstMoment
