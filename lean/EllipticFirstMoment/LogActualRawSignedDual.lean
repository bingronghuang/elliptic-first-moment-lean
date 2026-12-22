import EllipticFirstMoment.LogActualSmallConductorNegligible
import EllipticFirstMoment.LogActualLargeConductorAllScales
import EllipticFirstMoment.LogActualLargeScalingNegligible
import EllipticFirstMoment.ActualRawSignedDual

set_option autoImplicit false
set_option maxHeartbeats 2200000

/-! The whole signed dual at the logarithmic parameters. The three
pieces below are the actual proved small-conductor, large-conductor,
and large-scaling estimates. Canonical reindexing then identifies their
sum with the original raw-model dual. Awaiting coordinated compilation. -/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem actual_signed_deleted_dual_logarithmic_negligible
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hHasse : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (hGamma : ClassicalGammaVerticalLogInput) (hdivisor : LogDivisorMeanInput)
    (hFE : EllipticFunctionalEquationInput) (hTw : EllipticPrimeQuadraticTwistInput)
    (hcond : EllipticArithmeticConductorInput) (hPNT : FixedModTwentyFourPNTInput)
    (hMean : ClassicalPrimeProductMeanInput) (hAbel : ClassicalPositiveAbelTailInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ))
    (hwa : ∀ z, w z ≠ 0 → 0 < z.1) {δ ε : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) :
    ∃ H₀ : ℝ, 4 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ J : Finset ℕ,
      (∀ v ∈ J, 0 < v ∧ v.Coprime 6) →
      ∀ s : ℕ → Finset ShortModel, (∀ v ∈ J, ∀ E ∈ s v, E.Primitive) →
      (∀ v ∈ J, ∀ E ∈ s v, scaledModelWeight w (H / (v : ℝ) ^ 12) E ≠ 0) →
      ‖∑ v ∈ J, ∑ E ∈ s v, ((scaledModelWeight w (H / (v : ℝ) ^ 12) E).re : ℂ) *
        ∑ d ∈ (primesOneModTwentyFourDyadic ((Real.log H) ^ (1 + δ))).filter
            (fun d => v.Coprime d ∧ ¬ (d : ℤ) ∣ E.discriminant),
          actualTwistedDeletedDual E d v (H ^ (2 / 3 + 1 / 1000 : ℝ))‖ ≤
        ε * H ^ (5 / 6 : ℝ) *
          (primesOneModTwentyFourDyadic ((Real.log H) ^ (1 + δ))).card := by
  have hthird : 0 < ε / 3 := by positivity
  obtain ⟨H₀, hH₀, hsmall⟩ := actual_smallConductor_small_scaling_logarithmic_negligible
    poisson hMS hHasse hMertens hGamma hdivisor hFE hTw hcond hPNT
    w hw hw0 hc hwa hδ hδ1 hthird
  obtain ⟨H₁, hH₁, hclass⟩ := actual_largeConductor_all_scaling_logarithmic_negligible
    poisson hMS hHasse hMertens hGamma hdivisor hFE hTw hcond hMean
    w hw hw0 hc hδ hδ1 hthird
  obtain ⟨H₂, hH₂, hlarge⟩ := actual_large_scaling_logarithmic_negligible
    poisson hMS hHasse hMertens hGamma hFE hTw hcond hMean hAbel
    w hw hw0 hc hδ.le hthird
  refine ⟨max H₀ (max H₁ H₂), hH₀.trans (le_max_left _ _), ?_⟩
  intro H hH J hJ s hs hweight
  have h₀ : H₀ ≤ H := (le_max_left _ _).trans hH
  have hm := (le_max_right _ _).trans hH
  have h₁ : H₁ ≤ H := (le_max_left _ _).trans hm
  have h₂ : H₂ ≤ H := (le_max_right _ _).trans hm
  have hH4 : 4 ≤ H := hH₀.trans h₀
  have hHpos : 0 < H := by linarith
  let D := (Real.log H) ^ (1 + δ)
  let W := (Real.log H) ^ (11 / 18 + δ / 2)
  let P := primesOneModTwentyFourDyadic D
  let J₀ : Finset ℕ := J.filter (fun v : ℕ => (v : ℝ) ≤ W)
  let J₁ : Finset ℕ := J.filter (fun v : ℕ => ¬ (v : ℝ) ≤ W)
  let s₀ : ℕ → Finset ShortModel := fun v =>
    (s v).filter (fun E => (conductorSquarefreePart E : ℝ) ≤ D)
  let s₁ : ℕ → Finset ShortModel := fun v =>
    (s v).filter (fun E => ¬ (conductorSquarefreePart E : ℝ) ≤ D)
  let Pv : ℕ → Finset ℕ := fun v => P.filter (fun d => v.Coprime d)
  let F (v : ℕ) (E : ShortModel) := ((scaledModelWeight w (H / (v : ℝ) ^ 12) E).re : ℂ) *
    ∑ d ∈ P.filter (fun d => v.Coprime d ∧ ¬ (d : ℤ) ∣ E.discriminant),
      actualTwistedDeletedDual E d v (H ^ (2 / 3 + 1 / 1000 : ℝ))
  let A₀ : ℂ := ∑ v ∈ J₀, ∑ E ∈ s₀ v, F v E
  let A₁ : ℂ := ∑ v ∈ J₀, ∑ E ∈ s₁ v, F v E
  let A₂ : ℂ := ∑ v ∈ J₁, ∑ E ∈ s v, F v E
  have hJ₀ (v : ℕ) (hv : v ∈ J₀) : v ∈ J ∧ (v : ℝ) ≤ W := Finset.mem_filter.mp hv
  have hJ₁ (v : ℕ) (hv : v ∈ J₁) : v ∈ J ∧ W < (v : ℝ) :=
    ⟨(Finset.mem_filter.mp hv).1, lt_of_not_ge (Finset.mem_filter.mp hv).2⟩
  have hs₀ (v : ℕ) (E : ShortModel) (hE : E ∈ s₀ v) :
      E ∈ s v ∧ (conductorSquarefreePart E : ℝ) ≤ D := Finset.mem_filter.mp hE
  have hs₁ (v : ℕ) (E : ShortModel) (hE : E ∈ s₁ v) :
      E ∈ s v ∧ D < (conductorSquarefreePart E : ℝ) :=
    ⟨(Finset.mem_filter.mp hE).1, lt_of_not_ge (Finset.mem_filter.mp hE).2⟩
  have hmodels (v : ℕ) (hv : v ∈ J) (E : ShortModel) (hE : E ∈ s v) :
      E.Primitive ∧ E.discriminant ≠ 0 := by
    have hvpos : (0 : ℝ) < v := Nat.cast_pos.mpr (hJ v hv).1
    exact ⟨hs v hv E hE, ne_of_lt
      (scaledModelWeight_discriminant_neg w hwa (by positivity) E (hweight v hv E hE))⟩
  have hPv (v : ℕ) : Pv v ⊆ P := Finset.filter_subset _ _
  have hcomm (R : Finset ℕ) (t : ℕ → Finset ShortModel) :
      (∑ v ∈ R, ∑ E ∈ t v, F v E) =
      ∑ v ∈ R, ∑ d ∈ Pv v, ∑ E ∈ (t v).filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
        ((scaledModelWeight w (H / (v : ℝ) ^ 12) E).re : ℂ) *
          actualTwistedDeletedDual E d v (H ^ (2 / 3 + 1 / 1000 : ℝ)) := by
    apply Finset.sum_congr rfl
    intro v hv
    exact actual_dual_model_twist_sum_comm (t v) P v (H ^ (2 / 3 + 1 / 1000 : ℝ))
      (fun E => ((scaledModelWeight w (H / (v : ℝ) ^ 12) E).re : ℂ))
  have hA₀ : ‖A₀‖ ≤ (ε / 3) * H ^ (5 / 6 : ℝ) * (P.card : ℝ) :=
    hsmall H h₀ J₀
      (fun v hv => ⟨(hJ v (hJ₀ v hv).1).1, (hJ v (hJ₀ v hv).1).2, (hJ₀ v hv).2⟩)
      s₀ (fun v hv E hE => hs v (hJ₀ v hv).1 E (hs₀ v E hE).1)
      (fun v hv E hE => hweight v (hJ₀ v hv).1 E (hs₀ v E hE).1)
      (fun v hv E hE => (hs₀ v E hE).2)
  have hA₁ : ‖A₁‖ ≤ (ε / 3) * H ^ (5 / 6 : ℝ) * (P.card : ℝ) := by
    have hb := hclass H h₁ J₀ (fun v hv => hJ v (hJ₀ v hv).1) s₁
      (fun v hv E hE => hmodels v (hJ₀ v hv).1 E (hs₁ v E hE).1)
      (fun v hv E hE => hweight v (hJ₀ v hv).1 E (hs₁ v E hE).1)
      (fun v hv E hE => (hs₁ v E hE).2) Pv (fun v _ => hPv v)
    exact (congrArg norm (hcomm J₀ s₁)).le.trans hb
  have hA₂ : ‖A₂‖ ≤ (ε / 3) * H ^ (5 / 6 : ℝ) * (P.card : ℝ) := by
    have hb := hlarge H h₂ J₁
      (fun v hv => ⟨(hJ v (hJ₁ v hv).1).1, (hJ v (hJ₁ v hv).1).2, (hJ₁ v hv).2⟩)
      s (fun v hv E hE => hmodels v (hJ₁ v hv).1 E hE)
      (fun v hv E hE => hweight v (hJ₁ v hv).1 E hE) Pv (fun v _ => hPv v)
    exact (congrArg norm (hcomm J₁ s)).le.trans hb
  have hsplit : (∑ v ∈ J, ∑ E ∈ s v, F v E) = (A₀ + A₁) + A₂ := by
    calc
      _ = (∑ v ∈ J₀, ∑ E ∈ s v, F v E) + ∑ v ∈ J₁, ∑ E ∈ s v, F v E :=
        (Finset.sum_filter_add_sum_filter_not J (fun v : ℕ => (v : ℝ) ≤ W)
          (fun v => ∑ E ∈ s v, F v E)).symm
      _ = _ := by
        apply congrArg (fun z : ℂ => z + A₂)
        dsimp only [A₀, A₁]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro v hv
        exact (Finset.sum_filter_add_sum_filter_not (s v)
          (fun E => (conductorSquarefreePart E : ℝ) ≤ D) (F v)).symm
  change ‖∑ v ∈ J, ∑ E ∈ s v, F v E‖ ≤ _
  rw [hsplit]
  exact ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add hA₀ hA₁)) hA₂)).trans_eq (by ring)

theorem actual_rawTwist_dual_logarithmic_negligible
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hHasse : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (hGamma : ClassicalGammaVerticalLogInput) (hdivisor : LogDivisorMeanInput)
    (hFE : EllipticFunctionalEquationInput) (hTw : EllipticPrimeQuadraticTwistInput)
    (hcond : EllipticArithmeticConductorInput) (hPNT : FixedModTwentyFourPNTInput)
    (hMean : ClassicalPrimeProductMeanInput) (hAbel : ClassicalPositiveAbelTailInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ))
    (hwa : ∀ z, w z ≠ 0 → 0 < z.1) {δ ε : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) :
    ∃ H₀ : ℝ, 4 ≤ H₀ ∧ ∀ (H : ℝ) (hH : 0 < H), H₀ ≤ H →
      ‖rawTwistDualTotal w hc H hH ((Real.log H) ^ (1 + δ))
        (H ^ (2 / 3 + 1 / 1000 : ℝ))‖ ≤
        ε * H ^ (5 / 6 : ℝ) *
          (primesOneModTwentyFourDyadic ((Real.log H) ^ (1 + δ))).card := by
  obtain ⟨H₀, hH₀, hbound⟩ := actual_signed_deleted_dual_logarithmic_negligible
    poisson hMS hHasse hMertens hGamma hdivisor hFE hTw hcond hPNT hMean hAbel
    w hw hw0 hc hwa hδ hδ1 hε
  refine ⟨H₀, hH₀, ?_⟩
  intro H hH hHH₀
  have hH1 : 1 ≤ H := by have := hH₀.trans hHH₀; linarith
  let D := (Real.log H) ^ (1 + δ)
  let P := primesOneModTwentyFourDyadic D
  let R := rawTwistModels w hc H hH
  have hD : 0 ≤ D := Real.rpow_nonneg (Real.log_nonneg hH1) _
  have hP (d : ℕ) (hd : d ∈ P) : d.Prime :=
    ((mem_primesOneModTwentyFourDyadic hD d).mp hd).1
  have hR (F : {E : ShortModel // E.discriminant ≠ 0}) (hF : F ∈ R) :
      scaledModelWeight w H F.val ≠ 0 ∧ F.val.PrimitiveAtTwoThree :=
    (mem_rawTwistModels w hc H hH F).mp hF
  rw [rawTwistDualTotal, RawTwistedCanonicalSum.actual_dual_sum_eq_canonical w hH R P hP]
  exact hbound H hHH₀ (RawTwistedCanonicalSum.scaleSet R)
    (fun v hv => RawTwistedCanonicalSum.scaleSet_spec R (fun F hF => (hR F hF).2) hv)
    (RawTwistedCanonicalSum.modelFiber R)
    (fun v _ E hE => (RawTwistedCanonicalSum.modelFiber_spec R hE).1)
    (fun v _ E hE => RawTwistedCanonicalSum.modelFiber_weight_ne_zero w hH R
      (fun F hF => (hR F hF).1) hE)

#print axioms actual_signed_deleted_dual_logarithmic_negligible
#print axioms actual_rawTwist_dual_logarithmic_negligible

end EllipticFirstMoment
