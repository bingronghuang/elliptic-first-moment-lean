import EllipticFirstMoment.ActualDualParameterBounds

set_option autoImplicit false
set_option maxHeartbeats 2600000

/-!
# The full actual signed dual error in the lower bridge

The finite family is partitioned first by its canonical scaling integer
and then by its actual conductor square class. All three proved actual
bounds are inserted. The remaining finite twist/model interchange is an
exact identity, so the final left side has the original good-twist
filter and root-number phases. No signed-dual estimate is an input.
Development source awaiting root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem actual_dual_model_twist_sum_comm (s : Finset ShortModel) (D : Finset ℕ)
    (v : ℕ) (U : ℝ) (W : ShortModel → ℂ) :
    (∑ E ∈ s, W E *
      ∑ d ∈ D.filter (fun d => v.Coprime d ∧ ¬ (d : ℤ) ∣ E.discriminant),
        actualTwistedDeletedDual E d v U) =
    ∑ d ∈ D.filter (fun d => v.Coprime d),
      ∑ E ∈ s.filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
        W E * actualTwistedDeletedDual E d v U := by
  simp only [Finset.mul_sum, Finset.sum_filter, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hvd : v.Coprime d
  · rw [if_pos hvd]
    apply Finset.sum_congr rfl
    intro E hE
    by_cases hdE : ¬ (d : ℤ) ∣ E.discriminant
    · rw [if_pos ⟨hvd, hdE⟩, if_pos hdE]
    · rw [if_neg (fun h => hdE h.2), if_neg hdE]
  · rw [if_neg hvd]
    apply Finset.sum_eq_zero
    intro E hE
    exact if_neg (fun h => hvd h.1)

/-- The whole actual signed dual error. Constants and the height
threshold precede every finite family and the prime cutoff. The common
loss kappa may be chosen arbitrarily small before this theorem is used. -/
theorem actual_signed_deleted_dual_total_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hHasse : PrimeCubicHasseInput) (hFE : EllipticFunctionalEquationInput)
    (hTw : EllipticPrimeQuadraticTwistInput) (hcond : EllipticArithmeticConductorInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ))
    (hwa : ∀ z, w z ≠ 0 → 0 < z.1) {κ δ : ℝ}
    (hκ : 0 < κ) (hκ1 : κ < 1) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ (1 / 100000000 : ℝ)) :
    ∃ C H₀ : ℝ, 0 < C ∧ 4 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
      ∀ Q : ℕ, 0 < Q → (Q : ℝ) ≤ 2 * H ^ δ →
      ∀ D : Finset ℕ, D ⊆ Finset.Icc 1 Q → (∀ d ∈ D, d.Prime ∧ d % 24 = 1) →
      ∀ J : Finset ℕ, (∀ v ∈ J, 0 < v ∧ v.Coprime 6) →
      ∀ s : ℕ → Finset ShortModel, (∀ v ∈ J, ∀ E ∈ s v, E.Primitive) →
      (∀ v ∈ J, ∀ E ∈ s v, scaledModelWeight w (H / (v : ℝ) ^ 12) E ≠ 0) →
      ‖∑ v ∈ J, ∑ E ∈ s v, ((scaledModelWeight w (H / (v : ℝ) ^ 12) E).re : ℂ) *
        ∑ d ∈ D.filter (fun d => v.Coprime d ∧ ¬ (d : ℤ) ∣ E.discriminant),
          actualTwistedDeletedDual E d v (H ^ (2 / 3 + 1 / 1000 : ℝ))‖ ≤
        C * H ^ (5 / 6 + 4 * κ + 3 * δ / 4 : ℝ) := by
  obtain ⟨C₀, H₀, hC₀, hH₀, hsmall⟩ := actual_smallConductor_small_scaling_sum_bound
    poisson hMS hHasse hFE hTw hcond w hw hw0 hc hwa hκ hκ1 hδ0 hδ
  obtain ⟨C₁, hC₁, hclass⟩ := actual_largeConductor_small_scaling_manuscript_bound
    poisson hMS hHasse hFE hTw hcond hκ hκ1 hδ0 hδ w hw hw0 hc
  obtain ⟨C₂, hC₂, hlarge⟩ := actual_large_scaling_dual_manuscript_bound
    poisson hMS hHasse hFE hTw hcond hκ hκ1.le hδ0 hδ w hw hw0 hc
  refine ⟨C₀ + C₁ + C₂, H₀, by positivity, hH₀, ?_⟩
  intro H hHH₀ Q hQ hQD D hDQ hD J hJ s hs hweight
  have hH4 : 4 ≤ H := hH₀.trans hHH₀
  have hH1 : 1 ≤ H := by linarith
  have hHpos : 0 < H := by linarith
  let J₀ : Finset ℕ := J.filter (fun (v : ℕ) => (v : ℝ) ≤ H ^ δ)
  let J₁ : Finset ℕ := J.filter (fun (v : ℕ) => ¬ (v : ℝ) ≤ H ^ δ)
  let s₀ : ℕ → Finset ShortModel := fun v =>
    (s v).filter (fun E => (conductorSquarefreePart E : ℝ) ≤ H ^ (δ / 2))
  let s₁ : ℕ → Finset ShortModel := fun v =>
    (s v).filter (fun E => ¬ (conductorSquarefreePart E : ℝ) ≤ H ^ (δ / 2))
  let P : ℕ → Finset ℕ := fun v => D.filter (fun d => v.Coprime d)
  let W : ℕ → ShortModel → ℂ := fun v E =>
    ((scaledModelWeight w (H / (v : ℝ) ^ 12) E).re : ℂ)
  let F : ℕ → ShortModel → ℂ := fun v E => W v E *
    ∑ d ∈ D.filter (fun d => v.Coprime d ∧ ¬ (d : ℤ) ∣ E.discriminant),
      actualTwistedDeletedDual E d v (H ^ (2 / 3 + 1 / 1000 : ℝ))
  let A₀ : ℂ := ∑ v ∈ J₀, ∑ E ∈ s₀ v, F v E
  let A₁ : ℂ := ∑ v ∈ J₀, ∑ E ∈ s₁ v, F v E
  let A₂ : ℂ := ∑ v ∈ J₁, ∑ E ∈ s v, F v E
  have hJ₀ (v : ℕ) (hv : v ∈ J₀) : v ∈ J ∧ (v : ℝ) ≤ H ^ δ := Finset.mem_filter.mp hv
  have hJ₁ (v : ℕ) (hv : v ∈ J₁) : v ∈ J ∧ H ^ δ < (v : ℝ) :=
    ⟨(Finset.mem_filter.mp hv).1, lt_of_not_ge (Finset.mem_filter.mp hv).2⟩
  have hs₀ (v : ℕ) (E : ShortModel) (hE : E ∈ s₀ v) :
      E ∈ s v ∧ (conductorSquarefreePart E : ℝ) ≤ H ^ (δ / 2) := Finset.mem_filter.mp hE
  have hs₁ (v : ℕ) (E : ShortModel) (hE : E ∈ s₁ v) :
      E ∈ s v ∧ H ^ (δ / 2) < (conductorSquarefreePart E : ℝ) :=
    ⟨(Finset.mem_filter.mp hE).1, lt_of_not_ge (Finset.mem_filter.mp hE).2⟩
  have hmodels (v : ℕ) (hv : v ∈ J) (E : ShortModel) (hE : E ∈ s v) :
      E.Primitive ∧ E.discriminant ≠ 0 := by
    have hvpos : (0 : ℝ) < v := Nat.cast_pos.mpr (hJ v hv).1
    exact ⟨hs v hv E hE, ne_of_lt
      (scaledModelWeight_discriminant_neg w hwa (by positivity) E (hweight v hv E hE))⟩
  have hP (v : ℕ) (d : ℕ) (hd : d ∈ P v) :
      d.Prime ∧ d % 24 = 1 ∧ (d : ℝ) ≤ 2 * H ^ δ := by
    have hdD := (Finset.mem_filter.mp hd).1
    have hdQ : (d : ℝ) ≤ Q := by exact_mod_cast (Finset.mem_Icc.mp (hDQ hdD)).2
    exact ⟨(hD d hdD).1, (hD d hdD).2, hdQ.trans hQD⟩
  have hcomm (R : Finset ℕ) (t : ℕ → Finset ShortModel) :
      (∑ v ∈ R, ∑ E ∈ t v, F v E) =
      ∑ v ∈ R, ∑ d ∈ P v, ∑ E ∈ (t v).filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
        W v E * actualTwistedDeletedDual E d v (H ^ (2 / 3 + 1 / 1000 : ℝ)) := by
    apply Finset.sum_congr rfl
    intro v hv
    exact actual_dual_model_twist_sum_comm (t v) D v (H ^ (2 / 3 + 1 / 1000 : ℝ)) (W v)
  have hA₀ : ‖A₀‖ ≤ C₀ * H ^ (5 / 6 + 4 * κ + 3 * δ / 4 : ℝ) :=
    hsmall H hHH₀ Q hQ hQD D hDQ hD J₀
      (fun v hv => ⟨(hJ v (hJ₀ v hv).1).1, (hJ v (hJ₀ v hv).1).2, (hJ₀ v hv).2⟩)
      s₀ (fun v hv E hE => hs v (hJ₀ v hv).1 E (hs₀ v E hE).1)
      (fun v hv E hE => hweight v (hJ₀ v hv).1 E (hs₀ v E hE).1)
      (fun v hv E hE => (hs₀ v E hE).2)
  have hA₁ : ‖A₁‖ ≤ C₁ * H ^ (5 / 6 + 4 * κ + 3 * δ / 4 : ℝ) := by
    have hb := hclass H hH4 J₀
      (fun v hv => ⟨(hJ v (hJ₀ v hv).1).1, (hJ v (hJ₀ v hv).1).2, (hJ₀ v hv).2⟩)
      s₁ (fun v hv E hE => hmodels v (hJ₀ v hv).1 E (hs₁ v E hE).1)
      (fun v hv E hE => hweight v (hJ₀ v hv).1 E (hs₁ v E hE).1)
      (fun v hv E hE => (hs₁ v E hE).2) P (fun v hv d hd => hP v d hd)
    calc
      _ = ‖∑ v ∈ J₀, ∑ d ∈ P v, ∑ E ∈ (s₁ v).filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
          W v E * actualTwistedDeletedDual E d v (H ^ (2 / 3 + 1 / 1000 : ℝ))‖ :=
        congrArg norm (hcomm J₀ s₁)
      _ ≤ C₁ * H ^ (5 / 6 + 3 * κ + 3 * δ / 4 : ℝ) := hb
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)) hC₁.le
  have hA₂ : ‖A₂‖ ≤ C₂ * H ^ (5 / 6 + 4 * κ + 3 * δ / 4 : ℝ) := by
    have hb := hlarge H hH1 J₁
      (fun v hv => ⟨(hJ v (hJ₁ v hv).1).1, (hJ v (hJ₁ v hv).1).2, (hJ₁ v hv).2⟩)
      s (fun v hv E hE => hmodels v (hJ₁ v hv).1 E hE)
      (fun v hv E hE => hweight v (hJ₁ v hv).1 E hE) P (fun v hv d hd => hP v d hd)
    calc
      _ = ‖∑ v ∈ J₁, ∑ d ∈ P v, ∑ E ∈ (s v).filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
          W v E * actualTwistedDeletedDual E d v (H ^ (2 / 3 + 1 / 1000 : ℝ))‖ :=
        congrArg norm (hcomm J₁ s)
      _ ≤ C₂ * H ^ (5 / 6 + 3 * κ - 8 * δ : ℝ) := hb
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)) hC₂.le
  have hdecomp : (∑ v ∈ J, ∑ E ∈ s v, F v E) = (A₀ + A₁) + A₂ := by
    calc
      _ = (∑ v ∈ J₀, ∑ E ∈ s v, F v E) + ∑ v ∈ J₁, ∑ E ∈ s v, F v E :=
        (Finset.sum_filter_add_sum_filter_not J (fun v => (v : ℝ) ≤ H ^ δ)
          (fun v => ∑ E ∈ s v, F v E)).symm
      _ = _ := by
        apply congrArg (fun z : ℂ => z + A₂)
        dsimp only [A₀, A₁]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro v hv
        exact (Finset.sum_filter_add_sum_filter_not (s v)
          (fun E => (conductorSquarefreePart E : ℝ) ≤ H ^ (δ / 2)) (F v)).symm
  change ‖∑ v ∈ J, ∑ E ∈ s v, F v E‖ ≤ _
  rw [hdecomp]
  exact ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add hA₀ hA₁)) hA₂)).trans_eq (by ring)

#print axioms actual_dual_model_twist_sum_comm
#print axioms actual_signed_deleted_dual_total_bound

end EllipticFirstMoment
