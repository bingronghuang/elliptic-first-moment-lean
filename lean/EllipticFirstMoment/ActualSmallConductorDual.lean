import EllipticFirstMoment.ActualSmallConductorClasses
import EllipticFirstMoment.ActualCovarianceLogLine

set_option autoImplicit false
set_option maxHeartbeats 2400000

/-!
# The whole actual signed dual on small conductor square classes

The original good prime twists, root numbers and deletion coefficients
remain on the left. The proved covariance estimate, class-mass Cauchy
inequality, compact model count and finite Euler majorant are combined
on the right. Every twist, model, conductor class and deletion index is
summed. The actual smoothing scale and its exponential truncation error
are explicit. Development source awaiting root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

/-- The full fixed-v small-conductor branch. A uniform geometric bound
for the actual conductor scale is the only remaining scale premise.
The constant is fixed before all heights, cutoffs and model subsets. -/
theorem actual_smallConductor_twisted_deleted_dual_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hFE : EllipticFunctionalEquationInput)
    (hTw : EllipticPrimeQuadraticTwistInput) (hcond : EllipticArithmeticConductorInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ))
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y → ∀ Q N : ℕ, 0 < Q → 2 ≤ N →
      ∀ D : Finset ℕ, D ⊆ Finset.Icc 1 Q →
      (∀ d ∈ D, d.Prime ∧ d % 24 = 1) →
      ∀ s : Finset ShortModel, (∀ E ∈ s, E.Primitive ∧ E.discriminant < 0) →
      (∀ E ∈ s, scaledModelWeight w Y E ≠ 0) →
      ∀ v : ℕ, 0 < v → v.Coprime 6 → ∀ U Vmax σ T : ℝ,
      0 < U → 0 < Vmax → 0 < σ → σ ≤ 1 → 0 ≤ T →
      (∀ E ∈ s, (conductorSquarefreePart E : ℝ) ≤ T) →
      (∀ k ∈ (EulerDeletion.radical v ^ 2).divisors, ∀ E ∈ s,
        actualDeletedCovarianceScale E k U ≤ Vmax) →
      let L := Vmax * (Q : ℝ) ^ 2
      ‖∑ E ∈ s, ((scaledModelWeight w Y E).re : ℂ) *
        ∑ d ∈ D.filter (fun d => v.Coprime d ∧ ¬ (d : ℤ) ∣ E.discriminant),
          actualTwistedDeletedDual E d v U‖ ≤
        C * (v : ℝ) ^ κ * Y ^ (5 / 6 : ℝ) *
          ((1 / σ) * Vmax ^ σ * (Q : ℝ) ^ (2 * σ) * (Y * Q * N) ^ κ *
            Real.sqrt ((Q : ℝ) + (Q : ℝ) ^ 8 * CovarianceFamily.heightShape Y N) *
            Real.sqrt T +
            (Q : ℝ) * ((2 * L) * Real.exp (-(N : ℝ) / (2 * L)) * (1 + 2 * L))) := by
  obtain ⟨C₀, hC₀, hfixed⟩ := actual_smallConductor_fixed_index_bound
    poisson hMS hH hFE w hw hw0 hκ
  obtain ⟨C₁, hC₁, hmass⟩ := compact_scaledModelWeight_mass_bound w w.continuous hc
  obtain ⟨C₂, hC₂, hdiv⟩ := EulerDeletion.primeDeletionMajorant_subpolynomial hκ
  let C₃ : ℝ := C₀ * Real.sqrt C₁ + C₁
  have hC₃ : 0 < C₃ := by dsimp only [C₃]; positivity
  refine ⟨C₂ * C₃, mul_pos hC₂ hC₃, ?_⟩
  intro Y hY Q N hQ hN D hDQ hD s hs hweight v hv hv6 U Vmax σ T hU hV hσ hσ1 hT hclass hscale
  dsimp only
  let W : ShortModel → ℝ := fun E => (scaledModelWeight w Y E).re
  let L : ℝ := Vmax * (Q : ℝ) ^ 2
  let M : ℕ → ℝ := fun k =>
    EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) k / Real.sqrt k
  let A : ℝ := (1 / σ) * Vmax ^ σ * (Q : ℝ) ^ (2 * σ) * (Y * Q * N) ^ κ *
    Real.sqrt ((Q : ℝ) + (Q : ℝ) ^ 8 * CovarianceFamily.heightShape Y N) * Real.sqrt T
  let Z : ℝ := (Q : ℝ) * ((2 * L) * Real.exp (-(N : ℝ) / (2 * L)) * (1 + 2 * L))
  let F : ℕ → ℕ → ℂ := fun k r =>
    ∑ E ∈ s.filter (fun E => conductorSquarefreePart E = r),
      ((W E : ℂ) * ellipticFERootNumber E.curve *
        ((ActualDeletedDualBound.modelDeletionCoeff E v k / Real.sqrt k : ℝ) : ℂ)) *
          actualDeletedCovarianceSum D v k r U E
  have hYpos : 0 < Y := by linarith
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hZ : 0 ≤ Z := by dsimp only [Z, L]; positivity
  have hM (k : ℕ) : 0 ≤ M k := div_nonneg
    (ActualDeletedDualBound.deletionMajorant_nonneg v k) (Real.sqrt_nonneg _)
  have hm : (∑ E ∈ s, W E) ≤ C₁ * Y ^ (5 / 6 : ℝ) :=
    hmass Y (by linarith) s hweight
  have hypow : (Y ^ (5 / 12 : ℝ)) ^ 2 = Y ^ (5 / 6 : ℝ) := by
    rw [← Real.rpow_mul_natCast hYpos.le]
    norm_num
  have hmsqrt : Real.sqrt (∑ E ∈ s, W E) ≤ Real.sqrt C₁ * Y ^ (5 / 12 : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    simpa only [mul_pow, Real.sq_sqrt hC₁.le, hypow] using hm
  have hmassCombination :
      C₀ * Y ^ (5 / 12 : ℝ) * A * Real.sqrt (∑ E ∈ s, W E) +
        Z * (∑ E ∈ s, W E) ≤ C₃ * Y ^ (5 / 6 : ℝ) * (A + Z) := by
    calc
      _ ≤ C₀ * Y ^ (5 / 12 : ℝ) * A * (Real.sqrt C₁ * Y ^ (5 / 12 : ℝ)) +
          Z * (C₁ * Y ^ (5 / 6 : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hmsqrt (by positivity))
          (mul_le_mul_of_nonneg_left hm hZ)
      _ = (C₀ * Real.sqrt C₁ * A) * (Y ^ (5 / 12 : ℝ)) ^ 2 +
          Z * C₁ * Y ^ (5 / 6 : ℝ) := by ring
      _ = Y ^ (5 / 6 : ℝ) * (C₀ * Real.sqrt C₁ * A + C₁ * Z) := by
        rw [hypow]
        ring
      _ ≤ Y ^ (5 / 6 : ℝ) * (C₃ * (A + Z)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        dsimp only [C₃]
        nlinarith [mul_nonneg hC₁.le hA,
          mul_nonneg (mul_nonneg hC₀.le (Real.sqrt_nonneg C₁)) hZ]
      _ = _ := by ring
  have hpoint (k : ℕ) (hk : k ∈ (EulerDeletion.radical v ^ 2).divisors) :
      (∑ r ∈ Finset.Icc 1 ⌊T⌋₊, ‖F k r‖) ≤
        M k * (C₃ * Y ^ (5 / 6 : ℝ) * (A + Z)) := by
    have hb := hfixed Y hY Q N hQ hN D hDQ
      (fun d hd => ⟨(hD d hd).1.squarefree,
        coprime_six_of_one_mod_twentyfour (hD d hd).2⟩)
      s (fun E hE => ⟨(hs E hE).1, ne_of_lt (hs E hE).2⟩) v k hv6
      (Nat.pos_of_mem_divisors hk) U Vmax σ T hU hV hσ hσ1 hT (hscale k hk)
    change (∑ r ∈ Finset.Icc 1 ⌊T⌋₊, ‖F k r‖) ≤ _ at hb
    apply hb.trans
    calc
      _ = M k * (C₀ * Y ^ (5 / 12 : ℝ) * A * Real.sqrt (∑ E ∈ s, W E) +
          Z * (∑ E ∈ s, W E)) := by dsimp only [M, A, Z, L, W]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmassCombination (hM k)
  calc
    _ = ‖∑ k ∈ (EulerDeletion.radical v ^ 2).divisors,
        ∑ r ∈ Finset.Icc 1 ⌊T⌋₊, F k r‖ := by
      rw [actual_smallConductor_dual_eq_classes hcond hTw s hs W D
        (fun d hd => (hD d hd).1) (fun d hd => (hD d hd).2) v U hT hclass]
      rw [Finset.sum_comm]
    _ ≤ ∑ k ∈ (EulerDeletion.radical v ^ 2).divisors,
        ‖∑ r ∈ Finset.Icc 1 ⌊T⌋₊, F k r‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ (EulerDeletion.radical v ^ 2).divisors,
        ∑ r ∈ Finset.Icc 1 ⌊T⌋₊, ‖F k r‖ :=
      Finset.sum_le_sum (fun k hk => norm_sum_le _ _)
    _ ≤ ∑ k ∈ (EulerDeletion.radical v ^ 2).divisors,
        M k * (C₃ * Y ^ (5 / 6 : ℝ) * (A + Z)) := Finset.sum_le_sum hpoint
    _ = (∑ k ∈ (EulerDeletion.radical v ^ 2).divisors, M k) *
        (C₃ * Y ^ (5 / 6 : ℝ) * (A + Z)) := (Finset.sum_mul _ _ _).symm
    _ ≤ (C₂ * (v : ℝ) ^ κ) * (C₃ * Y ^ (5 / 6 : ℝ) * (A + Z)) :=
      mul_le_mul_of_nonneg_right (hdiv v hv) (by positivity)
    _ = _ := by dsimp only [A, Z, L]; ring

/-- On the reciprocal logarithmic line from the original height H,
polynomial conductor and twist scales produce one explicit logarithm.
The actual infinite dual and its truncation error are still present. -/
theorem actual_smallConductor_twisted_deleted_log_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hFE : EllipticFunctionalEquationInput)
    (hTw : EllipticPrimeQuadraticTwistInput) (hcond : EllipticArithmeticConductorInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ))
    {κ : ℝ} (hκ : 0 < κ) (A B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H Y : ℝ, 2 ≤ H → 2 ≤ Y →
      ∀ Q N : ℕ, 0 < Q → 2 ≤ N → (Q : ℝ) ≤ (2 * H) ^ A →
      ∀ D : Finset ℕ, D ⊆ Finset.Icc 1 Q →
      (∀ d ∈ D, d.Prime ∧ d % 24 = 1) →
      ∀ s : Finset ShortModel, (∀ E ∈ s, E.Primitive ∧ E.discriminant < 0) →
      (∀ E ∈ s, scaledModelWeight w Y E ≠ 0) →
      ∀ v : ℕ, 0 < v → v.Coprime 6 → ∀ U Vmax T : ℝ,
      0 < U → 0 < Vmax → Vmax ≤ (2 * H) ^ B → 0 ≤ T →
      (∀ E ∈ s, (conductorSquarefreePart E : ℝ) ≤ T) →
      (∀ k ∈ (EulerDeletion.radical v ^ 2).divisors, ∀ E ∈ s,
        actualDeletedCovarianceScale E k U ≤ Vmax) →
      let L := Vmax * (Q : ℝ) ^ 2
      ‖∑ E ∈ s, ((scaledModelWeight w Y E).re : ℂ) *
        ∑ d ∈ D.filter (fun d => v.Coprime d ∧ ¬ (d : ℤ) ∣ E.discriminant),
          actualTwistedDeletedDual E d v U‖ ≤
        C * (v : ℝ) ^ κ * Y ^ (5 / 6 : ℝ) *
          (Real.log (2 * H) * (Y * Q * N) ^ κ *
            Real.sqrt ((Q : ℝ) + (Q : ℝ) ^ 8 * CovarianceFamily.heightShape Y N) *
            Real.sqrt T +
            (Q : ℝ) * ((2 * L) * Real.exp (-(N : ℝ) / (2 * L)) * (1 + 2 * L))) := by
  obtain ⟨C₀, hC₀, hb⟩ := actual_smallConductor_twisted_deleted_dual_bound
    poisson hMS hH hFE hTw hcond w hw hw0 hc hκ
  let K : ℝ := 1 + Real.exp (B + 2 * A)
  have hK : 0 < K := by dsimp only [K]; positivity
  have hK1 : 1 ≤ K := by dsimp only [K]; linarith [Real.exp_pos (B + 2 * A)]
  have heK : Real.exp (B + 2 * A) ≤ K := by dsimp only [K]; linarith
  refine ⟨C₀ * K, mul_pos hC₀ hK, ?_⟩
  intro H Y hHgt hY Q N hQ hN hQA D hDQ hD s hs hweight v hv hv6 U Vmax T hU hV hVB hT hclass hscale
  dsimp only
  obtain ⟨hσ, hσ1⟩ := covariance_log_line_range hHgt
  have h := hb Y hY Q N hQ hN D hDQ hD s hs hweight v hv hv6 U Vmax
    (1 / Real.log (2 * H)) T hU hV hσ hσ1 hT hclass hscale
  have hlog0 : 0 < Real.log (2 * H) := Real.log_pos (by linarith)
  have hYpos : 0 < Y := by linarith
  let P : ℝ := Real.log (2 * H) * (Y * Q * N) ^ κ *
    Real.sqrt ((Q : ℝ) + (Q : ℝ) ^ 8 * CovarianceFamily.heightShape Y N) * Real.sqrt T
  let L : ℝ := Vmax * (Q : ℝ) ^ 2
  let Z : ℝ := (Q : ℝ) * ((2 * L) * Real.exp (-(N : ℝ) / (2 * L)) * (1 + 2 * L))
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hZ : 0 ≤ Z := by dsimp only [Z, L]; positivity
  have hp := covariance_log_line_scale_bound hHgt hV hQ hVB hQA
  have hterm :
      (1 / (1 / Real.log (2 * H))) * Vmax ^ (1 / Real.log (2 * H)) *
        (Q : ℝ) ^ (2 * (1 / Real.log (2 * H))) * (Y * Q * N) ^ κ *
        Real.sqrt ((Q : ℝ) + (Q : ℝ) ^ 8 * CovarianceFamily.heightShape Y N) * Real.sqrt T ≤
      K * P := by
    calc
      _ = (Vmax ^ (1 / Real.log (2 * H)) *
          (Q : ℝ) ^ (2 * (1 / Real.log (2 * H)))) * P := by
        simp only [one_div_one_div]
        dsimp only [P]
        ring
      _ ≤ Real.exp (B + 2 * A) * P := mul_le_mul_of_nonneg_right hp hP
      _ ≤ _ := mul_le_mul_of_nonneg_right heK hP
  have hsum :
      (1 / (1 / Real.log (2 * H))) * Vmax ^ (1 / Real.log (2 * H)) *
        (Q : ℝ) ^ (2 * (1 / Real.log (2 * H))) * (Y * Q * N) ^ κ *
        Real.sqrt ((Q : ℝ) + (Q : ℝ) ^ 8 * CovarianceFamily.heightShape Y N) * Real.sqrt T + Z ≤
      K * (P + Z) := by
    exact (add_le_add hterm (le_mul_of_one_le_left hZ hK1)).trans_eq (mul_add K P Z).symm
  apply h.trans
  calc
    _ ≤ (C₀ * (v : ℝ) ^ κ * Y ^ (5 / 6 : ℝ)) * (K * (P + Z)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by dsimp only [P, Z, L]; ring

#print axioms actual_smallConductor_twisted_deleted_dual_bound
#print axioms actual_smallConductor_twisted_deleted_log_bound

end EllipticFirstMoment
