import EllipticFirstMoment.LogActualSmallConductorClasses
import EllipticFirstMoment.LogConductorClassScaled
import EllipticFirstMoment.LogDeletionAverage

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

/-! The signed actual dual with every small class and deletion index summed.
The class count uses its divisor weight; the twist main term uses its
cardinality; the deletion factor is the exact finite Euler product F(v).
No fixed positive power of the height is put on these main factors.
This development source requires fresh compilation. -/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem actual_smallConductor_twisted_deleted_prime_logarithmic
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hHasse : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (hG : ClassicalGammaVerticalLogInput) (hdivisor : LogDivisorMeanInput)
    (hFE : EllipticFunctionalEquationInput) (hTw : EllipticPrimeQuadraticTwistInput)
    (hcond : EllipticArithmeticConductorInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ))
    {κ : ℝ} (hκ : 0 < κ) (A₀ B₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H Y D : ℝ, 2 ≤ H → 2 ≤ Y → 2 ≤ D →
      2 * D ≤ (2 * H) ^ A₀ → ∀ N : ℕ, 2 ≤ N → ∀ F : Finset ℕ,
      (∀ p ∈ F, p.Prime ∧ p % 24 = 1 ∧ D < (p : ℝ) ∧ (p : ℝ) ≤ 2 * D) →
      ∀ s : Finset ShortModel, (∀ E ∈ s, E.Primitive ∧ E.discriminant < 0) →
      (∀ E ∈ s, E.a ≠ 0) → (∀ E ∈ s, scaledModelWeight w Y E ≠ 0) →
      ∀ v : ℕ, 0 < v → v.Coprime 6 → ∀ U Vmax T : ℝ,
      0 < U → 0 < Vmax → Vmax ≤ (2 * H) ^ B₀ → 1 ≤ T →
      (∀ E ∈ s, (conductorSquarefreePart E : ℝ) ≤ T) →
      (∀ k ∈ (EulerDeletion.radical v ^ 2).divisors, ∀ E ∈ s,
        actualDeletedCovarianceScale E k U ≤ Vmax) →
      let L := Vmax * (2 * D) ^ 2
      ‖∑ E ∈ s, ((scaledModelWeight w Y E).re : ℂ) *
        ∑ d ∈ F.filter (fun d => v.Coprime d ∧ ¬ (d : ℤ) ∣ E.discriminant),
          actualTwistedDeletedDual E d v U‖ ≤
        C * deletionWeightProduct v *
          ((1 + Real.log (Real.log (2 * H))) * Y ^ (5 / 12 : ℝ) *
            Real.sqrt ((F.card : ℝ) * Real.log (2 * N) +
              (Y * D * N) ^ κ * D ^ 8 * CovarianceFamily.heightShape Y N) *
            (Y ^ (5 / 12 : ℝ) * (1 + Real.log T) ^ 2 +
              Y ^ (1 / 6 : ℝ) * T * (1 + Real.log T)) +
            (F.card : ℝ) * ((2 * L) * Real.exp (-(N : ℝ) / (2 * L)) * (1 + 2 * L)) *
              Y ^ (5 / 6 : ℝ)) := by
  obtain ⟨C₀, hC₀, hfixed⟩ := actual_smallConductor_fixed_index_prime_logarithmic
    poisson hMS hHasse hMertens hG hFE w hw hw0 hκ A₀ B₀
  obtain ⟨C₁, hC₁, hclasses⟩ := log_compact_sum_sqrt_conductorClassMass
    hdivisor hcond w w.continuous hc
  obtain ⟨C₂, hC₂, hmass⟩ := compact_scaledModelWeight_mass_bound w w.continuous hc
  let C₃ : ℝ := C₀ * C₁ + C₂
  have hC₃ : 0 < C₃ := by dsimp only [C₃]; positivity
  refine ⟨C₃, hC₃, ?_⟩
  intro H Y D hH hY hD hDA N hN F hF s hs ha0 hweight v hv hv6
    U Vmax T hU hV hVB hT hclass hscale
  dsimp only
  let W : ShortModel → ℝ := fun E => (scaledModelWeight w Y E).re
  let L : ℝ := Vmax * (2 * D) ^ 2
  let M : ℕ → ℝ := fun k =>
    EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) k / Real.sqrt k
  let P : ℝ := (1 + Real.log (Real.log (2 * H))) * Y ^ (5 / 12 : ℝ) *
    Real.sqrt ((F.card : ℝ) * Real.log (2 * N) +
      (Y * D * N) ^ κ * D ^ 8 * CovarianceFamily.heightShape Y N)
  let S : ℝ := Y ^ (5 / 12 : ℝ) * (1 + Real.log T) ^ 2 +
    Y ^ (1 / 6 : ℝ) * T * (1 + Real.log T)
  let Z : ℝ := (F.card : ℝ) * ((2 * L) * Real.exp (-(N : ℝ) / (2 * L)) * (1 + 2 * L))
  let G : ℕ → ℕ → ℂ := fun k r =>
    ∑ E ∈ s.filter (fun E => conductorSquarefreePart E = r),
      ((W E : ℂ) * ellipticFERootNumber E.curve *
        ((ActualDeletedDualBound.modelDeletionCoeff E v k / Real.sqrt k : ℝ) : ℂ)) *
          actualDeletedCovarianceSum F v k r U E
  have hYpos : 0 < Y := by linarith
  have hDpos : 0 < D := by linarith
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg hT
  have hJ : 0 < 1 + Real.log (Real.log (2 * H)) := by
    obtain ⟨hσ, hσ1⟩ := covariance_log_line_range hH
    simpa only [one_div_one_div] using gamma_log_factor_pos hσ hσ1
  have hP : 0 ≤ P := by
    dsimp only [P]
    exact mul_nonneg (mul_nonneg hJ.le (Real.rpow_nonneg hYpos.le _)) (Real.sqrt_nonneg _)
  have hS : 0 ≤ S := by
    dsimp only [S]
    exact add_nonneg
      (mul_nonneg (Real.rpow_nonneg hYpos.le _) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg hYpos.le _) (zero_le_one.trans hT))
        (add_nonneg zero_le_one hlogT))
  have hL : 0 ≤ L := by
    dsimp only [L]
    exact mul_nonneg hV.le (sq_nonneg _)
  have hZ : 0 ≤ Z := by
    dsimp only [Z]
    exact mul_nonneg (Nat.cast_nonneg F.card)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL) (Real.exp_pos _).le)
        (add_nonneg (by norm_num) (mul_nonneg (by norm_num) hL)))
  have hM (k : ℕ) : 0 ≤ M k := div_nonneg
    (ActualDeletedDualBound.deletionMajorant_nonneg v k) (Real.sqrt_nonneg _)
  have hm : (∑ E ∈ s, W E) ≤ C₂ * Y ^ (5 / 6 : ℝ) :=
    hmass Y (by linarith) s hweight
  have hcl : (∑ r ∈ Finset.Icc 1 ⌊T⌋₊,
      Real.sqrt (conductorClassMass s W r)) ≤ C₁ * S :=
    hclasses Y T (by linarith) hT s ha0 (fun E hE => ne_of_lt (hs E hE).2) hweight
  have hcombination :
      C₀ * P * (∑ r ∈ Finset.Icc 1 ⌊T⌋₊, Real.sqrt (conductorClassMass s W r)) +
        Z * (∑ E ∈ s, W E) ≤ C₃ * (P * S + Z * Y ^ (5 / 6 : ℝ)) := by
    calc
      _ ≤ C₀ * P * (C₁ * S) + Z * (C₂ * Y ^ (5 / 6 : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hcl (mul_nonneg hC₀.le hP))
          (mul_le_mul_of_nonneg_left hm hZ)
      _ ≤ _ := by
        have ha : 0 ≤ C₂ * (P * S) := mul_nonneg hC₂.le (mul_nonneg hP hS)
        have hb : 0 ≤ C₀ * C₁ * (Z * Y ^ (5 / 6 : ℝ)) :=
          mul_nonneg (mul_nonneg hC₀.le hC₁.le) (mul_nonneg hZ (Real.rpow_nonneg hYpos.le _))
        apply sub_nonneg.mp
        convert add_nonneg ha hb using 1 <;> dsimp only [C₃] <;> ring
  have hpoint (k : ℕ) (hk : k ∈ (EulerDeletion.radical v ^ 2).divisors) :
      (∑ r ∈ Finset.Icc 1 ⌊T⌋₊, ‖G k r‖) ≤
        M k * (C₃ * (P * S + Z * Y ^ (5 / 6 : ℝ))) := by
    have hb := hfixed H Y D hH hY hD hDA N hN F
      (fun p hp => ⟨(hF p hp).1, coprime_six_of_one_mod_twentyfour (hF p hp).2.1,
        (hF p hp).2.2⟩)
      s (fun E hE => ⟨(hs E hE).1, ne_of_lt (hs E hE).2⟩) v k hv6
      (Nat.pos_of_mem_divisors hk) U Vmax T hU hV hVB (by linarith) (hscale k hk)
    change (∑ r ∈ Finset.Icc 1 ⌊T⌋₊, ‖G k r‖) ≤ _ at hb
    apply hb.trans
    calc
      _ = M k * (C₀ * P *
          (∑ r ∈ Finset.Icc 1 ⌊T⌋₊, Real.sqrt (conductorClassMass s W r)) +
            Z * (∑ E ∈ s, W E)) := by dsimp only [M, P, Z, L, W]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcombination (hM k)
  have hdeletion : (∑ k ∈ (EulerDeletion.radical v ^ 2).divisors, M k) =
      deletionWeightProduct v := by
    dsimp only [M]
    rw [EulerDeletion.primeDeletionMajorant_sum, deletionWeightProduct_eq]
  calc
    _ = ‖∑ k ∈ (EulerDeletion.radical v ^ 2).divisors,
        ∑ r ∈ Finset.Icc 1 ⌊T⌋₊, G k r‖ := by
      rw [actual_smallConductor_dual_eq_classes hcond hTw s hs W F
        (fun p hp => (hF p hp).1) (fun p hp => (hF p hp).2.1) v U (by linarith) hclass]
      rw [Finset.sum_comm]
    _ ≤ ∑ k ∈ (EulerDeletion.radical v ^ 2).divisors,
        ‖∑ r ∈ Finset.Icc 1 ⌊T⌋₊, G k r‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ (EulerDeletion.radical v ^ 2).divisors,
        ∑ r ∈ Finset.Icc 1 ⌊T⌋₊, ‖G k r‖ :=
      Finset.sum_le_sum (fun k hk => norm_sum_le _ _)
    _ ≤ ∑ k ∈ (EulerDeletion.radical v ^ 2).divisors,
        M k * (C₃ * (P * S + Z * Y ^ (5 / 6 : ℝ))) := Finset.sum_le_sum hpoint
    _ = (∑ k ∈ (EulerDeletion.radical v ^ 2).divisors, M k) *
        (C₃ * (P * S + Z * Y ^ (5 / 6 : ℝ))) := (Finset.sum_mul _ _ _).symm
    _ = _ := by rw [hdeletion]; dsimp only [P, S, Z, L]; ring

#print axioms actual_smallConductor_twisted_deleted_prime_logarithmic

end EllipticFirstMoment
