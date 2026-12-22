import EllipticFirstMoment.LogActualCovarianceLogLine
import EllipticFirstMoment.ActualWeightedSmoothedBound

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! The actual untwisted conductor polynomial on the compact height family.
The log-log square-root bound is combined with the proved weighted model
count. All polynomial coefficients and conductors are the actual ones.
This development source requires a fresh build. -/

namespace EllipticFirstMoment
open scoped BigOperators Classical SchwartzMap

theorem actualDeletedCovarianceSum_singleton_one (k : ℕ) (U : ℝ) (E : ShortModel) :
    actualDeletedCovarianceSum {1} 1 k 1 U E =
      actualSmoothedPolynomial E (fun _ => 1)
        ((ellipticFEConductor E.curve : ℝ) * k / U) := by
  simp [actualDeletedCovarianceSum, deletedTwistCovarianceWeight]

theorem compact_actual_conductor_finite_log_mean
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (hGamma : ClassicalGammaVerticalLogInput) (hFE : EllipticFunctionalEquationInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ))
    {κ : ℝ} (hκ : 0 < κ) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H Y : ℝ, 2 ≤ H → 2 ≤ Y →
      ∀ N k : ℕ, 2 ≤ N → 0 < k → ∀ U V : ℝ,
      0 < U → 0 < V → V ≤ (2 * H) ^ B →
      (∀ E : ShortModel, E.Primitive → E.discriminant ≠ 0 →
        ActualCompactUpper.heightModelWeight w Y E ≠ 0 →
          actualDeletedCovarianceScale E k U ≤ V) →
      (∑' E : ShortModel, if E.Primitive ∧ E.discriminant ≠ 0 then
        (ActualCompactUpper.heightModelWeight w Y E).re *
          ‖actualDeletedCovariancePolynomial {1} 1 k 1 U N E‖ else 0) ≤
        C * Y ^ (5 / 6 : ℝ) * (1 + Real.log (Real.log (2 * H))) *
          Real.sqrt (Real.log N + (Y * N) ^ κ * CovarianceFamily.heightShape Y N) := by
  let w' := scaledSchwartzTwo w ((4 : ℝ) ^ (1 / 3 : ℝ)) (Real.sqrt 27)
    (by positivity) (by positivity)
  have hw' : ∀ z, w' z = ((w' z).re : ℂ) := by
    intro z
    exact hw _
  have hw0' : ∀ z, 0 ≤ (w' z).re := by
    intro z
    exact hw0 _
  obtain ⟨C₀, hC₀, hmass⟩ := compact_primitive_weight_mass_height_bound w hc
  obtain ⟨C₁, hC₁, hmoment⟩ := actualDeletedCovariancePolynomial_sqrt_loglog_bound
    poisson hMS hH hMertens hGamma hFE w' hw' hw0' hκ 0 B
  refine ⟨Real.sqrt C₀ * C₁, mul_pos (Real.sqrt_pos.mpr hC₀) hC₁, ?_⟩
  intro H Y hHt hY N k hN hk U V hU hV hVB hscale
  have hYpos : 0 < Y := by linarith
  let S := ActualCompactUpper.compactPrimitiveModels w hc Y hYpos
  let W : ShortModel → ℝ := fun E => (ActualCompactUpper.heightModelWeight w Y E).re
  let f : ShortModel → ℝ := fun E => ‖actualDeletedCovariancePolynomial {1} 1 k 1 U N E‖
  have hS (E : ShortModel) (hE : E ∈ S) :
      ActualCompactUpper.heightModelWeight w Y E ≠ 0 ∧ E.Primitive ∧ E.discriminant ≠ 0 :=
    (ActualCompactUpper.mem_compactPrimitiveModels w hc hYpos E).mp hE
  have hW : ∀ E ∈ S, 0 ≤ W E := fun E _ => hw0 _
  have hm : (∑ E ∈ S, W E) ≤ C₀ * Y ^ (5 / 6 : ℝ) := by
    have h := hmass Y hY
    have he := ActualCompactUpper.compact_primitive_weighted_tsum w hc hYpos (fun _ => 1)
    simp only [mul_one] at he
    rwa [he] at h
  have hheight : (Y ^ (5 / 12 : ℝ)) ^ 2 = Y ^ (5 / 6 : ℝ) := by
    rw [← Real.rpow_mul_natCast hYpos.le]
    norm_num
  have hmass_sqrt : Real.sqrt (∑ E ∈ S, W E) ≤ Real.sqrt C₀ * Y ^ (5 / 12 : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    simpa only [mul_pow, Real.sq_sqrt hC₀.le, hheight] using hm
  have hmoment' := hmoment H Y hHt hY 1 N (by decide) hN (by simp)
    {1} (by simp) (by simp) S (fun E hE => (hS E hE).2)
    1 k 1 hk U V hU hV hVB
    (fun E hE => hscale E (hS E hE).2.1 (hS E hE).2.2 (hS E hE).1)
  have hweight : ActualCompactUpper.heightModelWeight w Y = scaledModelWeight w' Y :=
    ActualCompactUpper.heightModelWeight_eq_scaled w hYpos
  simp only [Nat.cast_one, one_mul, mul_one, one_pow] at hmoment'
  rw [← hweight] at hmoment'
  rw [ActualCompactUpper.compact_primitive_weighted_tsum w hc hYpos]
  have hprod : Y ^ (5 / 12 : ℝ) * Y ^ (5 / 12 : ℝ) = Y ^ (5 / 6 : ℝ) := by
    rw [← pow_two, hheight]
  calc
    _ ≤ Real.sqrt (∑ E ∈ S, W E) * Real.sqrt (∑ E ∈ S, W E * (f E) ^ 2) :=
      ActualWeightedSmoothedBound.weighted_cauchy S W f hW
    _ ≤ (Real.sqrt C₀ * Y ^ (5 / 12 : ℝ)) *
        (C₁ * (1 + Real.log (Real.log (2 * H))) * Y ^ (5 / 12 : ℝ) *
          Real.sqrt (Real.log N + (Y * N) ^ κ * CovarianceFamily.heightShape Y N)) :=
      mul_le_mul hmass_sqrt hmoment' (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by
      calc
        _ = (Real.sqrt C₀ * C₁) *
            (Y ^ (5 / 12 : ℝ) * Y ^ (5 / 12 : ℝ)) *
            (1 + Real.log (Real.log (2 * H))) *
            Real.sqrt (Real.log N + (Y * N) ^ κ * CovarianceFamily.heightShape Y N) := by ring
        _ = _ := by rw [hprod]

/-- Truncation retains an explicit common exponential error and the
actual conductor scale. No bound for a family moment is assumed. -/
theorem compact_actual_conductor_infinite_log_mean
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (hGamma : ClassicalGammaVerticalLogInput) (hFE : EllipticFunctionalEquationInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ))
    {κ : ℝ} (hκ : 0 < κ) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H Y : ℝ, 2 ≤ H → 2 ≤ Y →
      ∀ R : ℝ, 2 ≤ R → ∀ k : ℕ, 0 < k → ∀ U V : ℝ,
      0 < U → 0 < V → V ≤ (2 * H) ^ B →
      (∀ E : ShortModel, E.Primitive → E.discriminant ≠ 0 →
        ActualCompactUpper.heightModelWeight w Y E ≠ 0 →
          actualDeletedCovarianceScale E k U ≤ V) →
      (∑' E : ShortModel, if E.Primitive ∧ E.discriminant ≠ 0 then
        (ActualCompactUpper.heightModelWeight w Y E).re *
          ‖actualSmoothedPolynomial E (fun _ => 1)
            ((ellipticFEConductor E.curve : ℝ) * k / U)‖ else 0) ≤
        C * Y ^ (5 / 6 : ℝ) *
          ((1 + Real.log (Real.log (2 * H))) *
            Real.sqrt (Real.log (⌊R⌋₊ : ℝ) +
              (Y * (⌊R⌋₊ : ℝ)) ^ κ * CovarianceFamily.heightShape Y ⌊R⌋₊) +
            (2 * V) * Real.exp (-R / (2 * V)) * (1 + 2 * V)) := by
  obtain ⟨C₀, hC₀, hmass⟩ := compact_primitive_weight_mass_height_bound w hc
  obtain ⟨C₁, hC₁, hfinite⟩ := compact_actual_conductor_finite_log_mean
    poisson hMS hH hMertens hGamma hFE w hw hw0 hc hκ B
  refine ⟨C₀ + C₁, add_pos hC₀ hC₁, ?_⟩
  intro H Y hHt hY R hR k hk U V hU hV hVB hscale
  have hYpos : 0 < Y := by linarith
  let S := ActualCompactUpper.compactPrimitiveModels w hc Y hYpos
  let W : ShortModel → ℝ := fun E => (ActualCompactUpper.heightModelWeight w Y E).re
  let P : ShortModel → ℂ := actualDeletedCovariancePolynomial {1} 1 k 1 U ⌊R⌋₊
  let T := (2 * V) * Real.exp (-R / (2 * V)) * (1 + 2 * V)
  let J := (1 + Real.log (Real.log (2 * H))) *
    Real.sqrt (Real.log (⌊R⌋₊ : ℝ) +
      (Y * (⌊R⌋₊ : ℝ)) ^ κ * CovarianceFamily.heightShape Y ⌊R⌋₊)
  have hS (E : ShortModel) (hE : E ∈ S) :
      ActualCompactUpper.heightModelWeight w Y E ≠ 0 ∧ E.Primitive ∧ E.discriminant ≠ 0 :=
    (ActualCompactUpper.mem_compactPrimitiveModels w hc hYpos E).mp hE
  have hpoint (E : ShortModel) (hE : E ∈ S) :
      ‖actualSmoothedPolynomial E (fun _ => 1)
        ((ellipticFEConductor E.curve : ℝ) * k / U)‖ ≤ ‖P E‖ + T := by
    have hpos := actualDeletedCovarianceScale_pos hFE E (hS E hE).2.2 hk hU
    have ht := actualDeletedCovarianceSum_truncation_le hH E (hS E hE).2.1
      (hS E hE).2.2 {1} 1 k 1 U hV
      (by intro d hd; have hd1 : d = 1 := Finset.mem_singleton.mp hd; subst d; simpa using hpos)
      (by intro d hd; have hd1 : d = 1 := Finset.mem_singleton.mp hd; subst d
          simpa using hscale E (hS E hE).2.1 (hS E hE).2.2 (hS E hE).1)
      (R := R)
    rw [actualDeletedCovarianceSum_singleton_one] at ht
    simp only [Finset.card_singleton, Nat.cast_one, one_mul] at ht
    exact (norm_le_norm_sub_add _ (P E)).trans ((add_le_add ht le_rfl).trans_eq (by ring))
  have hfin := hfinite H Y hHt hY ⌊R⌋₊ k (Nat.le_floor hR) hk U V hU hV hVB hscale
  have hmass' := hmass Y hY
  rw [ActualCompactUpper.compact_primitive_weighted_tsum w hc hYpos] at hfin
  have hm : (∑ E ∈ S, W E) ≤ C₀ * Y ^ (5 / 6 : ℝ) := by
    have he := ActualCompactUpper.compact_primitive_weighted_tsum w hc hYpos (fun _ => 1)
    simp only [mul_one] at he
    rwa [he] at hmass'
  obtain ⟨hσ, hσ1⟩ := covariance_log_line_range hHt
  have hJ0 : 0 ≤ J := by
    have hj : 0 < 1 + Real.log (Real.log (2 * H)) := by
      simpa only [one_div_one_div] using gamma_log_factor_pos hσ hσ1
    exact mul_nonneg hj.le (Real.sqrt_nonneg _)
  have hT0 : 0 ≤ T := by dsimp [T]; positivity
  rw [ActualCompactUpper.compact_primitive_weighted_tsum w hc hYpos]
  calc
    _ ≤ ∑ E ∈ S, W E * (‖P E‖ + T) :=
      Finset.sum_le_sum (fun E hE => mul_le_mul_of_nonneg_left (hpoint E hE) (hw0 _))
    _ = (∑ E ∈ S, W E * ‖P E‖) + (∑ E ∈ S, W E) * T := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ C₁ * Y ^ (5 / 6 : ℝ) * J + (C₀ * Y ^ (5 / 6 : ℝ)) * T :=
      add_le_add (by simpa only [J, mul_assoc] using hfin)
        (mul_le_mul_of_nonneg_right hm hT0)
    _ ≤ (C₀ + C₁) * Y ^ (5 / 6 : ℝ) * (J + T) := by
      have hgap : 0 ≤ C₀ * Y ^ (5 / 6 : ℝ) * J + C₁ * Y ^ (5 / 6 : ℝ) * T :=
        add_nonneg (mul_nonneg (mul_nonneg hC₀.le (Real.rpow_nonneg hYpos.le _)) hJ0)
          (mul_nonneg (mul_nonneg hC₁.le (Real.rpow_nonneg hYpos.le _)) hT0)
      apply sub_nonneg.mp
      convert hgap using 1 <;> ring
    _ = _ := rfl

#print axioms actualDeletedCovarianceSum_singleton_one
#print axioms compact_actual_conductor_finite_log_mean
#print axioms compact_actual_conductor_infinite_log_mean

end EllipticFirstMoment
