import EllipticFirstMoment.LogUpperDeletion
import EllipticFirstMoment.LogUpperLoss

set_option autoImplicit false
set_option maxHeartbeats 2400000

/-! Assemble the actual finite scaling sum. The scale hypothesis in the
assembly lemma is a purely numerical parameter inequality, to be supplied
by LogUpperScaleChoice. It is not a classical input and is not an assumed
estimate for elliptic curves. This source requires fresh compilation. -/

namespace EllipticFirstMoment
open scoped BigOperators Classical SchwartzMap

theorem logUpper_choice_quotient {X : ℝ} (hX : 0 < X) (D : ℝ) :
    D * X / X ^ (2 / 3 + 1 / 1000 : ℝ) =
      D * X ^ (1 / 3 - 1 / 1000 : ℝ) := by
  have hquot : X / X ^ (2 / 3 + 1 / 1000 : ℝ) =
      X ^ (1 / 3 - 1 / 1000 : ℝ) := by
    calc
      _ = X ^ (1 : ℝ) / X ^ (2 / 3 + 1 / 1000 : ℝ) := by rw [Real.rpow_one]
      _ = X ^ ((1 : ℝ) - (2 / 3 + 1 / 1000)) :=
        (Real.rpow_sub hX 1 (2 / 3 + 1 / 1000)).symm
      _ = _ := by norm_num
  rw [mul_div_assoc, hquot]

theorem actualDeletedCovarianceScale_le_raw (E : ShortModel) (k : ℕ)
    {U : ℝ} (hU : 0 < U) :
    actualDeletedCovarianceScale E k U ≤
      (ellipticFEConductor E.curve : ℝ) * k / U := by
  have hT : 0 ≤ (ellipticFEConductor E.curve : ℝ) * k / U := by positivity
  have he : actualDeletedCovarianceScale E k U =
      ((ellipticFEConductor E.curve : ℝ) * k / U) / (2 * Real.pi) := by
    simp only [actualDeletedCovarianceScale, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he]
  exact div_le_self hT (by have := Real.pi_gt_three; linarith)

/-- Pure numerical inequalities needed by the scaling assembly. This
proposition contains no curve, L-value, moment or coefficient estimate. -/
def LogUpperScaleChoiceStatement : Prop :=
  ∀ D : ℝ, 0 < D → ∃ B A X₀ : ℝ, 0 < A ∧ 2 ≤ X₀ ∧
    ∀ X : ℝ, X₀ ≤ X → ∀ v : ℕ, 0 < v →
      let Y := X / (v : ℝ) ^ 12
      let V := D * X ^ (1 / 3 - 1 / 1000 : ℝ) / (v : ℝ) ^ 10
      let R := V * X ^ (1 / 4000 : ℝ)
      2 ≤ Y → 1 < V →
      2 ≤ R ∧ V ≤ (2 * X) ^ B ∧
        ((1 + Real.log (Real.log (2 * X))) *
          Real.sqrt (Real.log (⌊R⌋₊ : ℝ) +
            (Y * (⌊R⌋₊ : ℝ)) ^ (1 / 10000 : ℝ) *
              CovarianceFamily.heightShape Y ⌊R⌋₊) +
          (2 * V) * Real.exp (-R / (2 * V)) * (1 + 2 * V)) ≤ A * logUpperLoss X

/-- This conditional assembly is discharged only after the numerical
scale statement is proved. All elliptic estimates are project theorems. -/
theorem actual_conductor_logarithmic_v_sum_of_scale_bounds
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (hGamma : ClassicalGammaVerticalLogInput) (hFE : EllipticFunctionalEquationInput)
    (hcond : EllipticArithmeticConductorInput) (hchoice : LogUpperScaleChoiceStatement)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∀ S : Finset ℕ, (∀ v ∈ S, 0 < v ∧ v.Coprime 6) →
      (∑ v ∈ S, ActualDeletedDualBound.weightedDeletedMean w (X / (v : ℝ) ^ 12) v
        (fun k E => (ellipticFEConductor E.curve : ℝ) * k /
          X ^ (2 / 3 + 1 / 1000 : ℝ)) (fun _ => 1)) ≤
        C * X ^ (5 / 6 : ℝ) * logUpperLoss X := by
  obtain ⟨D, hD, hlength⟩ := ActualConductorDualSum.actual_dual_length_on_support hcond w hc
  obtain ⟨B, A, X₀, hA, hX₀, hscales⟩ := hchoice D hD
  obtain ⟨C₀, hC₀, hsmall⟩ := actual_deleted_small_length_mean hH w hw0 hc
  obtain ⟨C₁, hC₁, hlarge⟩ := actual_deleted_conductor_log_mean
    poisson hMS hH hMertens hGamma hFE w hw hw0 hc
    (κ := (1 / 10000 : ℝ)) (by norm_num) B
  obtain ⟨C₂, hC₂, hterminal⟩ := actual_deleted_bounded_height_v_sum_linear hH w hw0 hc
  obtain ⟨Z, hZ, hseries⟩ := deletionWeightProduct_scaled_sum_bound
  let C₃ := C₀ + C₁ * A
  have hC₃ : 0 < C₃ := by dsimp only [C₃]; positivity
  refine ⟨C₃ * Z + C₂ * D, X₀, by positivity, hX₀, ?_⟩
  intro X hXt S hS
  have hX : 2 ≤ X := hX₀.trans hXt
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  let U := X ^ (2 / 3 + 1 / 1000 : ℝ)
  let V₀ := D * X ^ (1 / 3 - 1 / 1000 : ℝ)
  let T : ℕ → ℕ → ShortModel → ℝ := fun _ k E =>
    (ellipticFEConductor E.curve : ℝ) * k / U
  have hU : 0 < U := Real.rpow_pos_of_pos hX0 _
  have hV₀ : 0 < V₀ := by dsimp only [V₀]; positivity
  let S₀ := S.filter (fun v : ℕ => 2 ≤ X / (v : ℝ) ^ 12)
  let S₁ := S.filter (fun v : ℕ => ¬ 2 ≤ X / (v : ℝ) ^ 12)
  have hpositive : ∀ v ∈ S, ∀ k ∈ (EulerDeletion.radical v ^ 2).divisors,
      ∀ E : ShortModel, E.Primitive → E.discriminant ≠ 0 →
      ActualCompactUpper.heightModelWeight w (X / (v : ℝ) ^ 12) E ≠ 0 →
        0 < T v k E := by
    intro v hv k hk E _hE hΔ hweight
    exact (hlength X U hX0 hU v (hS v hv).1 k hk E hΔ hweight).1
  have hupper : ∀ v ∈ S, ∀ k ∈ (EulerDeletion.radical v ^ 2).divisors,
      ∀ E : ShortModel, E.Primitive → E.discriminant ≠ 0 →
      ActualCompactUpper.heightModelWeight w (X / (v : ℝ) ^ 12) E ≠ 0 →
        T v k E ≤ V₀ / (v : ℝ) ^ 10 := by
    intro v hv k hk E _hE hΔ hweight
    have hh := (hlength X U hX0 hU v (hS v hv).1 k hk E hΔ hweight).2
    simpa only [U, logUpper_choice_quotient hX0 D, V₀, T] using hh
  have hpoint : ∀ v ∈ S₀,
      ActualDeletedDualBound.weightedDeletedMean w (X / (v : ℝ) ^ 12) v (T v) (fun _ => 1) ≤
        C₃ * deletionWeightProduct v * (X / (v : ℝ) ^ 12) ^ (5 / 6 : ℝ) * logUpperLoss X := by
    intro v hv
    obtain ⟨hvS, hY⟩ := Finset.mem_filter.mp hv
    have hv0 := (hS v hvS).1
    have hvr : (0 : ℝ) < v := Nat.cast_pos.mpr hv0
    let Y := X / (v : ℝ) ^ 12
    let V := V₀ / (v : ℝ) ^ 10
    have hY0 : 0 < Y := by dsimp only [Y]; positivity
    have hV : 0 < V := by dsimp only [V]; positivity
    have hF : 0 ≤ deletionWeightProduct v := deletionWeightProduct_nonneg v
    by_cases hV1 : V ≤ 1
    · have hb := hsmall Y hY v (hS v hvS).2 (T v) (by
        intro k hk E hE hΔ hweight
        exact ⟨hpositive v hvS k hk E hE hΔ hweight,
          (hupper v hvS k hk E hE hΔ hweight).trans hV1⟩)
      have hconst : C₀ ≤ C₃ := by
        dsimp only [C₃]
        exact le_add_of_nonneg_right (mul_pos hC₁ hA).le
      exact hb.trans ((le_mul_of_one_le_right (by positivity)
        (logUpperLoss_ge_one hX)).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst hF)
            (Real.rpow_nonneg hY0.le _)) (logUpperLoss_nonneg hX)))
    · let R := V * X ^ (1 / 4000 : ℝ)
      obtain ⟨hR, hVB, hshape⟩ := hscales X hXt v hv0 hY (lt_of_not_ge hV1)
      have hb := hlarge X Y hX hY R hR v (hS v hvS).2 U V hU hV hVB (by
        intro k hk E hE hΔ hweight
        exact (actualDeletedCovarianceScale_le_raw E k hU).trans
          (hupper v hvS k hk E hE hΔ hweight))
      have hconst : C₁ * A ≤ C₃ := by
        dsimp only [C₃]
        exact le_add_of_nonneg_left hC₀.le
      calc
        _ ≤ C₁ * deletionWeightProduct v * Y ^ (5 / 6 : ℝ) *
            ((1 + Real.log (Real.log (2 * X))) *
              Real.sqrt (Real.log (⌊R⌋₊ : ℝ) +
                (Y * (⌊R⌋₊ : ℝ)) ^ (1 / 10000 : ℝ) *
                  CovarianceFamily.heightShape Y ⌊R⌋₊) +
              (2 * V) * Real.exp (-R / (2 * V)) * (1 + 2 * V)) := hb
        _ ≤ C₁ * deletionWeightProduct v * Y ^ (5 / 6 : ℝ) * (A * logUpperLoss X) :=
          mul_le_mul_of_nonneg_left hshape (by positivity)
        _ = (C₁ * A) * deletionWeightProduct v * Y ^ (5 / 6 : ℝ) * logUpperLoss X := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst hF)
            (Real.rpow_nonneg hY0.le _)) (logUpperLoss_nonneg hX)
  have hlargeSum : (∑ v ∈ S₀,
      ActualDeletedDualBound.weightedDeletedMean w (X / (v : ℝ) ^ 12) v (T v) (fun _ => 1)) ≤
        (C₃ * Z) * X ^ (5 / 6 : ℝ) * logUpperLoss X := by
    have hsum := hseries S₀ (fun v hv => (hS v (Finset.mem_filter.mp hv).1).1)
    calc
      _ ≤ ∑ v ∈ S₀, C₃ * deletionWeightProduct v *
          (X / (v : ℝ) ^ 12) ^ (5 / 6 : ℝ) * logUpperLoss X := Finset.sum_le_sum hpoint
      _ = (C₃ * X ^ (5 / 6 : ℝ) * logUpperLoss X) *
          ∑ v ∈ S₀, deletionWeightProduct v * (v : ℝ) ^ (-10 : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v hv
        have hvpos : (0 : ℝ) < v := Nat.cast_pos.mpr (hS v (Finset.mem_filter.mp hv).1).1
        have hm : (X / (v : ℝ) ^ 12) ^ (5 / 6 : ℝ) =
            X ^ (5 / 6 : ℝ) * (v : ℝ) ^ (-10 : ℝ) := by
          convert ActualDeletedDualBound.scaled_div_rpow hX0.le hvpos 12 (5 / 6 : ℝ) using 1 <;> norm_num
        rw [hm]
        ring
      _ ≤ (C₃ * X ^ (5 / 6 : ℝ) * logUpperLoss X) * Z :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg (by positivity) (logUpperLoss_nonneg hX))
      _ = _ := by ring
  have hsmallSum : (∑ v ∈ S₁,
      ActualDeletedDualBound.weightedDeletedMean w (X / (v : ℝ) ^ 12) v (T v) (fun _ => 1)) ≤
        (C₂ * D) * X ^ (5 / 6 : ℝ) * logUpperLoss X := by
    have hb := hterminal X V₀ hX0 hV₀ S₁ (by
      intro v hv
      obtain ⟨hvS, hsmall⟩ := Finset.mem_filter.mp hv
      exact ⟨(hS v hvS).1, (hS v hvS).2, (lt_of_not_ge hsmall).le⟩)
      T (fun v hv => hpositive v (Finset.mem_filter.mp hv).1)
      (fun v hv => hupper v (Finset.mem_filter.mp hv).1)
      (fun _ => 1) (by intro n; norm_num)
    have hp : V₀ ≤ D * X ^ (5 / 6 : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)) hD.le
    calc
      _ ≤ C₂ * V₀ := hb
      _ ≤ C₂ * (D * X ^ (5 / 6 : ℝ)) := mul_le_mul_of_nonneg_left hp hC₂.le
      _ ≤ (C₂ * (D * X ^ (5 / 6 : ℝ))) * logUpperLoss X :=
        le_mul_of_one_le_right (by positivity) (logUpperLoss_ge_one hX)
      _ = _ := by ring
  rw [← Finset.sum_filter_add_sum_filter_not S (fun v : ℕ => 2 ≤ X / (v : ℝ) ^ 12)]
  exact (add_le_add hlargeSum hsmallSum).trans_eq (by ring)

#print axioms logUpper_choice_quotient
#print axioms actualDeletedCovarianceScale_le_raw
#print axioms actual_conductor_logarithmic_v_sum_of_scale_bounds

end EllipticFirstMoment
