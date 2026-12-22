import EllipticFirstMoment.RawSmoothedFirstMoment
import EllipticFirstMoment.ActualConductorDualSum

set_option autoImplicit false

/-!
# The manuscript's actual upper-bound choice U=X^(2/3)

The signed formal first mean and the actual-conductor dual means are
specialized to the same U. The positive exponent eta is chosen before
all scales, with eta<1 and 2*eta<=epsilon. The large and terminal height
ranges are then combined over an arbitrary finite actual scaling set.
Every mean bound is obtained from the previously proved manuscript chain;
none is an input to this file.

This source awaits root-controlled compilation and printed-axiom review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

namespace ActualUpperChoice

theorem exists_small_exponent {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ 2 * η ≤ ε := by
  refine ⟨min (ε / 2) (1 / 2), lt_min (by positivity) (by norm_num), ?_, ?_⟩
  · exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  · have := min_le_left (ε / 2) (1 / 2)
    linarith

theorem choice_quotient {X : ℝ} (hX : 0 < X) (D : ℝ) :
    D * X / X ^ (2 / 3 : ℝ) = D * X ^ (1 / 3 : ℝ) := by
  have hquot : X / X ^ (2 / 3 : ℝ) = X ^ (1 / 3 : ℝ) := by
    calc
      _ = X ^ (1 : ℝ) / X ^ (2 / 3 : ℝ) := by rw [Real.rpow_one]
      _ = X ^ ((1 : ℝ) - 2 / 3) := (Real.rpow_sub hX 1 (2 / 3)).symm
      _ = _ := by norm_num
  rw [mul_div_assoc, hquot]

theorem raw_choice_shape {X : ℝ} (hX : 1 ≤ X) :
    1 + X ^ (-(2 / 3 : ℝ)) * X ^ (2 / 3 : ℝ) +
        X ^ (-(1 / 3 : ℝ)) * Real.sqrt (X ^ (2 / 3 : ℝ)) +
        X ^ (-(7 / 6 : ℝ)) * (X ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) ≤ 4 := by
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  have hfirst : X ^ (-(2 / 3 : ℝ)) * X ^ (2 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add hXpos]
    norm_num
  have hsqrt : Real.sqrt (X ^ (2 / 3 : ℝ)) = X ^ (1 / 3 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hXpos.le]
    norm_num
  have hsecond : X ^ (-(1 / 3 : ℝ)) * Real.sqrt (X ^ (2 / 3 : ℝ)) = 1 := by
    rw [hsqrt, ← Real.rpow_add hXpos]
    norm_num
  have hthird : X ^ (-(7 / 6 : ℝ)) * (X ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) =
      X ^ (-(1 / 6 : ℝ)) := by
    rw [← Real.rpow_mul hXpos.le, ← Real.rpow_add hXpos]
    norm_num
  have hsmall := Real.rpow_le_one_of_one_le_of_nonpos hX (by norm_num : -(1 / 6 : ℝ) ≤ 0)
  rw [hfirst, hsecond, hthird]
  linarith

theorem dual_choice_shape {X D : ℝ} (hX : 1 ≤ X) (hD : 0 < D) :
    1 + X ^ (-(1 / 3 : ℝ)) * (D * X ^ (1 / 3 : ℝ)) +
        X ^ (-(1 / 6 : ℝ)) * Real.sqrt (D * X ^ (1 / 3 : ℝ)) +
        X ^ (-(7 / 12 : ℝ)) * (D * X ^ (1 / 3 : ℝ)) ^ (3 / 2 : ℝ) ≤
      1 + D + Real.sqrt D + D ^ (3 / 2 : ℝ) := by
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  have hfirst : X ^ (-(1 / 3 : ℝ)) * (D * X ^ (1 / 3 : ℝ)) = D := by
    calc
      _ = D * (X ^ (-(1 / 3 : ℝ)) * X ^ (1 / 3 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hXpos]; norm_num
  have hsqrt : Real.sqrt (D * X ^ (1 / 3 : ℝ)) = Real.sqrt D * X ^ (1 / 6 : ℝ) := by
    simp only [Real.sqrt_eq_rpow]
    rw [Real.mul_rpow hD.le (Real.rpow_nonneg hXpos.le _), ← Real.rpow_mul hXpos.le]
    norm_num
  have hsecond : X ^ (-(1 / 6 : ℝ)) * Real.sqrt (D * X ^ (1 / 3 : ℝ)) = Real.sqrt D := by
    rw [hsqrt]
    calc
      _ = Real.sqrt D * (X ^ (-(1 / 6 : ℝ)) * X ^ (1 / 6 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hXpos]; norm_num
  have hthird : X ^ (-(7 / 12 : ℝ)) * (D * X ^ (1 / 3 : ℝ)) ^ (3 / 2 : ℝ) =
      D ^ (3 / 2 : ℝ) * X ^ (-(1 / 12 : ℝ)) := by
    rw [Real.mul_rpow hD.le (Real.rpow_nonneg hXpos.le _), ← Real.rpow_mul hXpos.le]
    calc
      _ = D ^ (3 / 2 : ℝ) * (X ^ (-(7 / 12 : ℝ)) * X ^ ((1 / 3 : ℝ) * (3 / 2 : ℝ))) := by ring
      _ = _ := by rw [← Real.rpow_add hXpos]; norm_num
  have hsmall := mul_le_mul_of_nonneg_left
    (Real.rpow_le_one_of_one_le_of_nonpos hX (by norm_num : -(1 / 12 : ℝ) ≤ 0))
    (Real.rpow_nonneg hD.le (3 / 2 : ℝ))
  rw [hfirst, hsecond, hthird]
  nlinarith

theorem raw_choice_small_power {X η ε : ℝ} (hX : 1 ≤ X) (hη : 0 ≤ η) (hηε : 2 * η ≤ ε) :
    (X * X ^ (2 / 3 : ℝ)) ^ η ≤ X ^ ε := by
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  have hU : X ^ (2 / 3 : ℝ) ≤ X := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX
      (by norm_num : (2 / 3 : ℝ) ≤ 1)
  calc
    _ ≤ (X ^ 2) ^ η := Real.rpow_le_rpow (by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_left hU hXpos.le]) hη
    _ = X ^ (2 * η) := (Real.rpow_natCast_mul hXpos.le 2 η).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX hηε

theorem dual_choice_small_power {X D η ε : ℝ} (hX : 1 ≤ X) (hD : 0 ≤ D)
    (hη : 0 ≤ η) (hηε : 2 * η ≤ ε) :
    (X * (1 + D * X ^ (1 / 3 : ℝ))) ^ η ≤ (1 + D) ^ η * X ^ ε := by
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  have hXthird : X ^ (1 / 3 : ℝ) ≤ X := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX
      (by norm_num : (1 / 3 : ℝ) ≤ 1)
  have hsum : 1 + D * X ^ (1 / 3 : ℝ) ≤ (1 + D) * X := by
    have h := mul_le_mul_of_nonneg_left hXthird hD
    nlinarith
  calc
    _ ≤ ((1 + D) * X ^ 2) ^ η := Real.rpow_le_rpow (by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_left hsum hXpos.le]) hη
    _ = (1 + D) ^ η * X ^ (2 * η) := by
      rw [Real.mul_rpow (by positivity) (sq_nonneg X), ← Real.rpow_natCast_mul hXpos.le]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hX hηε) (by positivity)

end ActualUpperChoice

/-- The actual signed formal first mean after the manuscript's choice. -/
theorem formalSmoothedNonsingularSum_upper_choice
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) {ε : ℝ} (hε : 0 < ε)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      ‖∑' E : ShortModel, ActualCompactUpper.heightModelWeight w X E *
        (if E.discriminant ≠ 0 then formalSmoothedPolynomial E.a E.b α (X ^ (2 / 3 : ℝ)) else 0)‖ ≤
          C * X ^ (5 / 6 + ε : ℝ) := by
  obtain ⟨η, hη, _hη1, hηε⟩ := ActualUpperChoice.exists_small_exponent hε
  obtain ⟨C, hC, hmean⟩ := formalSmoothedNonsingularSum_height_bound poisson hMS hH hη w hc
  refine ⟨4 * C, by positivity, ?_⟩
  intro X hX α hα
  have hX1 : 1 ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  have h := hmean X hX (X ^ (2 / 3 : ℝ)) (Real.one_le_rpow hX1 (by norm_num)) α hα
  have hpower := ActualUpperChoice.raw_choice_small_power hX1 hη.le hηε
  have hshape := ActualUpperChoice.raw_choice_shape hX1
  calc
    _ ≤ C * X ^ (5 / 6 : ℝ) * (X * X ^ (2 / 3 : ℝ)) ^ η *
        (1 + X ^ (-(2 / 3 : ℝ)) * X ^ (2 / 3 : ℝ) +
          X ^ (-(1 / 3 : ℝ)) * Real.sqrt (X ^ (2 / 3 : ℝ)) +
          X ^ (-(7 / 6 : ℝ)) * (X ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)) := h
    _ ≤ (C * X ^ (5 / 6 : ℝ) * X ^ ε) * 4 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpower (by positivity)) hshape (by positivity) (by positivity)
    _ = (4 * C) * (X ^ (5 / 6 : ℝ) * X ^ ε) := by ring
    _ = _ := by rw [← Real.rpow_add hXpos]

/-- The actual conductor dual mean on X/v^12>=2, after U=X^(2/3). -/
theorem actual_conductor_large_height_v_sum_choice
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hcond : EllipticArithmeticConductorInput)
    {ε : ℝ} (hε : 0 < ε)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      ∀ R : Finset ℕ, (∀ v ∈ R, 0 < v ∧ v.Coprime 6 ∧ 2 ≤ X / (v : ℝ) ^ 12) →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      (∑ v ∈ R, ActualDeletedDualBound.weightedDeletedMean w (X / (v : ℝ) ^ 12) v
        (fun d E => (ellipticFEConductor E.curve : ℝ) * d / X ^ (2 / 3 : ℝ)) α) ≤
          C * X ^ (5 / 6 + ε : ℝ) := by
  obtain ⟨η, hη, hη1, hηε⟩ := ActualUpperChoice.exists_small_exponent hε
  obtain ⟨D, C, hD, hC, hmean⟩ :=
    actual_conductor_large_height_v_sum_bound poisson hMS hH hcond hη hη1 w hw hw0 hc
  let B : ℝ := 1 + D + Real.sqrt D + D ^ (3 / 2 : ℝ)
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨C * (1 + D) ^ η * B, by positivity, ?_⟩
  intro X hX R hR α hα
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  have h := hmean X (X ^ (2 / 3 : ℝ)) hXpos (by positivity) R hR α hα
  rw [ActualUpperChoice.choice_quotient hXpos D] at h
  have hpower := ActualUpperChoice.dual_choice_small_power hX hD.le hη.le hηε
  have hshape := ActualUpperChoice.dual_choice_shape hX hD
  calc
    _ ≤ C * X ^ (5 / 6 : ℝ) * (X * (1 + D * X ^ (1 / 3 : ℝ))) ^ η *
        (1 + X ^ (-(1 / 3 : ℝ)) * (D * X ^ (1 / 3 : ℝ)) +
          X ^ (-(1 / 6 : ℝ)) * Real.sqrt (D * X ^ (1 / 3 : ℝ)) +
          X ^ (-(7 / 12 : ℝ)) * (D * X ^ (1 / 3 : ℝ)) ^ (3 / 2 : ℝ)) := h
    _ ≤ (C * X ^ (5 / 6 : ℝ) * ((1 + D) ^ η * X ^ ε)) * B :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpower (by positivity)) hshape (by positivity) (by positivity)
    _ = (C * (1 + D) ^ η * B) * (X ^ (5 / 6 : ℝ) * X ^ ε) := by ring
    _ = _ := by rw [← Real.rpow_add hXpos]

/-- The full finite scaling sum, including terminal heights, at actual
conductor lengths. Only positivity and coprimality constrain its index set. -/
theorem actual_conductor_all_height_v_sum_choice
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hcond : EllipticArithmeticConductorInput)
    {ε : ℝ} (hε : 0 < ε)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      ∀ R : Finset ℕ, (∀ v ∈ R, 0 < v ∧ v.Coprime 6) →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      (∑ v ∈ R, ActualDeletedDualBound.weightedDeletedMean w (X / (v : ℝ) ^ 12) v
        (fun d E => (ellipticFEConductor E.curve : ℝ) * d / X ^ (2 / 3 : ℝ)) α) ≤
          C * X ^ (5 / 6 + ε : ℝ) := by
  obtain ⟨C₀, hC₀, hlarge⟩ :=
    actual_conductor_large_height_v_sum_choice poisson hMS hH hcond hε w hw hw0 hc
  obtain ⟨C₁, hC₁, hsmall⟩ := actual_conductor_bounded_height_v_sum_choice hH hcond w hw0 hc
  refine ⟨C₀ + C₁, add_pos hC₀ hC₁, ?_⟩
  intro X hX R hR α hα
  let R₀ : Finset ℕ := R.filter (fun v : ℕ => 2 ≤ X / (v : ℝ) ^ 12)
  let R₁ : Finset ℕ := R.filter (fun v : ℕ => ¬ 2 ≤ X / (v : ℝ) ^ 12)
  have hR₀ : ∀ v ∈ R₀, 0 < v ∧ v.Coprime 6 ∧ 2 ≤ X / (v : ℝ) ^ 12 := by
    intro v hv
    obtain ⟨hvR, hvY⟩ := Finset.mem_filter.mp hv
    exact ⟨(hR v hvR).1, (hR v hvR).2, hvY⟩
  have hR₁ : ∀ v ∈ R₁, 0 < v ∧ v.Coprime 6 ∧ X / (v : ℝ) ^ 12 ≤ 2 := by
    intro v hv
    obtain ⟨hvR, hvY⟩ := Finset.mem_filter.mp hv
    exact ⟨(hR v hvR).1, (hR v hvR).2, (lt_of_not_ge hvY).le⟩
  have h₀ := hlarge X hX R₀ hR₀ α hα
  have h₁ := hsmall X hX R₁ hR₁ α hα
  have hpower : X ^ (5 / 6 : ℝ) ≤ X ^ (5 / 6 + ε : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have h₁' := h₁.trans (mul_le_mul_of_nonneg_left hpower hC₁.le)
  rw [← Finset.sum_filter_add_sum_filter_not R (fun v : ℕ => 2 ≤ X / (v : ℝ) ^ 12)]
  exact (add_le_add h₀ h₁').trans_eq (by ring)

/-- The two actual contributions are bounded together at the same choice
of U, uniformly over every finite canonical scaling set. -/
theorem actual_formal_first_mean_add_conductor_dual_upper_choice
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hcond : EllipticArithmeticConductorInput)
    {ε : ℝ} (hε : 0 < ε)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
      ∀ R : Finset ℕ, (∀ v ∈ R, 0 < v ∧ v.Coprime 6) →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      ‖∑' E : ShortModel, ActualCompactUpper.heightModelWeight w X E *
        (if E.discriminant ≠ 0 then formalSmoothedPolynomial E.a E.b α (X ^ (2 / 3 : ℝ)) else 0)‖ +
        (∑ v ∈ R, ActualDeletedDualBound.weightedDeletedMean w (X / (v : ℝ) ^ 12) v
          (fun d E => (ellipticFEConductor E.curve : ℝ) * d / X ^ (2 / 3 : ℝ)) α) ≤
          C * X ^ (5 / 6 + ε : ℝ) := by
  obtain ⟨C₀, hC₀, hfirst⟩ := formalSmoothedNonsingularSum_upper_choice poisson hMS hH hε w hc
  obtain ⟨C₁, hC₁, hdual⟩ := actual_conductor_all_height_v_sum_choice poisson hMS hH hcond hε w hw hw0 hc
  refine ⟨C₀ + C₁, add_pos hC₀ hC₁, ?_⟩
  intro X hX R hR α hα
  exact (add_le_add (hfirst X hX α hα) (hdual X (by linarith) R hR α hα)).trans_eq (by ring)

#print axioms ActualUpperChoice.exists_small_exponent
#print axioms ActualUpperChoice.choice_quotient
#print axioms ActualUpperChoice.raw_choice_shape
#print axioms ActualUpperChoice.dual_choice_shape
#print axioms ActualUpperChoice.raw_choice_small_power
#print axioms ActualUpperChoice.dual_choice_small_power
#print axioms formalSmoothedNonsingularSum_upper_choice
#print axioms actual_conductor_large_height_v_sum_choice
#print axioms actual_conductor_all_height_v_sum_choice
#print axioms actual_formal_first_mean_add_conductor_dual_upper_choice

end EllipticFirstMoment
