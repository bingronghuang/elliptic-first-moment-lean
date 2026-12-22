import EllipticFirstMoment.ActualDeletedDualBound
import EllipticFirstMoment.FunctionalConductorArithmetic
import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit false

/-!
# Actual conductor lengths and the terminal-height scaling sum

The canonical functional-equation conductor divides the actual integral
discriminant. Its comparison with 32 times the original height is proved
below. Compact support then supplies the constant in N_E*d/U <= C_w*X/(U*v^10),
using the actual divisor support d | rad(v)^2.

Both scaling sums use the actual length N_E*d/U. The range X/v^12>=2
is supplied by ActualDeletedDualBound. In the terminal range the existing
Hasse exponential estimate gives a total O_w(V+V^2), uniformly over every
finite scaling set. With U=X^(2/3) this is O_w(X^(5/6)). Thus this terminal
argument suffices for the manuscript's final choice without postulating
a bounded-height mean. Reindexing the original model sum remains separate.

This source awaits root-controlled compilation and printed-axiom review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

namespace ActualConductorDualSum

theorem discriminant_abs_le_height (E : ShortModel) :
    |E.discriminant| ≤ 32 * E.height := by
  have h : |E.discriminant| ≤ 16 * (4 * |E.a| ^ 3 + 27 * E.b ^ 2) := by
    calc
      _ = 16 * |4 * E.a ^ 3 + 27 * E.b ^ 2| := by
        simp [ShortModel.discriminant, abs_mul]
      _ ≤ 16 * (|4 * E.a ^ 3| + |27 * E.b ^ 2|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
      _ = _ := by simp [abs_mul, abs_pow, sq_abs]
  have ha : 4 * |E.a| ^ 3 ≤ E.height := le_max_left _ _
  have hb : 27 * E.b ^ 2 ≤ E.height := le_max_right _ _
  nlinarith

theorem conductor_pos_and_le_height (input : EllipticArithmeticConductorInput)
    (E : ShortModel) (hΔ : E.discriminant ≠ 0) :
    0 < (ellipticFEConductor E.curve : ℝ) ∧
      (ellipticFEConductor E.curve : ℝ) ≤ 32 * (E.height : ℝ) := by
  obtain ⟨N, ε, hFE, _hmin, _hlocal⟩ := input E hΔ
  have hNpos : 0 < ellipticFEConductor E.curve := by
    rw [ellipticFEConductor_eq_of_FE hFE]
    exact hFE.positive
  have hdiv := ellipticFEConductor_dvd_discriminant input E hΔ
  have hNat : ellipticFEConductor E.curve ≤ E.discriminant.natAbs :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hΔ)) hdiv
  have hInt : (ellipticFEConductor E.curve : ℤ) ≤ |E.discriminant| := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hNat
  have h32 : (ellipticFEConductor E.curve : ℤ) ≤ 32 * E.height :=
    hInt.trans (discriminant_abs_le_height E)
  exact ⟨by exact_mod_cast hNpos, by exact_mod_cast h32⟩

/-- The support constant is derived from the original compact weight.
No conductor-height or common dual-length bound is an extra premise. -/
theorem actual_dual_length_on_support (input : EllipticArithmeticConductorInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ D : ℝ, 0 < D ∧ ∀ X U : ℝ, 0 < X → 0 < U →
      ∀ v : ℕ, 0 < v → ∀ d ∈ (EulerDeletion.radical v ^ 2).divisors,
      ∀ E : ShortModel, E.discriminant ≠ 0 →
        ActualCompactUpper.heightModelWeight w (X / (v : ℝ) ^ 12) E ≠ 0 →
          0 < (ellipticFEConductor E.curve : ℝ) * d / U ∧
          (ellipticFEConductor E.curve : ℝ) * d / U ≤
            (D * X / U) / (v : ℝ) ^ 10 := by
  obtain ⟨K, W, hK, _hW, _hweight, hheight⟩ :=
    ActualWeightedSmoothedBound.heightModelWeight_control w hc
  refine ⟨32 * K, by positivity, ?_⟩
  intro X U hX hU v hv d hd E hΔ hE
  have hvpos : (0 : ℝ) < v := by exact_mod_cast hv
  have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
  have hcond := conductor_pos_and_le_height input E hΔ
  have hheightX := hheight (X / (v : ℝ) ^ 12) (by positivity) E hE
  have hN : (ellipticFEConductor E.curve : ℝ) ≤
      ((32 * K) * X) / (v : ℝ) ^ 12 := by
    calc
      _ ≤ 32 * (E.height : ℝ) := hcond.2
      _ ≤ 32 * (K * (X / (v : ℝ) ^ 12)) :=
        mul_le_mul_of_nonneg_left hheightX (by norm_num)
      _ = _ := by ring
  refine ⟨div_pos (mul_pos hcond.1 hdpos) hU, ?_⟩
  have h := EulerDeletion.prime_deleted_dual_length_bound hv hd
    (by positivity : 0 ≤ (32 * K) * X) hU hN
  simpa only [div_div] using h

/-- The exponential factor is at most one. The remaining two powers
give a summable v-majorant also when the terminal length is not small. -/
theorem terminal_kernel_le {V r : ℝ} (hV : 0 < V) (hr : 1 ≤ r) :
    ((V / r ^ 10) / Real.pi) * Real.exp (-Real.pi / (V / r ^ 10)) *
        (1 + (V / r ^ 10) / Real.pi) ≤ (V + V ^ 2) * r ^ (-10 : ℝ) := by
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have hL : 0 < V / r ^ 10 := by positivity
  have hpi1 : 1 ≤ Real.pi := (by norm_num : (1 : ℝ) ≤ 3).trans Real.pi_gt_three.le
  have hdiv : (V / r ^ 10) / Real.pi ≤ V / r ^ 10 := div_le_self hL.le hpi1
  have hexp : Real.exp (-Real.pi / (V / r ^ 10)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) hL.le
  have hscale : V / r ^ 10 = V * r ^ (-10 : ℝ) := by
    simpa using ActualDeletedDualBound.scaled_div_rpow hV.le hrpos 10 1
  have hrpow0 : 0 ≤ r ^ (-10 : ℝ) := Real.rpow_nonneg hrpos.le _
  have hrpow1 : r ^ (-10 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hr (by norm_num)
  have hsq : (r ^ (-10 : ℝ)) ^ 2 ≤ r ^ (-10 : ℝ) := by nlinarith
  calc
    _ ≤ (V / r ^ 10) * 1 * (1 + V / r ^ 10) :=
      mul_le_mul (mul_le_mul hdiv hexp (Real.exp_nonneg _) hL.le)
        (add_le_add le_rfl hdiv) (by positivity) (by positivity)
    _ = V * r ^ (-10 : ℝ) + V ^ 2 * (r ^ (-10 : ℝ)) ^ 2 := by rw [hscale]; ring
    _ ≤ V * r ^ (-10 : ℝ) + V ^ 2 * r ^ (-10 : ℝ) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq (sq_nonneg V))
    _ = _ := by ring

end ActualConductorDualSum

/-- Every finite terminal scaling set has a uniform full divisor/model mean.
The exponent 1/2 used in the deletion majorant is fixed internally. -/
theorem actual_deleted_bounded_height_v_sum_bound
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X V : ℝ, 0 < X → 0 < V →
      ∀ R : Finset ℕ, (∀ v ∈ R, 0 < v ∧ v.Coprime 6 ∧ X / (v : ℝ) ^ 12 ≤ 2) →
      ∀ T : ℕ → ℕ → ShortModel → ℝ,
        (∀ v ∈ R, ∀ d ∈ (EulerDeletion.radical v ^ 2).divisors, ∀ E : ShortModel,
          E.Primitive → E.discriminant ≠ 0 →
          ActualCompactUpper.heightModelWeight w (X / (v : ℝ) ^ 12) E ≠ 0 → 0 < T v d E) →
        (∀ v ∈ R, ∀ d ∈ (EulerDeletion.radical v ^ 2).divisors, ∀ E : ShortModel,
          E.Primitive → E.discriminant ≠ 0 →
          ActualCompactUpper.heightModelWeight w (X / (v : ℝ) ^ 12) E ≠ 0 →
            T v d E ≤ V / (v : ℝ) ^ 10) →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      (∑ v ∈ R, ActualDeletedDualBound.weightedDeletedMean w (X / (v : ℝ) ^ 12) v (T v) α) ≤
        C * (V + V ^ 2) := by
  obtain ⟨C₀, hC₀, hmean⟩ := actual_deleted_weighted_mean_bounded_height hH
    (by norm_num : (0 : ℝ) < 1 / 2) w hw0 hc
  have hs : Summable (fun v : ℕ => (v : ℝ) ^ (-19 / 2 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  let Z : ℝ := 1 + ∑' v : ℕ, (v : ℝ) ^ (-19 / 2 : ℝ)
  have hZ : 0 < Z := by
    have hn : 0 ≤ ∑' v : ℕ, (v : ℝ) ^ (-19 / 2 : ℝ) :=
      tsum_nonneg (fun v : ℕ => Real.rpow_nonneg (Nat.cast_nonneg v) (-19 / 2 : ℝ))
    dsimp only [Z]
    linarith
  refine ⟨C₀ * Z, mul_pos hC₀ hZ, ?_⟩
  intro X V hX hV R hR T hT hTV α hα
  have hterm : ∀ v ∈ R,
      ActualDeletedDualBound.weightedDeletedMean w (X / (v : ℝ) ^ 12) v (T v) α ≤
        C₀ * (V + V ^ 2) * (v : ℝ) ^ (-19 / 2 : ℝ) := by
    intro v hv
    have hvpos : (0 : ℝ) < v := by exact_mod_cast (hR v hv).1
    have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast (hR v hv).1
    have h := hmean (X / (v : ℝ) ^ 12) (by positivity) (hR v hv).2.2
      (V / (v : ℝ) ^ 10) (by positivity) v (hR v hv).1 (hR v hv).2.1
      (T v) (hT v hv) (hTV v hv) α hα
    have hprod : (v : ℝ) ^ (1 / 2 : ℝ) * (v : ℝ) ^ (-10 : ℝ) =
        (v : ℝ) ^ (-19 / 2 : ℝ) := by
      rw [← Real.rpow_add hvpos]
      norm_num
    calc
      _ ≤ C₀ * (v : ℝ) ^ (1 / 2 : ℝ) *
          (((V / (v : ℝ) ^ 10) / Real.pi) * Real.exp (-Real.pi / (V / (v : ℝ) ^ 10)) *
            (1 + (V / (v : ℝ) ^ 10) / Real.pi)) := h
      _ ≤ C₀ * (v : ℝ) ^ (1 / 2 : ℝ) * ((V + V ^ 2) * (v : ℝ) ^ (-10 : ℝ)) :=
        mul_le_mul_of_nonneg_left (ActualConductorDualSum.terminal_kernel_le hV hv1) (by positivity)
      _ = C₀ * (V + V ^ 2) * ((v : ℝ) ^ (1 / 2 : ℝ) * (v : ℝ) ^ (-10 : ℝ)) := by ring
      _ = _ := by rw [hprod]
  have hsum : (∑ v ∈ R, (v : ℝ) ^ (-19 / 2 : ℝ)) ≤ Z := by
    have h := hs.sum_le_tsum R (fun v _ => Real.rpow_nonneg (Nat.cast_nonneg v) _)
    dsimp only [Z]
    linarith
  calc
    _ ≤ ∑ v ∈ R, C₀ * (V + V ^ 2) * (v : ℝ) ^ (-19 / 2 : ℝ) := Finset.sum_le_sum hterm
    _ = (C₀ * (V + V ^ 2)) * (∑ v ∈ R, (v : ℝ) ^ (-19 / 2 : ℝ)) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (C₀ * (V + V ^ 2)) * Z := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-- The large-height scaling sum now has its actual conductor length;
the only conductor premise is the named classical arithmetic input. -/
theorem actual_conductor_large_height_v_sum_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hcond : EllipticArithmeticConductorInput)
    {η : ℝ} (hη : 0 < η) (hη1 : η < 1)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ D C : ℝ, 0 < D ∧ 0 < C ∧ ∀ X U : ℝ, 0 < X → 0 < U →
      ∀ R : Finset ℕ, (∀ v ∈ R, 0 < v ∧ v.Coprime 6 ∧ 2 ≤ X / (v : ℝ) ^ 12) →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      (∑ v ∈ R, ActualDeletedDualBound.weightedDeletedMean w (X / (v : ℝ) ^ 12) v
        (fun d E => (ellipticFEConductor E.curve : ℝ) * d / U) α) ≤
        C * X ^ (5 / 6 : ℝ) * (X * (1 + D * X / U)) ^ η *
          (1 + X ^ (-(1 / 3 : ℝ)) * (D * X / U) +
            X ^ (-(1 / 6 : ℝ)) * Real.sqrt (D * X / U) +
            X ^ (-(7 / 12 : ℝ)) * (D * X / U) ^ (3 / 2 : ℝ)) := by
  obtain ⟨D, hD, hlength⟩ := ActualConductorDualSum.actual_dual_length_on_support hcond w hc
  obtain ⟨C, hC, hsum⟩ := actual_deleted_weighted_v_sum_bound poisson hMS hH hη hη1 w hw hw0 hc
  refine ⟨D, C, hD, hC, ?_⟩
  intro X U hX hU R hR α hα
  apply hsum X (D * X / U) hX (by positivity) R hR
    (fun _v d E => (ellipticFEConductor E.curve : ℝ) * d / U)
  · intro v hv d hd E _hE hΔ hweight
    exact (hlength X U hX hU v (hR v hv).1 d hd E hΔ hweight).1
  · intro v hv d hd E _hE hΔ hweight
    exact (hlength X U hX hU v (hR v hv).1 d hd E hΔ hweight).2
  · exact hα

/-- The terminal scaling sum with the actual conductor lengths. -/
theorem actual_conductor_bounded_height_v_sum_bound
    (hH : PrimeCubicHasseInput) (hcond : EllipticArithmeticConductorInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw0 : ∀ z, 0 ≤ (w z).re)
    (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ D C : ℝ, 0 < D ∧ 0 < C ∧ ∀ X U : ℝ, 0 < X → 0 < U →
      ∀ R : Finset ℕ, (∀ v ∈ R, 0 < v ∧ v.Coprime 6 ∧ X / (v : ℝ) ^ 12 ≤ 2) →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      (∑ v ∈ R, ActualDeletedDualBound.weightedDeletedMean w (X / (v : ℝ) ^ 12) v
        (fun d E => (ellipticFEConductor E.curve : ℝ) * d / U) α) ≤
        C * (D * X / U + (D * X / U) ^ 2) := by
  obtain ⟨D, hD, hlength⟩ := ActualConductorDualSum.actual_dual_length_on_support hcond w hc
  obtain ⟨C, hC, hsum⟩ := actual_deleted_bounded_height_v_sum_bound hH w hw0 hc
  refine ⟨D, C, hD, hC, ?_⟩
  intro X U hX hU R hR α hα
  apply hsum X (D * X / U) hX (by positivity) R hR
    (fun _v d E => (ellipticFEConductor E.curve : ℝ) * d / U)
  · intro v hv d hd E _hE hΔ hweight
    exact (hlength X U hX hU v (hR v hv).1 d hd E hΔ hweight).1
  · intro v hv d hd E _hE hΔ hweight
    exact (hlength X U hX hU v (hR v hv).1 d hd E hΔ hweight).2
  · exact hα

/-- After U=X^(2/3), all bounded-height scaling terms contribute at most
O_w(X^(5/6)); no assumption about their number is used. -/
theorem actual_conductor_bounded_height_v_sum_choice
    (hH : PrimeCubicHasseInput) (hcond : EllipticArithmeticConductorInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw0 : ∀ z, 0 ≤ (w z).re)
    (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      ∀ R : Finset ℕ, (∀ v ∈ R, 0 < v ∧ v.Coprime 6 ∧ X / (v : ℝ) ^ 12 ≤ 2) →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      (∑ v ∈ R, ActualDeletedDualBound.weightedDeletedMean w (X / (v : ℝ) ^ 12) v
        (fun d E => (ellipticFEConductor E.curve : ℝ) * d / X ^ (2 / 3 : ℝ)) α) ≤
        C * X ^ (5 / 6 : ℝ) := by
  obtain ⟨D, C, hD, hC, hsum⟩ := actual_conductor_bounded_height_v_sum_bound hH hcond w hw0 hc
  refine ⟨C * (D + D ^ 2), by positivity, ?_⟩
  intro X hX R hR α hα
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  have h := hsum X (X ^ (2 / 3 : ℝ)) hXpos (by positivity) R hR α hα
  have hquot : X / X ^ (2 / 3 : ℝ) = X ^ (1 / 3 : ℝ) := by
    calc
      _ = X ^ (1 : ℝ) / X ^ (2 / 3 : ℝ) := by rw [Real.rpow_one]
      _ = X ^ ((1 : ℝ) - 2 / 3) := (Real.rpow_sub hXpos 1 (2 / 3)).symm
      _ = _ := by norm_num
  have hDquot : D * X / X ^ (2 / 3 : ℝ) = D * X ^ (1 / 3 : ℝ) := by
    rw [mul_div_assoc, hquot]
  have hsq : (D * X ^ (1 / 3 : ℝ)) ^ 2 = D ^ 2 * X ^ (2 / 3 : ℝ) := by
    rw [mul_pow, ← Real.rpow_mul_natCast hXpos.le]
    norm_num
  have h₁ : X ^ (1 / 3 : ℝ) ≤ X ^ (5 / 6 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
  have h₂ : X ^ (2 / 3 : ℝ) ≤ X ^ (5 / 6 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
  rw [hDquot, hsq] at h
  calc
    _ ≤ C * (D * X ^ (1 / 3 : ℝ) + D ^ 2 * X ^ (2 / 3 : ℝ)) := h
    _ ≤ C * (D * X ^ (5 / 6 : ℝ) + D ^ 2 * X ^ (5 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left h₁ hD.le) (mul_le_mul_of_nonneg_left h₂ (sq_nonneg D))) hC.le
    _ = _ := by ring

#print axioms ActualConductorDualSum.discriminant_abs_le_height
#print axioms ActualConductorDualSum.conductor_pos_and_le_height
#print axioms ActualConductorDualSum.actual_dual_length_on_support
#print axioms ActualConductorDualSum.terminal_kernel_le
#print axioms actual_deleted_bounded_height_v_sum_bound
#print axioms actual_conductor_large_height_v_sum_bound
#print axioms actual_conductor_bounded_height_v_sum_bound
#print axioms actual_conductor_bounded_height_v_sum_choice

end EllipticFirstMoment
