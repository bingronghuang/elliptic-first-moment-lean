import EllipticFirstMoment.ActualConductorDualSum
import EllipticFirstMoment.DivisorGrowth

set_option autoImplicit false

/-!
# A linear smoothing bound at bounded heights

The divisor estimate with exponent one half bounds the actual central
Euler coefficient uniformly. The zero-degree exponential estimate then
gives O(T), for every positive length T. On the fixed compact model box
this yields a weighted O(V) bound, and the full deletion and scaling sums
remain O(V). This supplies the terminal-height part of eq:combined for
general U, without specializing U=X^(2/3).

This source awaits root-controlled compilation and printed-axiom review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem formalTwistedCentralCoefficient_uniform_bound (hH : PrimeCubicHasseInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℤ, ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      ∀ n : ℕ, ‖formalTwistedCentralCoefficient a b α n‖ ≤ C := by
  obtain ⟨C, hC, hdiv⟩ := card_divisors_pow_subpolynomial 1
    (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨C, hC, ?_⟩
  intro a b α hα n
  by_cases hn : n = 0
  · subst n
    simpa only [formalTwistedCentralCoefficient_zero, norm_zero] using hC.le
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
  have hd : (n.divisors.card : ℝ) ≤ C * Real.sqrt (n : ℝ) := by
    simpa only [pow_one, Real.sqrt_eq_rpow] using hdiv n (Nat.pos_of_ne_zero hn)
  have hcoeff := (formalCoefficient0_abs_le_divisors hH a b n).trans hd
  unfold formalTwistedCentralCoefficient
  rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs.le]
  calc
    _ ≤ |formalCoefficient0 a b n| / Real.sqrt (n : ℝ) :=
      (mul_le_mul_of_nonneg_left (hα n)
        (div_nonneg (abs_nonneg _) hs.le)).trans_eq (mul_one _)
    _ ≤ C := (div_le_iff₀ hs).mpr hcoeff

namespace BoundedHeightLinear

theorem exponential_kernel_le {q : ℝ} (hq : 0 < q) :
    Real.exp (-q) * (1 + q⁻¹) ≤ q⁻¹ := by
  apply (mul_le_mul_iff_of_pos_right hq).mp
  calc
    _ = (q + 1) * Real.exp (-q) := by
      field_simp [hq.ne']
      <;> ring
    _ ≤ Real.exp q * Real.exp (-q) :=
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp q) (Real.exp_nonneg _)
    _ = q⁻¹ * q := by rw [← Real.exp_add]; simp [hq.ne']

end BoundedHeightLinear

/-- The constant is uniform over all primitive nonsingular models,
bounded coefficients, and every positive smoothing length. -/
theorem actualSmoothedPolynomial_norm_le_linear (hH : PrimeCubicHasseInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ E : ShortModel, E.Primitive → E.discriminant ≠ 0 →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) → ∀ T : ℝ, 0 < T →
        ‖actualSmoothedPolynomial E α T‖ ≤ C * T := by
  obtain ⟨C, hC, hcoeff⟩ := formalTwistedCentralCoefficient_uniform_bound hH
  refine ⟨C, hC, ?_⟩
  intro E hE hΔ α hα T hT
  have hq : 0 < Real.pi / T := div_pos Real.pi_pos hT
  have hc (n : ℕ) : ‖formalTwistedCentralCoefficient E.a E.b α n‖ ≤
      C * (n : ℝ) ^ (0 : ℕ) := by
    simpa only [pow_zero, mul_one] using hcoeff E.a E.b α hα n
  have ht := (exponential_truncation_bound (formalTwistedCentralCoefficient E.a E.b α)
    hC.le hq (le_of_eq (by ring : 2 * (Real.pi / T) = 2 * Real.pi / T)) 0 1 hc).2
  have hexp (n : ℕ) : -(2 * Real.pi / T) * (n : ℝ) =
      -(2 * Real.pi * (n : ℝ) / T) := by ring
  simp only [Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, pow_zero, div_one,
    mul_one, Finset.sum_range_one, formalTwistedCentralCoefficient_zero,
    zero_mul, sub_zero, hexp] at ht
  rw [← formalSmoothedPolynomial_eq_actual E hE hΔ α T]
  calc
    _ ≤ C * Real.exp (-(Real.pi / T)) * (1 + (Real.pi / T)⁻¹) := ht
    _ = C * (Real.exp (-(Real.pi / T)) * (1 + (Real.pi / T)⁻¹)) := by ring
    _ ≤ C * (Real.pi / T)⁻¹ :=
      mul_le_mul_of_nonneg_left (BoundedHeightLinear.exponential_kernel_le hq) hC.le
    _ = C * (T / Real.pi) := by rw [inv_div]
    _ ≤ C * T := mul_le_mul_of_nonneg_left
      (div_le_self hT.le ((by norm_num : (1 : ℝ) ≤ 3).trans Real.pi_gt_three.le)) hC.le

theorem compact_actual_varyingLength_weighted_mean_bounded_height_linear
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 0 < X → X ≤ 2 → ∀ V : ℝ, 0 < V →
      ∀ T : ShortModel → ℝ,
        (∀ E : ShortModel, E.Primitive → E.discriminant ≠ 0 →
          ActualCompactUpper.heightModelWeight w X E ≠ 0 → 0 < T E) →
        (∀ E : ShortModel, E.Primitive → E.discriminant ≠ 0 →
          ActualCompactUpper.heightModelWeight w X E ≠ 0 → T E ≤ V) →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      (∑' E : ShortModel, if E.Primitive ∧ E.discriminant ≠ 0 then
        (ActualCompactUpper.heightModelWeight w X E).re *
          ‖actualSmoothedPolynomial E α (T E)‖ else 0) ≤ C * V := by
  obtain ⟨K, hK, hsupport⟩ := ActualWeightedSmoothedBound.bounded_height_support w hc
  obtain ⟨W, hW, hweight⟩ := ActualWeightedSmoothedBound.heightModelWeight_norm_bound w hc
  obtain ⟨A, hA, hnorm⟩ := actualSmoothedPolynomial_norm_le_linear hH
  let B := ActualWeightedSmoothedBound.modelBox (2 * K)
  refine ⟨((B.card : ℝ) + 1) * W * A, by positivity, ?_⟩
  intro X hX hX2 V hV T hT hTV α hα
  let S := ActualCompactUpper.compactPrimitiveModels w hc X hX
  have hS : ∀ E ∈ S, ActualCompactUpper.heightModelWeight w X E ≠ 0 ∧
      E.Primitive ∧ E.discriminant ≠ 0 :=
    fun E hE => (ActualCompactUpper.mem_compactPrimitiveModels w hc hX E).mp hE
  have hsub : S ⊆ B := fun E hE =>
    (hsupport X hX hX2 E (hS E hE).2.2 (hS E hE).1).1
  have hcard : (S.card : ℝ) ≤ (B.card : ℝ) + 1 := by
    have hh : (S.card : ℝ) ≤ B.card := by exact_mod_cast Finset.card_le_card hsub
    linarith
  rw [ActualCompactUpper.compact_primitive_weighted_tsum w hc hX]
  calc
    _ ≤ ∑ _E ∈ S, W * (A * V) := by
      apply Finset.sum_le_sum
      intro E hE
      have hn := (hnorm E (hS E hE).2.1 (hS E hE).2.2 α hα (T E)
        (hT E (hS E hE).2.1 (hS E hE).2.2 (hS E hE).1)).trans
        (mul_le_mul_of_nonneg_left
          (hTV E (hS E hE).2.1 (hS E hE).2.2 (hS E hE).1) hA.le)
      exact mul_le_mul ((Complex.re_le_norm _).trans (hweight X E)) hn
        (norm_nonneg _) hW.le
    _ = (S.card : ℝ) * (W * (A * V)) := by simp
    _ ≤ ((B.card : ℝ) + 1) * (W * (A * V)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

theorem actual_deleted_weighted_mean_bounded_height_linear
    (hH : PrimeCubicHasseInput) {η : ℝ} (hη : 0 < η)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw0 : ∀ z, 0 ≤ (w z).re)
    (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 0 < Y → Y ≤ 2 → ∀ V : ℝ, 0 < V →
      ∀ v : ℕ, 0 < v → v.Coprime 6 → ∀ T : ℕ → ShortModel → ℝ,
        (∀ d ∈ (EulerDeletion.radical v ^ 2).divisors, ∀ E : ShortModel,
          E.Primitive → E.discriminant ≠ 0 →
          ActualCompactUpper.heightModelWeight w Y E ≠ 0 → 0 < T d E) →
        (∀ d ∈ (EulerDeletion.radical v ^ 2).divisors, ∀ E : ShortModel,
          E.Primitive → E.discriminant ≠ 0 →
          ActualCompactUpper.heightModelWeight w Y E ≠ 0 → T d E ≤ V) →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      ActualDeletedDualBound.weightedDeletedMean w Y v T α ≤ C * (v : ℝ) ^ η * V := by
  obtain ⟨C₀, hC₀, hmean⟩ :=
    compact_actual_varyingLength_weighted_mean_bounded_height_linear hH w hc
  obtain ⟨C₁, hC₁, hdiv⟩ := EulerDeletion.primeDeletionMajorant_subpolynomial hη
  refine ⟨C₀ * C₁, mul_pos hC₀ hC₁, ?_⟩
  intro Y hY hY2 V hV v hv hv6 T hT hTV α hα
  calc
    _ ≤ ∑ d ∈ (EulerDeletion.radical v ^ 2).divisors,
        (EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) d / Real.sqrt d) *
          (∑' E : ShortModel, if E.Primitive ∧ E.discriminant ≠ 0 then
            (ActualCompactUpper.heightModelWeight w Y E).re *
              ‖actualSmoothedPolynomial E α (T d E)‖ else 0) :=
      ActualDeletedDualBound.weightedDeletedMean_le_majorant hH w hw0 hc hY hv6 T α
    _ ≤ ∑ d ∈ (EulerDeletion.radical v ^ 2).divisors,
        (EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) d / Real.sqrt d) * (C₀ * V) := by
      apply Finset.sum_le_sum
      intro d hd
      exact mul_le_mul_of_nonneg_left
        (hmean Y hY hY2 V hV (T d) (hT d hd) (hTV d hd) α hα)
        (div_nonneg (ActualDeletedDualBound.deletionMajorant_nonneg v d) (Real.sqrt_nonneg _))
    _ = (∑ d ∈ (EulerDeletion.radical v ^ 2).divisors,
        EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) d / Real.sqrt d) * (C₀ * V) :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ (C₁ * (v : ℝ) ^ η) * (C₀ * V) :=
      mul_le_mul_of_nonneg_right (hdiv v hv) (by positivity)
    _ = _ := by ring

theorem actual_deleted_bounded_height_v_sum_linear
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
        C * V := by
  obtain ⟨C₀, hC₀, hmean⟩ := actual_deleted_weighted_mean_bounded_height_linear hH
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
        C₀ * V * (v : ℝ) ^ (-19 / 2 : ℝ) := by
    intro v hv
    have hvpos : (0 : ℝ) < v := by exact_mod_cast (hR v hv).1
    have h := hmean (X / (v : ℝ) ^ 12) (by positivity) (hR v hv).2.2
      (V / (v : ℝ) ^ 10) (by positivity) v (hR v hv).1 (hR v hv).2.1
      (T v) (hT v hv) (hTV v hv) α hα
    have hscale : V / (v : ℝ) ^ 10 = V * (v : ℝ) ^ (-10 : ℝ) := by
      simpa using ActualDeletedDualBound.scaled_div_rpow hV.le hvpos 10 1
    have hprod : (v : ℝ) ^ (1 / 2 : ℝ) * (v : ℝ) ^ (-10 : ℝ) =
        (v : ℝ) ^ (-19 / 2 : ℝ) := by
      rw [← Real.rpow_add hvpos]
      norm_num
    exact h.trans_eq (by rw [hscale]; calc
      _ = C₀ * V * ((v : ℝ) ^ (1 / 2 : ℝ) * (v : ℝ) ^ (-10 : ℝ)) := by ring
      _ = _ := by rw [hprod])
  have hsum : (∑ v ∈ R, (v : ℝ) ^ (-19 / 2 : ℝ)) ≤ Z := by
    have h := hs.sum_le_tsum R (fun v _ => Real.rpow_nonneg (Nat.cast_nonneg v) _)
    dsimp only [Z]
    linarith
  calc
    _ ≤ ∑ v ∈ R, C₀ * V * (v : ℝ) ^ (-19 / 2 : ℝ) := Finset.sum_le_sum hterm
    _ = (C₀ * V) * (∑ v ∈ R, (v : ℝ) ^ (-19 / 2 : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ (C₀ * V) * Z := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

#print axioms formalTwistedCentralCoefficient_uniform_bound
#print axioms BoundedHeightLinear.exponential_kernel_le
#print axioms actualSmoothedPolynomial_norm_le_linear
#print axioms compact_actual_varyingLength_weighted_mean_bounded_height_linear
#print axioms actual_deleted_weighted_mean_bounded_height_linear
#print axioms actual_deleted_bounded_height_v_sum_linear

end EllipticFirstMoment
