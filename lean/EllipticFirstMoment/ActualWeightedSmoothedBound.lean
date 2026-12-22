import EllipticFirstMoment.ActualCompactUpper
import EllipticFirstMoment.ActualExponentialTruncation

set_option autoImplicit false

/-!
# Weighted Cauchy and bounded heights in the upper bound

The original compact height weight gives coordinate and height bounds.
IntegerBox counts its actual lattice support; the weighted mass is not
an assumption. Weighted Cauchy then combines that mass with the already
proved varying-length square-root moment, as used before eq:v-bound.

For 0 < X <= 2 the actual support lies in a fixed integer model box.
A nonsingular model has positive integer height, so a nonempty support
also bounds X below. Hasse and the existing full exponential sum bound
give a uniform exponentially small weighted mean as V tends to zero.
This last estimate retains its explicit polynomial factor for every V>0;
it does not assert the final v-sum or the central L-value bound.

This source awaits root-controlled compilation and printed-axiom review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

namespace ActualWeightedSmoothedBound

theorem heightModelWeight_coordinate_bounds (w : 𝓢(ℝ × ℝ, ℂ))
    (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ R : ℝ, 0 < R ∧ ∀ X : ℝ, 0 < X → ∀ E : ShortModel,
      ActualCompactUpper.heightModelWeight w X E ≠ 0 →
        |(E.a : ℝ)| ≤ R * X ^ (1 / 3 : ℝ) ∧
          |(E.b : ℝ)| ≤ R * X ^ (1 / 2 : ℝ) := by
  obtain ⟨R, hR, hcoord⟩ := compact_scaledModelWeight_coordinate_bounds
    (PolynomialNonsingular.scaledSchwartzTwo_hasCompactSupport w hc
      ((4 : ℝ) ^ (1 / 3 : ℝ)) (Real.sqrt 27) (by positivity) (by positivity))
  refine ⟨R, hR, ?_⟩
  intro X hX E hE
  apply hcoord X hX E
  rwa [← ActualCompactUpper.heightModelWeight_eq_scaled w hX]

theorem heightModelWeight_norm_bound (w : 𝓢(ℝ × ℝ, ℂ))
    (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ W : ℝ, 0 < W ∧ ∀ X : ℝ, ∀ E : ShortModel,
      ‖ActualCompactUpper.heightModelWeight w X E‖ ≤ W := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous w.continuous
  refine ⟨|C| + 1, by positivity, ?_⟩
  intro X E
  exact (hC _).trans (by linarith [le_abs_self C])

/-- The radius and weight bound are chosen before the varying scale. -/
theorem heightModelWeight_control (w : 𝓢(ℝ × ℝ, ℂ))
    (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ K W : ℝ, 0 < K ∧ 0 < W ∧
      (∀ X : ℝ, ∀ E : ShortModel, ‖ActualCompactUpper.heightModelWeight w X E‖ ≤ W) ∧
      (∀ X : ℝ, 0 < X → ∀ E : ShortModel,
        ActualCompactUpper.heightModelWeight w X E ≠ 0 → (E.height : ℝ) ≤ K * X) := by
  obtain ⟨R, hR, hcoord⟩ := heightModelWeight_coordinate_bounds w hc
  obtain ⟨W, hW, hweight⟩ := heightModelWeight_norm_bound w hc
  refine ⟨4 * R ^ 3 + 27 * R ^ 2, W, by positivity, hW, hweight, ?_⟩
  intro X hX E hE
  exact E.height_le_of_scaled_coordinate_bounds hR.le hX
    (hcoord X hX E hE).1 (hcoord X hX E hE).2

/-- A finite model set is counted by its two actual coordinate projections. -/
theorem model_card_le {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (S : Finset ShortModel)
    (hS : ∀ E ∈ S, |(E.a : ℝ)| ≤ A ∧ |(E.b : ℝ)| ≤ B) :
    (S.card : ℝ) ≤ (2 * A + 1) * (2 * B + 1) := by
  have hsub : S.map ActualSmoothedMoment.modelEmbedding ⊆
      (S.image ShortModel.a).product (S.image ShortModel.b) := by
    intro p hp
    obtain ⟨E, hE, rfl⟩ := Finset.mem_map.mp hp
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨E, hE, rfl⟩, Finset.mem_image.mpr ⟨E, hE, rfl⟩⟩
  have hcard : S.card ≤ (S.image ShortModel.a).card * (S.image ShortModel.b).card := by
    simpa only [Finset.card_map, Finset.product_eq_sprod, Finset.card_product] using
      Finset.card_le_card hsub
  have ha := integer_box_card_le hA (S.image ShortModel.a) (by
    intro a ha
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp ha
    exact (hS E hE).1)
  have hb := integer_box_card_le hB (S.image ShortModel.b) (by
    intro b hb
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hb
    exact (hS E hE).2)
  have hcardR : (S.card : ℝ) ≤
      ((S.image ShortModel.a).card : ℝ) * ((S.image ShortModel.b).card : ℝ) := by
    exact_mod_cast hcard
  exact hcardR.trans (mul_le_mul ha hb (by positivity) (by positivity))

theorem weighted_cauchy (S : Finset ShortModel) (W f : ShortModel → ℝ)
    (hW : ∀ E ∈ S, 0 ≤ W E) :
    (∑ E ∈ S, W E * f E) ≤
      Real.sqrt (∑ E ∈ S, W E) * Real.sqrt (∑ E ∈ S, W E * (f E) ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt S
    (fun E => Real.sqrt (W E)) (fun E => Real.sqrt (W E) * f E)
  have hleft : (∑ E ∈ S, Real.sqrt (W E) * (Real.sqrt (W E) * f E)) =
      ∑ E ∈ S, W E * f E := by
    apply Finset.sum_congr rfl
    intro E hE
    rw [← mul_assoc, ← pow_two, Real.sq_sqrt (hW E hE)]
  have hfirst : (∑ E ∈ S, (Real.sqrt (W E)) ^ 2) = ∑ E ∈ S, W E := by
    exact Finset.sum_congr rfl (fun E hE => Real.sq_sqrt (hW E hE))
  have hsecond : (∑ E ∈ S, (Real.sqrt (W E) * f E) ^ 2) =
      ∑ E ∈ S, W E * (f E) ^ 2 := by
    apply Finset.sum_congr rfl
    intro E hE
    rw [mul_pow, Real.sq_sqrt (hW E hE)]
  rwa [hleft, hfirst, hsecond] at h

/-- Positive integer height is a consequence of the nonsingular equation. -/
theorem height_pos_of_nonsingular (E : ShortModel) (hΔ : E.discriminant ≠ 0) :
    0 < E.height := by
  by_contra hpos
  have hz : E.height = 0 := le_antisymm (le_of_not_gt hpos) E.height_nonneg
  have ha : E.a = 0 := abs_eq_zero.mp
    (le_antisymm (by simpa only [hz] using E.abs_a_le_height) (abs_nonneg _))
  have hb : E.b = 0 := abs_eq_zero.mp
    (le_antisymm (by simpa only [hz] using E.abs_b_le_height) (abs_nonneg _))
  exact hΔ (by simp only [ShortModel.discriminant, ha, hb]; norm_num)

/-- A literal finite integer box, independent of the varying scale. -/
noncomputable def modelBox (A : ℝ) : Finset ShortModel :=
  ((Finset.Icc (-⌊A⌋) ⌊A⌋).product (Finset.Icc (-⌊A⌋) ⌊A⌋)).image
    (fun p : ℤ × ℤ => (⟨p.1, p.2⟩ : ShortModel))

theorem mem_modelBox_of_coordinate_bounds {A : ℝ} (E : ShortModel)
    (ha : |(E.a : ℝ)| ≤ A) (hb : |(E.b : ℝ)| ≤ A) : E ∈ modelBox A := by
  refine Finset.mem_image.mpr ⟨(E.a, E.b), ?_, ?_⟩
  · exact Finset.mem_product.mpr ⟨int_mem_centered_interval ha, int_mem_centered_interval hb⟩
  · cases E
    rfl

/-- Both the fixed box and the positive lower scale are proved from the weight. -/
theorem bounded_height_support (w : 𝓢(ℝ × ℝ, ℂ))
    (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 0 < X → X ≤ 2 → ∀ E : ShortModel,
      E.discriminant ≠ 0 → ActualCompactUpper.heightModelWeight w X E ≠ 0 →
        E ∈ modelBox (2 * K) ∧ 1 / K ≤ X := by
  obtain ⟨K, W, hK, _hW, _hweight, hheight⟩ := heightModelWeight_control w hc
  refine ⟨K, hK, ?_⟩
  intro X hX hX2 E hΔ hE
  have hheightX := hheight X hX E hE
  have hheight2 : (E.height : ℝ) ≤ 2 * K :=
    hheightX.trans (by nlinarith)
  have ha : |(E.a : ℝ)| ≤ 2 * K := by
    have haR : |(E.a : ℝ)| ≤ (E.height : ℝ) := by exact_mod_cast E.abs_a_le_height
    exact haR.trans hheight2
  have hb : |(E.b : ℝ)| ≤ 2 * K := by
    have hbR : |(E.b : ℝ)| ≤ (E.height : ℝ) := by exact_mod_cast E.abs_b_le_height
    exact hbR.trans hheight2
  have hheight1 : (1 : ℝ) ≤ E.height := by
    have : (1 : ℤ) ≤ E.height := by have := height_pos_of_nonsingular E hΔ; omega
    exact_mod_cast this
  refine ⟨mem_modelBox_of_coordinate_bounds E ha hb, ?_⟩
  apply (div_le_iff₀ hK).mpr
  nlinarith

end ActualWeightedSmoothedBound

/-- The weighted number of actual primitive nonsingular models is O_w(X^(5/6)). -/
theorem compact_primitive_weight_mass_height_bound (w : 𝓢(ℝ × ℝ, ℂ))
    (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
      (∑' E : ShortModel, if E.Primitive ∧ E.discriminant ≠ 0 then
        (ActualCompactUpper.heightModelWeight w X E).re else 0) ≤ C * X ^ (5 / 6 : ℝ) := by
  obtain ⟨R, hR, hcoord⟩ := ActualWeightedSmoothedBound.heightModelWeight_coordinate_bounds w hc
  obtain ⟨W, hW, hweight⟩ := ActualWeightedSmoothedBound.heightModelWeight_norm_bound w hc
  refine ⟨W * (2 * R + 1) ^ 2, by positivity, ?_⟩
  intro X hX
  have hXpos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  let S := ActualCompactUpper.compactPrimitiveModels w hc X hXpos
  have hS : ∀ E ∈ S, ActualCompactUpper.heightModelWeight w X E ≠ 0 :=
    fun E hE => ((ActualCompactUpper.mem_compactPrimitiveModels w hc hXpos E).mp hE).1
  have hcard := ActualWeightedSmoothedBound.model_card_le
    (by positivity : 0 ≤ R * X ^ (1 / 3 : ℝ))
    (by positivity : 0 ≤ R * X ^ (1 / 2 : ℝ)) S
    (fun E hE => hcoord X hXpos E (hS E hE))
  have ha1 : 1 ≤ X ^ (1 / 3 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
  have hb1 : 1 ≤ X ^ (1 / 2 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
  have ha : 2 * (R * X ^ (1 / 3 : ℝ)) + 1 ≤ (2 * R + 1) * X ^ (1 / 3 : ℝ) := by
    nlinarith
  have hb : 2 * (R * X ^ (1 / 2 : ℝ)) + 1 ≤ (2 * R + 1) * X ^ (1 / 2 : ℝ) := by
    nlinarith
  have hcard' : (S.card : ℝ) ≤ (2 * R + 1) ^ 2 * X ^ (5 / 6 : ℝ) := by
    calc
      _ ≤ (2 * (R * X ^ (1 / 3 : ℝ)) + 1) *
          (2 * (R * X ^ (1 / 2 : ℝ)) + 1) := hcard
      _ ≤ ((2 * R + 1) * X ^ (1 / 3 : ℝ)) *
          ((2 * R + 1) * X ^ (1 / 2 : ℝ)) :=
        mul_le_mul ha hb (by positivity) (by positivity)
      _ = (2 * R + 1) ^ 2 * (X ^ (1 / 3 : ℝ) * X ^ (1 / 2 : ℝ)) := by ring
      _ = _ := by rw [model_scales_product hXpos]
  have hsum : (∑' E : ShortModel, if E.Primitive ∧ E.discriminant ≠ 0 then
      (ActualCompactUpper.heightModelWeight w X E).re else 0) =
        ∑ E ∈ S, (ActualCompactUpper.heightModelWeight w X E).re := by
    simpa only [mul_one] using
      ActualCompactUpper.compact_primitive_weighted_tsum w hc hXpos (fun _ => 1)
  rw [hsum]
  calc
    _ ≤ ∑ _E ∈ S, W := Finset.sum_le_sum (fun E _hE =>
      (Complex.re_le_norm _).trans (hweight X E))
    _ = (S.card : ℝ) * W := by simp
    _ ≤ ((2 * R + 1) ^ 2 * X ^ (5 / 6 : ℝ)) * W :=
      mul_le_mul_of_nonneg_right hcard' hW.le
    _ = _ := by ring

/-- The weighted Cauchy step before eq:v-bound, with actual model-dependent lengths. -/
theorem compact_actual_varyingLength_weighted_mean_height_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) {η : ℝ} (hη : 0 < η)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ V : ℝ, 0 < V →
      ∀ T : ShortModel → ℝ,
        (∀ E : ShortModel, E.Primitive → E.discriminant ≠ 0 →
          ActualCompactUpper.heightModelWeight w X E ≠ 0 → 0 < T E) →
        (∀ E : ShortModel, E.Primitive → E.discriminant ≠ 0 →
          ActualCompactUpper.heightModelWeight w X E ≠ 0 → T E ≤ V) →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      (∑' E : ShortModel, if E.Primitive ∧ E.discriminant ≠ 0 then
        (ActualCompactUpper.heightModelWeight w X E).re *
          ‖actualSmoothedPolynomial E α (T E)‖ else 0) ≤
        C * X ^ (5 / 6 : ℝ) * (X * (1 + V)) ^ η *
          (1 + X ^ (-(1 / 3 : ℝ)) * V + X ^ (-(1 / 6 : ℝ)) * Real.sqrt V +
            X ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ)) := by
  obtain ⟨C₀, hC₀, hmass⟩ := compact_primitive_weight_mass_height_bound w hc
  obtain ⟨C₁, hC₁, hmoment⟩ :=
    compact_actual_varyingLength_sqrt_height_bound poisson hMS hH hη w hw hw0 hc
  refine ⟨Real.sqrt C₀ * C₁, mul_pos (Real.sqrt_pos.mpr hC₀) hC₁, ?_⟩
  intro X hX V hV T hT hTV α hα
  have hXpos : 0 < X := by linarith
  let S := ActualCompactUpper.compactPrimitiveModels w hc X hXpos
  let W : ShortModel → ℝ := fun E => (ActualCompactUpper.heightModelWeight w X E).re
  let f : ShortModel → ℝ := fun E => ‖actualSmoothedPolynomial E α (T E)‖
  have hW : ∀ E ∈ S, 0 ≤ W E := fun E _hE => hw0 _
  have hm : (∑ E ∈ S, W E) ≤ C₀ * X ^ (5 / 6 : ℝ) := by
    have h := hmass X hX
    have he := ActualCompactUpper.compact_primitive_weighted_tsum w hc hXpos (fun _ => 1)
    simp only [mul_one] at he
    rwa [he] at h
  have hheight : (X ^ (5 / 12 : ℝ)) ^ 2 = X ^ (5 / 6 : ℝ) := by
    rw [← Real.rpow_mul_natCast hXpos.le]
    norm_num
  have hmass_sqrt : Real.sqrt (∑ E ∈ S, W E) ≤ Real.sqrt C₀ * X ^ (5 / 12 : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    simpa only [mul_pow, Real.sq_sqrt hC₀.le, hheight] using hm
  have hmoment' := hmoment X hX V hV T hT hTV α hα
  rw [ActualCompactUpper.compact_primitive_weighted_tsum w hc hXpos] at hmoment'
  rw [ActualCompactUpper.compact_primitive_weighted_tsum w hc hXpos]
  have hprod : X ^ (5 / 12 : ℝ) * X ^ (5 / 12 : ℝ) = X ^ (5 / 6 : ℝ) := by
    rw [← pow_two, hheight]
  calc
    _ ≤ Real.sqrt (∑ E ∈ S, W E) * Real.sqrt (∑ E ∈ S, W E * (f E) ^ 2) :=
      ActualWeightedSmoothedBound.weighted_cauchy S W f hW
    _ ≤ (Real.sqrt C₀ * X ^ (5 / 12 : ℝ)) *
        (C₁ * X ^ (5 / 12 : ℝ) * (X * (1 + V)) ^ η *
          (1 + X ^ (-(1 / 3 : ℝ)) * V + X ^ (-(1 / 6 : ℝ)) * Real.sqrt V +
            X ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ))) :=
      mul_le_mul hmass_sqrt hmoment' (Real.sqrt_nonneg _) (by positivity)
    _ = (Real.sqrt C₀ * C₁) * (X ^ (5 / 12 : ℝ) * X ^ (5 / 12 : ℝ)) *
        (X * (1 + V)) ^ η *
          (1 + X ^ (-(1 / 3 : ℝ)) * V + X ^ (-(1 / 6 : ℝ)) * Real.sqrt V +
            X ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ)) := by ring
    _ = _ := by rw [hprod]

/-- The existing Hasse exponential bound in the manuscript's 2*pi/T normalization. -/
theorem actualSmoothedPolynomial_norm_le_exponential (hH : PrimeCubicHasseInput)
    (E : ShortModel) (hE : E.Primitive) (hΔ : E.discriminant ≠ 0)
    (α : ℕ → ℂ) (hα : ∀ n, ‖α n‖ ≤ 1) {T V : ℝ}
    (hT : 0 < T) (hTV : T ≤ V) :
    ‖actualSmoothedPolynomial E α T‖ ≤
      (V / Real.pi) * Real.exp (-Real.pi / V) * (1 + V / Real.pi) := by
  have hV : 0 < V := hT.trans_le hTV
  have h := actual_exponential_full_sum_le hH E hE hΔ α hα
    (div_pos hT (by positivity : 0 < 2 * Real.pi))
  have hexp (n : ℕ) : -(n : ℝ) / (T / (2 * Real.pi)) = -(2 * Real.pi * (n : ℝ) / T) := by
    field_simp [hT.ne', Real.pi_ne_zero] <;> ring
  have hscale : 2 * (T / (2 * Real.pi)) = T / Real.pi := by
    field_simp [Real.pi_ne_zero] <;> ring
  have hinv : -1 / (T / Real.pi) = -Real.pi / T := by
    field_simp [hT.ne', Real.pi_ne_zero]
  simp only [hexp, hscale, hinv] at h
  have hdiv : T / Real.pi ≤ V / Real.pi := div_le_div_of_nonneg_right hTV Real.pi_pos.le
  have hexpTV : Real.exp (-Real.pi / T) ≤ Real.exp (-Real.pi / V) := by
    apply Real.exp_le_exp.mpr
    simpa only [neg_div] using neg_le_neg (div_le_div_of_nonneg_left Real.pi_pos.le hT hTV)
  exact h.trans (mul_le_mul
    (mul_le_mul hdiv hexpTV (Real.exp_nonneg _) (by positivity))
    (add_le_add le_rfl hdiv) (by positivity) (by positivity))

/-- For bounded heights the fixed model box yields a uniform exponential mean.
No family cardinality or small-height estimate is assumed. -/
theorem compact_actual_varyingLength_weighted_mean_bounded_height
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 0 < X → X ≤ 2 → ∀ V : ℝ, 0 < V →
      ∀ T : ShortModel → ℝ,
        (∀ E : ShortModel, E.Primitive → E.discriminant ≠ 0 →
          ActualCompactUpper.heightModelWeight w X E ≠ 0 → 0 < T E) →
        (∀ E : ShortModel, E.Primitive → E.discriminant ≠ 0 →
          ActualCompactUpper.heightModelWeight w X E ≠ 0 → T E ≤ V) →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      (∑' E : ShortModel, if E.Primitive ∧ E.discriminant ≠ 0 then
        (ActualCompactUpper.heightModelWeight w X E).re *
          ‖actualSmoothedPolynomial E α (T E)‖ else 0) ≤
        C * ((V / Real.pi) * Real.exp (-Real.pi / V) * (1 + V / Real.pi)) := by
  obtain ⟨K, hK, hsupport⟩ := ActualWeightedSmoothedBound.bounded_height_support w hc
  obtain ⟨W, hW, hweight⟩ := ActualWeightedSmoothedBound.heightModelWeight_norm_bound w hc
  let B := ActualWeightedSmoothedBound.modelBox (2 * K)
  refine ⟨((B.card : ℝ) + 1) * W, by positivity, ?_⟩
  intro X hX hX2 V hV T hT hTV α hα
  let S := ActualCompactUpper.compactPrimitiveModels w hc X hX
  have hS : ∀ E ∈ S, ActualCompactUpper.heightModelWeight w X E ≠ 0 ∧
      E.Primitive ∧ E.discriminant ≠ 0 :=
    fun E hE => (ActualCompactUpper.mem_compactPrimitiveModels w hc hX E).mp hE
  have hsub : S ⊆ B := fun E hE => (hsupport X hX hX2 E (hS E hE).2.2 (hS E hE).1).1
  have hcard : (S.card : ℝ) ≤ (B.card : ℝ) + 1 := by
    have hh : (S.card : ℝ) ≤ B.card := by exact_mod_cast Finset.card_le_card hsub
    linarith
  let Q : ℝ := (V / Real.pi) * Real.exp (-Real.pi / V) * (1 + V / Real.pi)
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  rw [ActualCompactUpper.compact_primitive_weighted_tsum w hc hX]
  calc
    _ ≤ ∑ _E ∈ S, W * Q := by
      apply Finset.sum_le_sum
      intro E hE
      have hnorm := actualSmoothedPolynomial_norm_le_exponential hH E
        (hS E hE).2.1 (hS E hE).2.2 α hα
        (hT E (hS E hE).2.1 (hS E hE).2.2 (hS E hE).1)
        (hTV E (hS E hE).2.1 (hS E hE).2.2 (hS E hE).1)
      exact mul_le_mul ((Complex.re_le_norm _).trans (hweight X E)) hnorm
        (norm_nonneg _) hW.le
    _ = (S.card : ℝ) * (W * Q) := by simp
    _ ≤ ((B.card : ℝ) + 1) * (W * Q) := mul_le_mul_of_nonneg_right hcard (mul_nonneg hW.le hQ)
    _ = _ := by dsimp only [Q]; ring

#print axioms ActualWeightedSmoothedBound.heightModelWeight_coordinate_bounds
#print axioms ActualWeightedSmoothedBound.heightModelWeight_norm_bound
#print axioms ActualWeightedSmoothedBound.heightModelWeight_control
#print axioms ActualWeightedSmoothedBound.model_card_le
#print axioms ActualWeightedSmoothedBound.weighted_cauchy
#print axioms ActualWeightedSmoothedBound.height_pos_of_nonsingular
#print axioms ActualWeightedSmoothedBound.modelBox
#print axioms ActualWeightedSmoothedBound.mem_modelBox_of_coordinate_bounds
#print axioms ActualWeightedSmoothedBound.bounded_height_support
#print axioms compact_primitive_weight_mass_height_bound
#print axioms compact_actual_varyingLength_weighted_mean_height_bound
#print axioms actualSmoothedPolynomial_norm_le_exponential
#print axioms compact_actual_varyingLength_weighted_mean_bounded_height

end EllipticFirstMoment
