import EllipticFirstMoment.NonprincipalDirichletAbel

set_option autoImplicit false
set_option maxHeartbeats 800000

/-! # Linear vertical growth of the actual principal Dirichlet L-function

Abel summation for the constant coefficients gives the floor integral
for zeta on `Re s > 1`. Subtracting the linear part leaves `Int.fract`,
which is bounded by one. Analytic uniqueness for mathlib's entire
`LFunctionTrivChar₁ 1` continues this formula to `Re s > 0`.
The finite Euler factors then give an explicit linear vertical bound
for the principal character on each fixed positive-real-part strip,
away from `abs (Im s) < 1`.

No growth estimate for zeta or a Dirichlet L-function is an assumption.
The constant depends explicitly on the displayed modulus and the strip.
This module does not assert the subsequent Mellin contour application.
New source awaiting root-controlled compilation and axiom audit.
-/

namespace EllipticFirstMoment

open MeasureTheory Set Filter Asymptotics
open scoped Classical Topology

noncomputable def zetaFractAmplitude : ℝ → ℂ :=
  (Ioi (1 : ℝ)).indicator (fun x : ℝ => ((Int.fract x : ℝ) : ℂ))

theorem zetaFractAmplitude_measurable : Measurable zetaFractAmplitude :=
  (Complex.continuous_ofReal.measurable.comp
    (measurable_fract : Measurable (Int.fract : ℝ → ℝ))).indicator measurableSet_Ioi

theorem zetaFractAmplitude_norm_le (x : ℝ) : ‖zetaFractAmplitude x‖ ≤ 1 := by
  by_cases hx : x ∈ Ioi (1 : ℝ)
  · simp only [zetaFractAmplitude, indicator_of_mem hx, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg x)]
    exact (Int.fract_lt_one x).le
  · simp only [zetaFractAmplitude, indicator_of_notMem hx, norm_zero, zero_le_one]

theorem zetaFractAmplitude_locallyIntegrable :
    LocallyIntegrable zetaFractAmplitude (volume : Measure ℝ) := by
  apply (locallyIntegrable_iff (f := zetaFractAmplitude) (μ := (volume : Measure ℝ))).mpr
  intro K hK
  exact Measure.integrableOn_of_bounded hK.measure_ne_top
    zetaFractAmplitude_measurable.aestronglyMeasurable
    (Eventually.of_forall zetaFractAmplitude_norm_le)

theorem zetaFractAmplitude_isBigO_atTop :
    zetaFractAmplitude =O[atTop] (fun x : ℝ => x ^ (-(0 : ℝ))) := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
  simpa only [neg_zero, Real.rpow_zero, norm_one, mul_one] using
    zetaFractAmplitude_norm_le x

theorem zetaFractAmplitude_isBigO_zero (b : ℝ) :
    zetaFractAmplitude =O[𝓝[>] 0] (fun x : ℝ => x ^ (-b)) := by
  refine IsBigO.of_bound 0 ?_
  have he : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1 :=
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [he] with x hx
  simp only [zetaFractAmplitude,
    indicator_of_notMem (show x ∉ Ioi (1 : ℝ) from not_lt.mpr hx.le), norm_zero,
    zero_mul, le_refl]

theorem zetaFract_mellin_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (mellin zetaFractAmplitude) (-s) := by
  apply mellin_differentiableAt_of_isBigO_rpow
    (zetaFractAmplitude_locallyIntegrable.locallyIntegrableOn _)
    zetaFractAmplitude_isBigO_atTop
    (show (-s).re < 0 by simpa only [Complex.neg_re] using neg_lt_zero.mpr hs)
    (zetaFractAmplitude_isBigO_zero ((-s).re - 1))
  linarith

theorem zetaFract_mellin_eq_integral (s : ℂ) :
    mellin zetaFractAmplitude (-s) =
      ∫ x in Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
  have heq : (fun x : ℝ => (x : ℂ) ^ (-s - 1) • zetaFractAmplitude x) =
      (Ioi (1 : ℝ)).indicator
        (fun x : ℝ => ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))) := by
    funext x
    by_cases hx : x ∈ Ioi (1 : ℝ)
    · simp only [zetaFractAmplitude, indicator_of_mem hx, smul_eq_mul]
      rw [show -s - 1 = -(s + 1) by ring, mul_comm]
    · simp only [zetaFractAmplitude, indicator_of_notMem hx, smul_zero]
  have hset : Ioi (0 : ℝ) ∩ Ioi 1 = Ioi 1 :=
    inter_eq_right.mpr (Ioi_subset_Ioi_iff.mpr zero_le_one)
  rw [mellin, heq, setIntegral_indicator measurableSet_Ioi, hset]

theorem zetaFract_integrand_norm_le (s : ℂ) {x : ℝ} (hx : 1 < x) :
    ‖((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))‖ ≤ x ^ (-(s.re + 1)) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Int.fract_nonneg x),
    Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hx)]
  simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (zero_lt_one.trans hx).le _)
    (Int.fract_lt_one x).le

theorem zetaFract_integrand_integrable {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ =>
      ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))) (Ioi 1) := by
  have hpow : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (-(s + 1))) (Ioi 1) := by
    intro x hx
    exact (Complex.continuousAt_ofReal_cpow_const _ _
      (Or.inr (zero_lt_one.trans hx).ne')).continuousWithinAt
  apply (integrableOn_Ioi_rpow_of_lt (by linarith : -(s.re + 1) < -1)
    zero_lt_one).mono'
  · exact ((Complex.continuous_ofReal.measurable.comp
      (measurable_fract : Measurable (Int.fract : ℝ → ℝ))).aestronglyMeasurable).mul
        (hpow.aestronglyMeasurable measurableSet_Ioi)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact zetaFract_integrand_norm_le s hx

theorem zetaFract_mellin_norm_le {s : ℂ} (hs : 0 < s.re) :
    ‖mellin zetaFractAmplitude (-s)‖ ≤ 1 / s.re := by
  rw [zetaFract_mellin_eq_integral]
  calc
    _ ≤ ∫ x in Ioi (1 : ℝ), x ^ (-(s.re + 1)) := by
      apply norm_integral_le_of_norm_le
        (integrableOn_Ioi_rpow_of_lt (by linarith : -(s.re + 1) < -1) zero_lt_one)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact zetaFract_integrand_norm_le s hx
    _ = 1 / s.re := by
      rw [integral_Ioi_rpow_of_lt (by linarith : -(s.re + 1) < -1) zero_lt_one,
        Real.one_rpow, show -(s.re + 1) + 1 = -s.re by ring, neg_div_neg_eq]

/-- Abel summation is applied to the actual constant coefficient series. -/
theorem riemannZeta_eq_fract_Abel_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s / (s - 1) - s * mellin zetaFractAmplitude (-s) := by
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖(1 : ℂ)‖) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    simp [Nat.card_Icc]
  have hsum := LSeries_eq_mul_integral' (fun _ : ℕ => (1 : ℂ))
    (r := 1) zero_le_one hs hO
  have hcount (x : ℝ) : (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℂ)) = (⌊x⌋₊ : ℂ) := by
    simp [Nat.card_Icc]
  have hseries : LSeries (fun _ : ℕ => (1 : ℂ)) s = riemannZeta s :=
    LSeries_one_eq_riemannZeta hs
  rw [hseries] at hsum
  simp_rw [hcount] at hsum
  have hfloor (x : ℝ) (hx : 1 < x) : (⌊x⌋₊ : ℂ) = (x : ℂ) - ((Int.fract x : ℝ) : ℂ) := by
    have hreal : (⌊x⌋₊ : ℝ) = x - Int.fract x := by
      rw [natCast_floor_eq_intCast_floor (zero_lt_one.trans hx).le]
      simp only [Int.fract, sub_sub_cancel]
    exact_mod_cast hreal
  have hpow (x : ℝ) (hx : 1 < x) :
      (x : ℂ) * (x : ℂ) ^ (-(s + 1)) = (x : ℂ) ^ (-s) := by
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hx).ne'
    rw [show -(s + 1) = -s - 1 by ring, Complex.cpow_sub _ _ hx0, Complex.cpow_one]
    field_simp [hx0] <;> ring
  have hint : (∫ x in Ioi (1 : ℝ), (⌊x⌋₊ : ℂ) * (x : ℂ) ^ (-(s + 1))) =
      (∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-s)) -
        (∫ x in Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))) := by
    calc
      _ = ∫ x in Ioi (1 : ℝ),
          ((x : ℂ) ^ (-s) - ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        dsimp only
        rw [hfloor x hx, sub_mul, hpow x hx]
      _ = _ := integral_sub
        (integrableOn_Ioi_cpow_of_lt (by simpa only [Complex.neg_re] using neg_lt_neg hs)
          zero_lt_one)
        (zetaFract_integrand_integrable (zero_lt_one.trans hs))
  have hipow : (∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-s)) = (s - 1)⁻¹ := by
    rw [integral_Ioi_cpow_of_lt (by simpa only [Complex.neg_re] using neg_lt_neg hs)
      zero_lt_one, Complex.ofReal_one, Complex.one_cpow,
      show -s + 1 = -(s - 1) by ring, neg_div_neg_eq, one_div]
  rw [hint, hipow] at hsum
  rw [zetaFract_mellin_eq_integral]
  calc
    _ = s * ((s - 1)⁻¹ -
        (∫ x in Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))) := hsum
    _ = _ := by ring

theorem zetaPoleNumerator_of_ne {s : ℂ} (hs : s ≠ 1) :
    DirichletCharacter.LFunctionTrivChar₁ 1 s = (s - 1) * riemannZeta s := by
  simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs,
    DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]

/-- Multiplying away the pole permits analytic uniqueness on the whole
connected right half-plane, including the point `s = 1`. -/
theorem zetaPoleNumerator_eq_fract_Abel {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunctionTrivChar₁ 1 s =
      s - (s - 1) * s * mellin zetaFractAmplitude (-s) := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hL : AnalyticOnNhd ℂ (DirichletCharacter.LFunctionTrivChar₁ 1)
      {z : ℂ | 0 < z.re} :=
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).differentiableOn.analyticOnNhd hopen
  have hA : AnalyticOnNhd ℂ
      (fun z : ℂ => z - (z - 1) * z * mellin zetaFractAmplitude (-z))
      {z : ℂ | 0 < z.re} := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hopen
    exact (differentiableAt_id.sub
      (((differentiableAt_id.sub_const 1).mul differentiableAt_id).mul
        ((zetaFract_mellin_differentiableAt hz).comp z differentiableAt_id.neg))).differentiableWithinAt
  apply hL.eqOn_of_preconnected_of_eventuallyEq hA
    (convex_halfSpace_re_gt 0).isPreconnected
    (show (2 : ℂ) ∈ {z : ℂ | 0 < z.re} by norm_num) _ hs
  have he : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  filter_upwards [he] with z hz
  have hz1 : z ≠ 1 := by
    intro h
    simpa [h] using hz
  rw [zetaPoleNumerator_of_ne hz1, riemannZeta_eq_fract_Abel_of_one_lt_re hz]
  field_simp [sub_ne_zero.mpr hz1] <;> ring

theorem riemannZeta_eq_fract_Abel {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = s / (s - 1) - s * mellin zetaFractAmplitude (-s) := by
  have h := zetaPoleNumerator_eq_fract_Abel hs
  rw [zetaPoleNumerator_of_ne hs1] at h
  apply mul_left_cancel₀ (sub_ne_zero.mpr hs1)
  calc
    _ = s - (s - 1) * s * mellin zetaFractAmplitude (-s) := h
    _ = _ := by field_simp [sub_ne_zero.mpr hs1] <;> ring

theorem riemannZeta_norm_le_fract_Abel {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s‖ ≤ ‖s‖ / ‖s - 1‖ + ‖s‖ / s.re := by
  rw [riemannZeta_eq_fract_Abel hs hs1]
  calc
    _ ≤ ‖s / (s - 1)‖ + ‖s * mellin zetaFractAmplitude (-s)‖ := norm_sub_le _ _
    _ = ‖s‖ / ‖s - 1‖ + ‖s‖ * ‖mellin zetaFractAmplitude (-s)‖ := by
      rw [norm_div, norm_mul]
    _ ≤ ‖s‖ / ‖s - 1‖ + ‖s‖ * (1 / s.re) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (zetaFract_mellin_norm_le hs)
        (norm_nonneg s))
    _ = _ := by ring

/-- Uniform in the imaginary part on a fixed positive-real-part strip. -/
theorem riemannZeta_norm_le_positive_strip {a b : ℝ} (ha : 0 < a)
    {s : ℂ} (hsa : a ≤ s.re) (hsb : s.re ≤ b) (ht : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ (1 + 1 / a) * (b + 1) * (1 + |s.im|) := by
  have hs : 0 < s.re := ha.trans_le hsa
  have hs1 : s ≠ 1 := by
    intro h
    norm_num [h] at ht
  have hden : 1 ≤ ‖s - 1‖ := ht.trans (by
    simpa using Complex.abs_im_le_norm (s - 1))
  have hbound : ‖riemannZeta s‖ ≤ (1 + 1 / a) * ‖s‖ := by
    calc
      _ ≤ ‖s‖ / ‖s - 1‖ + ‖s‖ / s.re := riemannZeta_norm_le_fract_Abel hs hs1
      _ ≤ ‖s‖ + ‖s‖ / a := add_le_add
        (by simpa using div_le_div_of_nonneg_left (norm_nonneg s) zero_lt_one hden)
        (div_le_div_of_nonneg_left (norm_nonneg s) ha hsa)
      _ = _ := by ring
  have hb : 0 ≤ b := hs.le.trans hsb
  have hnorm : ‖s‖ ≤ (b + 1) * (1 + |s.im|) := by
    calc
      _ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      _ = s.re + |s.im| := by rw [abs_of_pos hs]
      _ ≤ b + |s.im| := add_le_add hsb le_rfl
      _ ≤ _ := by nlinarith [mul_nonneg hb (abs_nonneg s.im)]
  calc
    _ ≤ (1 + 1 / a) * ‖s‖ := hbound
    _ ≤ (1 + 1 / a) * ((b + 1) * (1 + |s.im|)) :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = _ := by ring

theorem principal_euler_factor_product_norm_le (q : ℕ) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))‖ ≤ (2 : ℝ) ^ q.primeFactors.card := by
  have hfactor (p : ℕ) (hp : p ∈ q.primeFactors) : ‖1 - (p : ℂ) ^ (-s)‖ ≤ 2 := by
    have hpprime := Nat.prime_of_mem_primeFactors hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpprime.one_le
    have hpow : ‖(p : ℂ) ^ (-s)‖ ≤ 1 := by
      have he : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
        simpa only [Complex.ofReal_natCast, Complex.neg_re] using
          Complex.norm_cpow_eq_rpow_re_of_pos hp0 (-s)
      rw [he]
      exact Real.rpow_le_one_of_one_le_of_nonpos hp1 (neg_nonpos.mpr hs)
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-s)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by simpa only [norm_one] using add_le_add (le_refl (1 : ℝ)) hpow
      _ = 2 := by norm_num
  rw [norm_prod]
  calc
    _ ≤ ∏ p ∈ q.primeFactors, (2 : ℝ) :=
      Finset.prod_le_prod₀ (fun p _ => norm_nonneg (1 - (p : ℂ) ^ (-s))) hfactor
    _ = _ := by simp

/-- A proved growth bound for the genuine principal L-function, with an
explicit dependence on the displayed modulus and strip endpoints. -/
theorem principal_LFunction_norm_le_positive_strip (q : ℕ) [NeZero q]
    {a b : ℝ} (ha : 0 < a) {s : ℂ}
    (hsa : a ≤ s.re) (hsb : s.re ≤ b) (ht : 1 ≤ |s.im|) :
    ‖(1 : DirichletCharacter ℂ q).LFunction s‖ ≤
      ((2 : ℝ) ^ q.primeFactors.card * (1 + 1 / a) * (b + 1)) * (1 + |s.im|) := by
  have hs1 : s ≠ 1 := by
    intro h
    norm_num [h] at ht
  change ‖DirichletCharacter.LFunctionTrivChar q s‖ ≤ _
  rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs1, norm_mul]
  calc
    _ ≤ (2 : ℝ) ^ q.primeFactors.card *
        ((1 + 1 / a) * (b + 1) * (1 + |s.im|)) :=
      mul_le_mul (principal_euler_factor_product_norm_le q (ha.trans_le hsa).le)
        (riemannZeta_norm_le_positive_strip ha hsa hsb ht)
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

#print axioms zetaFractAmplitude
#print axioms zetaFractAmplitude_measurable
#print axioms zetaFractAmplitude_norm_le
#print axioms zetaFractAmplitude_locallyIntegrable
#print axioms zetaFractAmplitude_isBigO_atTop
#print axioms zetaFractAmplitude_isBigO_zero
#print axioms zetaFract_mellin_differentiableAt
#print axioms zetaFract_mellin_eq_integral
#print axioms zetaFract_integrand_norm_le
#print axioms zetaFract_integrand_integrable
#print axioms zetaFract_mellin_norm_le
#print axioms riemannZeta_eq_fract_Abel_of_one_lt_re
#print axioms zetaPoleNumerator_of_ne
#print axioms zetaPoleNumerator_eq_fract_Abel
#print axioms riemannZeta_eq_fract_Abel
#print axioms riemannZeta_norm_le_fract_Abel
#print axioms riemannZeta_norm_le_positive_strip
#print axioms principal_euler_factor_product_norm_le
#print axioms principal_LFunction_norm_le_positive_strip

end EllipticFirstMoment
