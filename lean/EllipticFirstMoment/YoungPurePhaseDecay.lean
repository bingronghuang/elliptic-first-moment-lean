import EllipticFirstMoment.YoungLongitudinalIterated

set_option autoImplicit false

/-!
# Arbitrary decay for the actual pure cubic logarithmic phase

The actual jet below realizes the product of the differential operators
`D - 3*m`, for `1 <= m <= j`. Multiplication by `exp (-3*j*x)` gives the
actual remainder of j integrations by parts. The derivative recurrence,
endpoint cancellation and quantitative remainder bound are all proved here.
The final constant depends only on the compact interval and the order; it
is chosen before the phase, the smooth amplitude and its derivative bound.

This module proves a one-dimensional estimate, including zero phase and
zero order. The application to the reweighted two-dimensional Mellin
amplitude is a separate step. This source awaits root-controlled compilation.
-/

namespace EllipticFirstMoment.YoungPurePhase

open MeasureTheory Set
open scoped Interval ContDiff

/-- The actual finite differential jet, rather than an independently
specified collection of derivatives. -/
noncomputable def phaseJet (f : ℝ → ℂ) : ℕ → ℕ → ℝ → ℂ
  | 0, n, x => iteratedDeriv n f x
  | j + 1, n, x => phaseJet f j (n + 1) x -
      ((3 * ((j : ℝ) + 1) : ℝ) : ℂ) * phaseJet f j n x

/-- An explicit bound for the sum of absolute values of the coefficients. -/
noncomputable def jetBound : ℕ → ℝ
  | 0 => 1
  | j + 1 => (1 + 3 * ((j : ℝ) + 1)) * jetBound j

theorem jetBound_pos (j : ℕ) : 0 < jetBound j := by
  induction j with
  | zero => norm_num [jetBound]
  | succ j ih =>
      rw [jetBound]
      exact mul_pos (by positivity) ih

theorem phaseJet_hasDerivAt {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (j n : ℕ) (x : ℝ) :
    HasDerivAt (phaseJet f j n) (phaseJet f j (n + 1) x) x := by
  induction j generalizing n with
  | zero =>
      exact YoungLongitudinal.smooth_iteratedDeriv_hasDerivAt hf n x
  | succ j ih =>
      simpa only [phaseJet, Pi.sub_apply] using!
        (ih (n + 1)).sub ((ih n).const_mul
          (((3 * ((j : ℝ) + 1)) : ℝ) : ℂ))

theorem phaseJet_continuous {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (j n : ℕ) : Continuous (phaseJet f j n) := by
  exact continuous_iff_continuousAt.mpr
    (fun x => (phaseJet_hasDerivAt hf j n x).continuousAt)

theorem phaseJet_eq_zero_of_jets (f : ℝ → ℂ) (j n : ℕ) (x : ℝ)
    (hjet : ∀ k : ℕ, k ≤ n + j → iteratedDeriv k f x = 0) :
    phaseJet f j n x = 0 := by
  induction j generalizing n with
  | zero => exact hjet n (by omega)
  | succ j ih =>
      have h₁ := ih (n + 1) (fun k hk => hjet k (by omega))
      have h₀ := ih n (fun k hk => hjet k (by omega))
      rw [phaseJet, h₁, h₀, mul_zero, sub_self]

theorem phaseJet_norm_le (f : ℝ → ℂ) (j n : ℕ) (x B : ℝ)
    (hB : 0 ≤ B)
    (hjet : ∀ k : ℕ, k ≤ n + j → ‖iteratedDeriv k f x‖ ≤ B) :
    ‖phaseJet f j n x‖ ≤ jetBound j * B := by
  induction j generalizing n with
  | zero => simpa only [phaseJet, jetBound, one_mul] using hjet n (by omega)
  | succ j ih =>
      have h₁ := ih (n + 1) (fun k hk => hjet k (by omega))
      have h₀ := ih n (fun k hk => hjet k (by omega))
      have hc : 0 ≤ 3 * ((j : ℝ) + 1) := by positivity
      have hcn : ‖(((3 * ((j : ℝ) + 1)) : ℝ) : ℂ)‖ =
          3 * ((j : ℝ) + 1) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
      calc
        ‖phaseJet f (j + 1) n x‖ ≤ ‖phaseJet f j (n + 1) x‖ +
            ‖(((3 * ((j : ℝ) + 1)) : ℝ) : ℂ) * phaseJet f j n x‖ :=
          norm_sub_le _ _
        _ = ‖phaseJet f j (n + 1) x‖ +
            (3 * ((j : ℝ) + 1)) * ‖phaseJet f j n x‖ := by
          rw [norm_mul, hcn]
        _ ≤ jetBound j * B + (3 * ((j : ℝ) + 1)) * (jetBound j * B) :=
          add_le_add h₁ (mul_le_mul_of_nonneg_left h₀ hc)
        _ = jetBound (j + 1) * B := by rw [jetBound]; ring

/-- The true remainder produced by repeated differentiation of
`exp (-3*x)` times the preceding remainder. -/
noncomputable def phaseRemainder (j : ℕ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (Real.exp (-3 * (j : ℝ) * x) : ℂ) * phaseJet f j 0 x

@[simp] theorem phaseRemainder_zero (f : ℝ → ℂ) :
    phaseRemainder 0 f = f := by
  funext x
  simp [phaseRemainder, phaseJet, iteratedDeriv_zero]

theorem phaseRemainder_continuous {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (j : ℕ) : Continuous (phaseRemainder j f) := by
  have he : Continuous (fun x : ℝ => (Real.exp (-3 * (j : ℝ) * x) : ℂ)) := by
    fun_prop
  exact he.mul (phaseJet_continuous hf j 0)

/-- The differentiating operation in the integration-by-parts argument is
proved for the explicit remainder, not imposed as a recurrence hypothesis. -/
theorem phaseRemainder_weight_hasDerivAt {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (j : ℕ) (x : ℝ) :
    HasDerivAt (fun y => (Real.exp (-3 * y) : ℂ) * phaseRemainder j f y)
      (phaseRemainder (j + 1) f x) x := by
  have hfun : (fun y => (Real.exp (-3 * y) : ℂ) * phaseRemainder j f y) =
      (fun y => (Real.exp (-3 * ((j : ℝ) + 1) * y) : ℂ) * phaseJet f j 0 y) := by
    funext y
    have he : Real.exp (-3 * y) * Real.exp (-3 * (j : ℝ) * y) =
        Real.exp (-3 * ((j : ℝ) + 1) * y) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [phaseRemainder, ← mul_assoc, ← Complex.ofReal_mul, he]
  rw [hfun]
  have he : HasDerivAt
      (fun y : ℝ => (Real.exp (-3 * ((j : ℝ) + 1) * y) : ℂ))
      ((Real.exp (-3 * ((j : ℝ) + 1) * x) : ℂ) *
        ((-3 * ((j : ℝ) + 1) : ℝ) : ℂ)) x := by
    simpa only [id_eq, mul_one, Complex.ofReal_mul] using
      ((((hasDerivAt_id x).const_mul (-3 * ((j : ℝ) + 1))).exp).ofReal_comp)
  convert he.mul (phaseJet_hasDerivAt hf j 0 x) using 1
  simp only [phaseRemainder, phaseJet, Nat.cast_add, Nat.cast_one, Nat.zero_add]
  push_cast
  ring

theorem phaseRemainder_eq_zero_of_jets (j : ℕ) (f : ℝ → ℂ) (x : ℝ)
    (hjet : ∀ k : ℕ, k ≤ j → iteratedDeriv k f x = 0) :
    phaseRemainder j f x = 0 := by
  have hz := phaseJet_eq_zero_of_jets f j 0 x (by simpa only [zero_add] using hjet)
  rw [phaseRemainder, hz, mul_zero]

theorem phaseRemainder_norm_le (j : ℕ) (f : ℝ → ℂ) {A B x : ℝ}
    (hB : 0 ≤ B) (hx : x ∈ Icc (-A) A)
    (hjet : ∀ k : ℕ, k ≤ j → ‖iteratedDeriv k f x‖ ≤ B) :
    ‖phaseRemainder j f x‖ ≤ Real.exp (3 * (j : ℝ) * A) * jetBound j * B := by
  have he : Real.exp (-3 * (j : ℝ) * x) ≤ Real.exp (3 * (j : ℝ) * A) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hx.1 (show 0 ≤ 3 * (j : ℝ) by positivity)]
  have hj := phaseJet_norm_le f j 0 x B hB (by simpa only [zero_add] using hjet)
  rw [phaseRemainder, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (3 * (j : ℝ) * A) * (jetBound j * B) :=
      mul_le_mul he hj (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by ring

private theorem integral_slope_by_parts {a b : ℝ}
    (E D B B₁ : ℝ → ℂ)
    (hE : ∀ x ∈ uIcc a b, HasDerivAt E (E x * D x * Complex.I) x)
    (hB : ∀ x ∈ uIcc a b, HasDerivAt B (B₁ x) x)
    (hEi : IntervalIntegrable (fun x => E x * D x * Complex.I) volume a b)
    (hBi : IntervalIntegrable B₁ volume a b)
    (ha : B a = 0) (hb : B b = 0) :
    (∫ x in a..b, E x * (D x * B x)) =
      Complex.I * ∫ x in a..b, E x * B₁ x := by
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hB hE hBi hEi
  calc
    _ = -Complex.I * ∫ x in a..b, B x * (E x * D x * Complex.I) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x hx
      ring_nf <;> simp [Complex.I_sq]
    _ = Complex.I * ∫ x in a..b, E x * B₁ x := by
      rw [hparts, ha, hb]
      simp only [zero_mul, sub_self, zero_sub, neg_mul_neg]
      congr 1
      apply intervalIntegral.integral_congr
      intro x hx
      exact mul_comm _ _

/-- A genuine single integration by parts for the actual exponential.
All derivative integrals and endpoint terms are discharged from smoothness
and the finite endpoint jet. -/
theorem integral_phaseRemainder_step {a b α : ℝ} (hα : α ≠ 0)
    (j : ℕ) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (ha : ∀ k : ℕ, k ≤ j → iteratedDeriv k f a = 0)
    (hb : ∀ k : ℕ, k ≤ j → iteratedDeriv k f b = 0) :
    (∫ x in a..b, youngLogExponential α 0 x * phaseRemainder j f x) =
      (Complex.I / ((3 * α : ℝ) : ℂ)) *
        ∫ x in a..b, youngLogExponential α 0 x * phaseRemainder (j + 1) f x := by
  let B : ℝ → ℂ := fun x =>
    (Real.exp (-3 * x) : ℂ) * phaseRemainder j f x / ((3 * α : ℝ) : ℂ)
  let B₁ : ℝ → ℂ := fun x => phaseRemainder (j + 1) f x / ((3 * α : ℝ) : ℂ)
  have hB : ∀ x ∈ uIcc a b, HasDerivAt B (B₁ x) x := by
    intro x hx
    exact (phaseRemainder_weight_hasDerivAt hf j x).div_const ((3 * α : ℝ) : ℂ)
  have hBi : IntervalIntegrable B₁ volume a b :=
    ((phaseRemainder_continuous hf (j + 1)).div_const
      ((3 * α : ℝ) : ℂ)).intervalIntegrable _ _
  have hEc : Continuous (youngLogExponential α 0) := by
    unfold youngLogExponential youngLogPhase
    fun_prop
  have hDc : Continuous (fun x : ℝ => (youngLogSlope α 0 x : ℂ)) := by
    unfold youngLogSlope
    fun_prop
  have hEi : IntervalIntegrable (fun x => youngLogExponential α 0 x *
      (youngLogSlope α 0 x : ℂ) * Complex.I) volume a b :=
    ((hEc.mul hDc).mul continuous_const).intervalIntegrable _ _
  have hBa : B a = 0 := by
    simp only [B, phaseRemainder_eq_zero_of_jets j f a ha, mul_zero, zero_div]
  have hBb : B b = 0 := by
    simp only [B, phaseRemainder_eq_zero_of_jets j f b hb, mul_zero, zero_div]
  have hαC : ((3 * α : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) hα)
  calc
    _ = ∫ x in a..b, youngLogExponential α 0 x *
        ((youngLogSlope α 0 x : ℂ) * B x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      have hexp : Real.exp (3 * x) * Real.exp (-3 * x) = 1 := by
        rw [← Real.exp_add]
        have hz : 3 * x + -3 * x = 0 := by ring
        rw [hz, Real.exp_zero]
      have hexpC : (Real.exp (3 * x) : ℂ) * (Real.exp (-3 * x) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, hexp, Complex.ofReal_one]
      apply congrArg (fun z : ℂ => youngLogExponential α 0 x * z)
      symm
      calc
        _ = ((Real.exp (3 * x) : ℂ) * (Real.exp (-3 * x) : ℂ)) *
            phaseRemainder j f x * (((3 * α : ℝ) : ℂ) / ((3 * α : ℝ) : ℂ)) := by
          dsimp only [B]
          simp only [youngLogSlope, add_zero, Complex.ofReal_mul]
          ring
        _ = _ := by rw [hexpC, div_self hαC, one_mul, mul_one]
    _ = Complex.I * ∫ x in a..b, youngLogExponential α 0 x * B₁ x :=
      integral_slope_by_parts (youngLogExponential α 0)
        (fun x => (youngLogSlope α 0 x : ℂ)) B B₁
        (fun x hx => youngLogExponential_hasDerivAt α 0 x) hB hEi hBi hBa hBb
    _ = (Complex.I / ((3 * α : ℝ) : ℂ)) *
        ∫ x in a..b, youngLogExponential α 0 x * phaseRemainder (j + 1) f x := by
      calc
        _ = Complex.I * (((3 * α : ℝ) : ℂ)⁻¹ *
            ∫ x in a..b, youngLogExponential α 0 x * phaseRemainder (j + 1) f x) := by
          congr 1
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro x hx
          dsimp only [B₁]
          ring
        _ = _ := by ring

/-- Arbitrary iteration, with the actual weighted differential remainder.
The identity includes the zero iteration and arbitrary interval orientation. -/
theorem integral_iterated_phaseRemainder {a b α : ℝ} (hα : α ≠ 0)
    (J : ℕ) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (ha : ∀ k : ℕ, k < J → iteratedDeriv k f a = 0)
    (hb : ∀ k : ℕ, k < J → iteratedDeriv k f b = 0) :
    (∫ x in a..b, youngLogExponential α 0 x * f x) =
      (Complex.I / ((3 * α : ℝ) : ℂ)) ^ J *
        ∫ x in a..b, youngLogExponential α 0 x * phaseRemainder J f x := by
  revert ha hb
  induction J with
  | zero =>
      intro ha hb
      simp only [pow_zero, one_mul, phaseRemainder_zero]
  | succ J ih =>
      intro ha hb
      have hprev := ih
        (fun k hk => ha k (hk.trans (Nat.lt_succ_self J)))
        (fun k hk => hb k (hk.trans (Nat.lt_succ_self J)))
      have hstep := integral_phaseRemainder_step hα J f hf
        (fun k hk => ha k (Nat.lt_succ_of_le hk))
        (fun k hk => hb k (Nat.lt_succ_of_le hk))
      rw [hprev, hstep, pow_succ]
      ring

/-- The quantitative remainder estimate after J genuine integrations by parts. -/
theorem norm_integral_le_nonzero {A α B : ℝ} (hA : 0 < A) (hα : α ≠ 0)
    (J : ℕ) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (hB : 0 ≤ B)
    (hbound : ∀ k : ℕ, k ≤ J → ∀ x ∈ Icc (-A) A, ‖iteratedDeriv k f x‖ ≤ B)
    (ha : ∀ k : ℕ, k < J → iteratedDeriv k f (-A) = 0)
    (hb : ∀ k : ℕ, k < J → iteratedDeriv k f A = 0) :
    ‖∫ x in (-A)..A, youngLogExponential α 0 x * f x‖ ≤
      (2 * A * Real.exp (3 * (J : ℝ) * A) * jetBound J * B) / (3 * |α|) ^ J := by
  have hab : -A ≤ A := by linarith
  have hI : ‖∫ x in (-A)..A,
      youngLogExponential α 0 x * phaseRemainder J f x‖ ≤
      (Real.exp (3 * (J : ℝ) * A) * jetBound J * B) * |A - -A| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    have hx' : x ∈ Icc (-A) A := by
      have hxu : x ∈ uIcc (-A) A := ⟨hx.1.le, hx.2⟩
      simpa only [uIcc_of_le hab] using hxu
    rw [norm_mul, youngLogExponential_norm, one_mul]
    exact phaseRemainder_norm_le J f hB hx' (fun k hk => hbound k hk x hx')
  rw [integral_iterated_phaseRemainder hα J f hf ha hb, norm_mul, norm_pow]
  simp only [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), div_pow, one_pow]
  calc
    _ ≤ (1 / (3 * |α|) ^ J) *
        ((Real.exp (3 * (J : ℝ) * A) * jetBound J * B) * |A - -A|) :=
      mul_le_mul_of_nonneg_left hI (by positivity)
    _ = _ := by rw [abs_of_nonneg (by linarith : 0 ≤ A - -A)]; ring

theorem norm_integral_le_trivial {A B : ℝ} (hA : 0 < A)
    (α : ℝ) (f : ℝ → ℂ) (hbound : ∀ x ∈ Icc (-A) A, ‖f x‖ ≤ B) :
    ‖∫ x in (-A)..A, youngLogExponential α 0 x * f x‖ ≤ 2 * A * B := by
  have hab : -A ≤ A := by linarith
  have hI : ‖∫ x in (-A)..A, youngLogExponential α 0 x * f x‖ ≤ B * |A - -A| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    have hx' : x ∈ Icc (-A) A := by
      have hxu : x ∈ uIcc (-A) A := ⟨hx.1.le, hx.2⟩
      simpa only [uIcc_of_le hab] using hxu
    rw [norm_mul, youngLogExponential_norm, one_mul]
    exact hbound x hx'
  calc
    _ ≤ B * |A - -A| := hI
    _ = _ := by rw [abs_of_nonneg (by linarith : 0 ≤ A - -A)]; ring

/-- Uniform arbitrary-order pure-phase decay. The constant is fixed before
alpha, the amplitude and B; no oscillatory integral estimate or remainder
bound is assumed. Alpha = 0 and J = 0 are included. -/
theorem exists_arbitrary_pure_phase_bound (A : ℝ) (hA : 0 < A) (J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f →
      ∀ B : ℝ, 0 ≤ B →
      (∀ k : ℕ, k ≤ J → ∀ x ∈ Icc (-A) A, ‖iteratedDeriv k f x‖ ≤ B) →
      (∀ k : ℕ, k < J → iteratedDeriv k f (-A) = 0) →
      (∀ k : ℕ, k < J → iteratedDeriv k f A = 0) →
      ‖∫ x in (-A)..A, youngLogExponential α 0 x * f x‖ ≤
        C * B / (1 + |α|) ^ J := by
  let K : ℝ := 2 * A * Real.exp (3 * (J : ℝ) * A) * jetBound J
  let C : ℝ := (2 : ℝ) ^ J * (2 * A + K)
  have hK : 0 < K := by
    dsimp only [K]
    exact mul_pos (mul_pos (mul_pos (by norm_num) hA) (Real.exp_pos _)) (jetBound_pos J)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro α f hf B hB hbound ha hb
  have hs : 0 < (1 + |α|) ^ J := pow_pos (by positivity) _
  apply (le_div_iff₀ hs).mpr
  by_cases hsmall : |α| ≤ 1
  · have htriv := norm_integral_le_trivial hA α f
      (fun x hx => by simpa only [iteratedDeriv_zero] using hbound 0 (Nat.zero_le J) x hx)
    have hp : (1 + |α|) ^ J ≤ (2 : ℝ) ^ J :=
      pow_le_pow_left₀ (by positivity) (by linarith) J
    calc
      _ ≤ (2 * A * B) * (1 + |α|) ^ J :=
        mul_le_mul_of_nonneg_right htriv hs.le
      _ ≤ (2 * A * B) * (2 : ℝ) ^ J :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ C * B := by
        have hextra : 0 ≤ (2 : ℝ) ^ J * K * B := by positivity
        dsimp only [C]
        nlinarith
  · have halarge : 1 < |α| := lt_of_not_ge hsmall
    have hα : α ≠ 0 := abs_pos.mp (lt_trans (by norm_num) halarge)
    have hd : 0 < (3 * |α|) ^ J := pow_pos (by positivity) _
    have hnonzero := norm_integral_le_nonzero hA hα J f hf hB hbound ha hb
    have hprod : ‖∫ x in (-A)..A, youngLogExponential α 0 x * f x‖ *
        (3 * |α|) ^ J ≤ K * B := by
      exact (le_div_iff₀ hd).mp hnonzero
    have hp : (1 + |α|) ^ J ≤ (2 : ℝ) ^ J * (3 * |α|) ^ J := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) J
    calc
      _ ≤ ‖∫ x in (-A)..A, youngLogExponential α 0 x * f x‖ *
          ((2 : ℝ) ^ J * (3 * |α|) ^ J) :=
        mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ = (2 : ℝ) ^ J *
          (‖∫ x in (-A)..A, youngLogExponential α 0 x * f x‖ * (3 * |α|) ^ J) := by ring
      _ ≤ (2 : ℝ) ^ J * (K * B) := mul_le_mul_of_nonneg_left hprod (by positivity)
      _ ≤ C * B := by
        have hextra : 0 ≤ (2 : ℝ) ^ J * (2 * A) * B := by positivity
        dsimp only [C]
        nlinarith

#print axioms phaseJet
#print axioms jetBound
#print axioms jetBound_pos
#print axioms phaseJet_hasDerivAt
#print axioms phaseJet_continuous
#print axioms phaseJet_eq_zero_of_jets
#print axioms phaseJet_norm_le
#print axioms phaseRemainder
#print axioms phaseRemainder_zero
#print axioms phaseRemainder_continuous
#print axioms phaseRemainder_weight_hasDerivAt
#print axioms phaseRemainder_eq_zero_of_jets
#print axioms phaseRemainder_norm_le
#print axioms integral_slope_by_parts
#print axioms integral_phaseRemainder_step
#print axioms integral_iterated_phaseRemainder
#print axioms norm_integral_le_nonzero
#print axioms norm_integral_le_trivial
#print axioms exists_arbitrary_pure_phase_bound

end EllipticFirstMoment.YoungPurePhase
