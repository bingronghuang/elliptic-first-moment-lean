import EllipticFirstMoment.YoungLongitudinalRemainder
import EllipticFirstMoment.YoungNonstationary
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

set_option autoImplicit false

/-!
# Arbitrary longitudinal integration by parts for the actual phase

The normalized variable is exactly 3*alpha*exp(3*x)/t. The jet is the actual
iteratedDeriv jet of the amplitude. Polynomial quotient differentiation is
used to prove each integration-by-parts step, including continuity of the
remainders and all endpoint terms. The final one-dimensional far bound uses
only amplitude derivatives through the prescribed order J in its constant.

The amplitude is globally smooth, as in the compact Mellin-kernel interface.
This module does not yet connect arbitrary transverse decay to the actual
two-dimensional amplitude or prove a two-dimensional kernel estimate.
This development source awaits root-controlled compilation and axiom audit.
-/

namespace EllipticFirstMoment.YoungLongitudinal

open MeasureTheory Set
open scoped Interval ContDiff

/-- The signed normalized nonlinear part of the actual phase derivative. -/
noncomputable def normalizedCubicSlope (α t x : ℝ) : ℝ :=
  3 * α * Real.exp (3 * x) / t

theorem normalizedCubicSlope_hasDerivAt (α t x : ℝ) :
    HasDerivAt (normalizedCubicSlope α t) (3 * normalizedCubicSlope α t x) x := by
  unfold normalizedCubicSlope
  convert! (((hasDerivAt_id x).const_mul 3).exp.const_mul (3 * α)).div_const t
    using 1 <;> (try funext y) <;>
    (try simp only [id_eq, mul_one]) <;> ring

theorem normalizedCubicSlope_continuous (α t : ℝ) :
    Continuous (normalizedCubicSlope α t) := by
  have hd : Differentiable ℝ (normalizedCubicSlope α t) :=
    fun x => (normalizedCubicSlope_hasDerivAt α t x).differentiableAt
  exact hd.continuous

theorem youngLogSlope_eq_normalized {t : ℝ} (ht : t ≠ 0) (α x : ℝ) :
    youngLogSlope α t x = t * (1 + normalizedCubicSlope α t x) := by
  unfold youngLogSlope normalizedCubicSlope
  field_simp [ht]
  <;> ring

/-- The same fixed far-region threshold works for every differentiation order. -/
theorem normalizedCubicSlope_abs_le_half {α t b x : ℝ} (hxb : x ≤ b)
    (hfar : 6 * Real.exp (3 * b) * (1 + |α|) < |t|) :
    |normalizedCubicSlope α t x| ≤ (1 / 2 : ℝ) := by
  have hT : 0 < |t| := lt_trans (by positivity) hfar
  have heb : 0 < Real.exp (3 * b) := Real.exp_pos _
  have he : Real.exp (3 * x) ≤ Real.exp (3 * b) :=
    Real.exp_le_exp.mpr (by linarith)
  have hprod := mul_le_mul_of_nonneg_left he (abs_nonneg α)
  have hn : |3 * α * Real.exp (3 * x)| ≤ |t| / 2 := by
    simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
      abs_of_pos (Real.exp_pos _)]
    nlinarith
  rw [normalizedCubicSlope, abs_div]
  exact (div_le_iff₀ hT).mpr (by nlinarith)

/-- The actual adjacent derivatives, not an independently chosen jet. -/
theorem smooth_iteratedDeriv_hasDerivAt {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (k : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  have hd := hf.differentiable_iteratedDeriv k
    (ENat.natCast_lt_of_coe_top_le_withTop le_rfl k)
  simpa only [iteratedDeriv_succ] using! (hd x).hasDerivAt

/-- Substitute the actual phase variable and actual derivatives in the
finite polynomial remainder constructed in YoungLongitudinalRemainder. -/
noncomputable def actualRemainder (j : ℕ) (α t : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  remainder j (normalizedCubicSlope α t x) (fun k => iteratedDeriv k f x)

@[simp] theorem actualRemainder_zero (α t : ℝ) (f : ℝ → ℂ) :
    actualRemainder 0 α t f = f := by
  funext x
  simp only [actualRemainder, remainder_zero, iteratedDeriv_zero]

theorem actualRemainder_quotient_hasDerivAt (j : ℕ) (α t : ℝ)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) {x : ℝ}
    (hz0 : 1 + normalizedCubicSlope α t x ≠ 0) :
    HasDerivAt
      (fun y => actualRemainder j α t f y /
        Complex.ofReal (1 + normalizedCubicSlope α t y))
      (actualRemainder (j + 1) α t f x) x := by
  exact remainder_quotient_hasDerivAt j (normalizedCubicSlope_hasDerivAt α t x)
    (fun k _ => smooth_iteratedDeriv_hasDerivAt hf k x) hz0

/-- Continuity is proved on the actual nonvanishing region; the denominator
need not be nonzero on the whole real line. -/
theorem actualRemainder_continuousOn (j : ℕ) (α t : ℝ)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) {s : Set ℝ}
    (hz0 : ∀ x ∈ s, 1 + normalizedCubicSlope α t x ≠ 0) :
    ContinuousOn (actualRemainder j α t f) s := by
  have hz := normalizedCubicSlope_continuous α t
  have hnum : Continuous (fun x : ℝ =>
      numerator j (normalizedCubicSlope α t x) (fun k => iteratedDeriv k f x)) := by
    unfold numerator
    apply continuous_finsetSum
    intro k hk
    exact (Complex.continuous_ofReal.comp ((coefficient j k).continuous.comp hz)).mul
      (hf.continuous_iteratedDeriv k (by simp))
  have hd : Continuous (fun x : ℝ =>
      Complex.ofReal (1 + normalizedCubicSlope α t x)) :=
    Complex.continuous_ofReal.comp (continuous_const.add hz)
  change ContinuousOn (fun x =>
    numerator j (normalizedCubicSlope α t x) (fun k => iteratedDeriv k f x) /
      Complex.ofReal (1 + normalizedCubicSlope α t x) ^ (2 * j)) s
  exact hnum.continuousOn.div (hd.pow (2 * j)).continuousOn
    (fun x hx => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hz0 x hx)))

/-- Every endpoint remainder vanishes when the required actual jet vanishes. -/
theorem actualRemainder_eq_zero_of_jets (j : ℕ) (α t : ℝ) (f : ℝ → ℂ) (x : ℝ)
    (hjet : ∀ k : ℕ, k ≤ j → iteratedDeriv k f x = 0) :
    actualRemainder j α t f x = 0 := by
  have hn : numerator j (normalizedCubicSlope α t x)
      (fun k => iteratedDeriv k f x) = 0 := by
    unfold numerator
    apply Finset.sum_eq_zero
    intro k hk
    change Complex.ofReal ((coefficient j k).eval (normalizedCubicSlope α t x)) *
      iteratedDeriv k f x = 0
    rw [hjet k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)), mul_zero]
  simp only [actualRemainder, remainder, hn, zero_div]

/-- A single integration-by-parts identity derived from the interval theorem. -/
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
    (∫ x in a..b, E x * (D x * B x)) =
        -Complex.I * ∫ x in a..b, B x * (E x * D x * Complex.I) := by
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

/-- One actual step: differentiating the polynomial quotient gives the next
remainder and the factor i/t. All integrability and endpoint terms are proved. -/
theorem integral_actualRemainder_step {a b α t : ℝ} (ht : t ≠ 0)
    (j : ℕ) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hz0 : ∀ x ∈ uIcc a b, 1 + normalizedCubicSlope α t x ≠ 0)
    (ha : ∀ k : ℕ, k ≤ j → iteratedDeriv k f a = 0)
    (hb : ∀ k : ℕ, k ≤ j → iteratedDeriv k f b = 0) :
    (∫ x in a..b, youngLogExponential α t x * actualRemainder j α t f x) =
      (Complex.I / (t : ℂ)) *
        ∫ x in a..b, youngLogExponential α t x * actualRemainder (j + 1) α t f x := by
  let B : ℝ → ℂ := fun x => actualRemainder j α t f x /
    Complex.ofReal (1 + normalizedCubicSlope α t x) / (t : ℂ)
  let B₁ : ℝ → ℂ := fun x => actualRemainder (j + 1) α t f x / (t : ℂ)
  have hB : ∀ x ∈ uIcc a b, HasDerivAt B (B₁ x) x := by
    intro x hx
    exact (actualRemainder_quotient_hasDerivAt j α t hf (hz0 x hx)).div_const (t : ℂ)
  have hBi : IntervalIntegrable B₁ volume a b :=
    ((actualRemainder_continuousOn (j + 1) α t hf hz0).div_const (t : ℂ)).intervalIntegrable
  have hEc : Continuous (youngLogExponential α t) := by
    unfold youngLogExponential youngLogPhase
    fun_prop
  have hDc : Continuous (fun x : ℝ => Complex.ofReal (youngLogSlope α t x)) := by
    unfold youngLogSlope
    fun_prop
  have hEi : IntervalIntegrable
      (fun x => youngLogExponential α t x * Complex.ofReal (youngLogSlope α t x) *
        Complex.I) volume a b :=
    ((hEc.mul hDc).mul continuous_const).intervalIntegrable _ _
  have hBa : B a = 0 := by
    dsimp only [B]
    rw [actualRemainder_eq_zero_of_jets j α t f a ha, zero_div, zero_div]
  have hBb : B b = 0 := by
    dsimp only [B]
    rw [actualRemainder_eq_zero_of_jets j α t f b hb, zero_div, zero_div]
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  calc
    (∫ x in a..b, youngLogExponential α t x * actualRemainder j α t f x) =
        ∫ x in a..b, youngLogExponential α t x *
          (Complex.ofReal (youngLogSlope α t x) * B x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      have hdC : Complex.ofReal (1 + normalizedCubicSlope α t x) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (hz0 x hx)
      dsimp only [B]
      rw [youngLogSlope_eq_normalized ht, Complex.ofReal_mul]
      field_simp [htC, hdC]
      <;> ring
    _ = Complex.I * ∫ x in a..b, youngLogExponential α t x * B₁ x :=
      integral_slope_by_parts (youngLogExponential α t)
        (fun x => Complex.ofReal (youngLogSlope α t x)) B B₁
        (fun x hx => youngLogExponential_hasDerivAt α t x) hB hEi hBi hBa hBb
    _ = (Complex.I / (t : ℂ)) *
        ∫ x in a..b, youngLogExponential α t x * actualRemainder (j + 1) α t f x := by
      calc
        _ = Complex.I * ((t : ℂ)⁻¹ *
            ∫ x in a..b, youngLogExponential α t x * actualRemainder (j + 1) α t f x) := by
          congr 1
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro x hx
          dsimp only [B₁]
          ring
        _ = _ := by ring

/-- Arbitrarily many genuine integrations by parts, with the actual J-th
polynomial remainder. Reversed and degenerate intervals are included. -/
theorem integral_iterated_actualRemainder {a b α t : ℝ} (ht : t ≠ 0)
    (J : ℕ) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hz0 : ∀ x ∈ uIcc a b, 1 + normalizedCubicSlope α t x ≠ 0)
    (ha : ∀ k : ℕ, k < J → iteratedDeriv k f a = 0)
    (hb : ∀ k : ℕ, k < J → iteratedDeriv k f b = 0) :
    (∫ x in a..b, youngLogExponential α t x * f x) =
      (Complex.I / (t : ℂ)) ^ J *
        ∫ x in a..b, youngLogExponential α t x * actualRemainder J α t f x := by
  revert ha hb
  induction J with
  | zero =>
      intro ha hb
      simp only [pow_zero, one_mul, actualRemainder_zero]
  | succ J ih =>
      intro ha hb
      have hprev := ih
        (fun k hk => ha k (hk.trans (Nat.lt_succ_self J)))
        (fun k hk => hb k (hk.trans (Nat.lt_succ_self J)))
      have hstep := integral_actualRemainder_step ht J f hf hz0
        (fun k hk => ha k (Nat.lt_succ_of_le hk))
        (fun k hk => hb k (Nat.lt_succ_of_le hk))
      rw [hprev, hstep, pow_succ]
      ring

/-- A prescribed arbitrary natural order of longitudinal far decay. The
constant is fixed before the interval, phase, amplitude and derivative bound.
Only derivatives through J enter M; endpoint derivatives through J-1 vanish. -/
theorem exists_arbitrary_longitudinal_far_bound (J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, a ≤ b → ∀ α t : ℝ,
      6 * Real.exp (3 * b) * (1 + |α|) < |t| →
      ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → ∀ M : ℝ, 0 ≤ M →
        (∀ k : ℕ, k ≤ J → ∀ x ∈ uIcc a b, ‖iteratedDeriv k f x‖ ≤ M) →
        (∀ k : ℕ, k < J → iteratedDeriv k f a = 0) →
        (∀ k : ℕ, k < J → iteratedDeriv k f b = 0) →
        ‖∫ x in a..b, youngLogExponential α t x * f x‖ ≤
          C * M * |b - a| / |t| ^ J := by
  obtain ⟨C, hC, hrem⟩ := remainder_compact_bound J
  refine ⟨C, hC, ?_⟩
  intro a b hab α t hfar f hf M hM hbound ha hb
  have hT : 0 < |t| := lt_trans (by positivity) hfar
  have ht : t ≠ 0 := abs_pos.mp hT
  have hsmall : ∀ x ∈ uIcc a b,
      normalizedCubicSlope α t x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := by
    intro x hx
    have hxb : x ≤ b := (uIcc_of_le hab ▸ hx).2
    exact abs_le.mp (normalizedCubicSlope_abs_le_half hxb hfar)
  have hz0 : ∀ x ∈ uIcc a b, 1 + normalizedCubicSlope α t x ≠ 0 := by
    intro x hx
    have hlower := (hsmall x hx).1
    exact ne_of_gt (by linarith : 0 < 1 + normalizedCubicSlope α t x)
  have hg : ∀ x ∈ uIcc a b, ‖actualRemainder J α t f x‖ ≤ C * M := by
    intro x hx
    exact hrem (normalizedCubicSlope α t x) (hsmall x hx) M hM
      (fun k => iteratedDeriv k f x) (fun k hk => hbound k hk x hx)
  have hI : ‖∫ x in a..b,
      youngLogExponential α t x * actualRemainder J α t f x‖ ≤ C * M * |b - a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [norm_mul, youngLogExponential_norm, one_mul]
    exact hg x ⟨hx.1.le, hx.2⟩
  rw [integral_iterated_actualRemainder ht J f hf hz0 ha hb, norm_mul, norm_pow]
  simp only [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    div_pow, one_pow]
  calc
    _ ≤ (1 / |t| ^ J) * (C * M * |b - a|) :=
      mul_le_mul_of_nonneg_left hI (by positivity)
    _ = _ := by ring

#print axioms normalizedCubicSlope
#print axioms normalizedCubicSlope_hasDerivAt
#print axioms normalizedCubicSlope_continuous
#print axioms youngLogSlope_eq_normalized
#print axioms normalizedCubicSlope_abs_le_half
#print axioms smooth_iteratedDeriv_hasDerivAt
#print axioms actualRemainder
#print axioms actualRemainder_zero
#print axioms actualRemainder_quotient_hasDerivAt
#print axioms actualRemainder_continuousOn
#print axioms actualRemainder_eq_zero_of_jets
#print axioms integral_slope_by_parts
#print axioms integral_actualRemainder_step
#print axioms integral_iterated_actualRemainder
#print axioms exists_arbitrary_longitudinal_far_bound

end EllipticFirstMoment.YoungLongitudinal
