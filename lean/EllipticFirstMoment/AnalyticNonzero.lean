import EllipticFirstMoment.AnalyticCentralValue
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LSeries.Injectivity

/-!
# Nonvanishing somewhere for the actual elliptic continuation

Development draft: compilation has not yet succeeded; not included in the root target.
The coefficient at 1 is proved from the actual local Euler factors. The only
analytic hypothesis is the existing continuation specification, including
convergence in its stated half-plane. No nonvanishing hypothesis is added.
-/

namespace EllipticFirstMoment

open Set Filter
open scoped Topology

theorem fieldCardEulerFactor_isMultiplicative (K : Type*) [Field K]
    (f : PowerSeries ℤ) (hf : f.constantCoeff = 1) :
    (ArithmeticFunction.ofPowerSeries (Nat.card K) f).IsMultiplicative := by
  classical
  rcases finite_or_infinite K with hK | hK
  · letI : Finite K := hK
    letI : Fintype K := Fintype.ofFinite K
    apply ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow
      (Nat.card K) _ f hf
    simpa only [Nat.card_eq_fintype_card] using FiniteField.isPrimePow_card K
  · letI : Infinite K := hK
    simpa [Nat.card_eq_zero_of_infinite, ArithmeticFunction.ofPowerSeries, hf]
      using (ArithmeticFunction.isMultiplicative_one :
        (1 : ArithmeticFunction ℤ).IsMultiplicative)

theorem actualLocalEulerFactor_isMultiplicative
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : (W.localEulerFactor R).IsMultiplicative := by
  apply fieldCardEulerFactor_isMultiplicative (IsLocalRing.ResidueField R)
  simp [WeierstrassCurve.localPowerSeries]

theorem actualEllipticLFunction_isMultiplicative (W : WeierstrassCurve ℚ) :
    W.LFunction.IsMultiplicative := by
  unfold WeierstrassCurve.LFunction
  apply ArithmeticFunction.isMultiplicative_eulerProduct
  intro p
  exact actualLocalEulerFactor_isMultiplicative _ _

theorem actualEllipticLFunction_one (W : WeierstrassCurve ℚ) : W.LFunction 1 = 1 :=
  (actualEllipticLFunction_isMultiplicative W).map_one

theorem normalizedEllipticContinuation_ne_zero {W : WeierstrassCurve ℚ}
    {L : ℂ → ℂ} (hL : IsNormalizedEllipticContinuation W L) : L ≠ 0 := by
  intro hzero
  let f : ℕ → ℂ := fun n => (W.LFunction n : ℂ)
  have hconv : LSeries.abscissaOfAbsConv f < ⊤ := by
    have hsum := hL.2 (3 : ℂ) (by norm_num)
    exact hsum.LSeriesSummable.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
  have hevent : (fun x : ℝ => LSeries f (x : ℂ)) =ᶠ[atTop] 0 := by
    filter_upwards [eventually_gt_atTop (3 : ℝ)] with x hx
    have hx' : 2 < ((x : ℂ) - (1 / 2 : ℂ)).re := by
      simp only [Complex.sub_re, Complex.ofReal_re]
      norm_num
      linarith
    have hsum := (hL.2 ((x : ℂ) - (1 / 2 : ℂ)) hx').LSeries_eq
    simpa [f, hzero] using hsum
  have hcoeff := (LSeries_eventually_eq_zero_iff'.mp hevent).resolve_right hconv.ne
  have hone := hcoeff 1 (by decide)
  simpa [f, actualEllipticLFunction_one] using hone

theorem normalizedEllipticL_ne_zero {W : WeierstrassCurve ℚ}
    (h : ∃ L, IsNormalizedEllipticContinuation W L) : normalizedEllipticL W ≠ 0 :=
  normalizedEllipticContinuation_ne_zero (normalizedEllipticL_spec h)

/-- A point away from the central line is available without assuming a
nonzero central value or any rank-zero statement. -/
theorem normalizedEllipticContinuation_exists_ne_zero_right_strip
    {W : WeierstrassCurve ℚ} {L : ℂ → ℂ}
    (hL : IsNormalizedEllipticContinuation W L) :
    ∃ s : ℂ, (1 / 2 : ℝ) < s.re ∧ s.re < 1 ∧ L s ≠ 0 := by
  by_contra! hzero
  have hlo : IsOpen {s : ℂ | (1 / 2 : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hhi : IsOpen {s : ℂ | s.re < (1 : ℝ)} :=
    isOpen_lt Complex.continuous_re continuous_const
  have hopen : IsOpen {s : ℂ | (1 / 2 : ℝ) < s.re ∧ s.re < 1} :=
    hlo.inter hhi
  have hevent : L =ᶠ[𝓝 (3 / 4 : ℂ)] 0 := by
    filter_upwards [hopen.mem_nhds (by norm_num)] with s hs
    exact hzero s hs.1 hs.2
  have heq : L = 0 :=
    hL.1.eq_of_eventuallyEq (analyticOnNhd_const (v := (0 : ℂ))) hevent
  exact normalizedEllipticContinuation_ne_zero hL heq

end EllipticFirstMoment
