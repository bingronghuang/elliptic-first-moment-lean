import EllipticFirstMoment.Targets
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.Analysis.Analytic.Uniqueness

/-! A canonical analytic value attached to the actual elliptic Euler series.

The existence of the entire continuation is an explicit upstream boundary;
it is not proved here. Uniqueness follows from the identity theorem. We do
not evaluate the possibly divergent Dirichlet series at the central point.
See UPSTREAM_UPPER_ZH.md for modularity and analytic-continuation sources.
-/

namespace EllipticFirstMoment

open Set Filter
open scoped Topology

/-- Entire continuation in the paper's analytic normalization, agreeing
with the actual arithmetic Euler series in a half-plane of convergence.
The `LSeriesHasSum` requirement includes convergence, not just a tsum value. -/
def IsNormalizedEllipticContinuation (W : WeierstrassCurve ℚ) (L : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ L univ ∧ ∀ s : ℂ, 2 < s.re →
    LSeriesHasSum (fun n => (W.LFunction n : ℂ)) (s + (1 / 2 : ℂ)) (L s)

theorem normalizedEllipticContinuation_unique {W : WeierstrassCurve ℚ}
    {L₁ L₂ : ℂ → ℂ} (h₁ : IsNormalizedEllipticContinuation W L₁)
    (h₂ : IsNormalizedEllipticContinuation W L₂) : L₁ = L₂ := by
  apply h₁.1.eq_of_eventuallyEq h₂.1 (z₀ := (3 : ℂ))
  have hopen : IsOpen {s : ℂ | (2 : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [hopen.mem_nhds (by norm_num : (3 : ℂ) ∈ {s : ℂ | (2 : ℝ) < s.re})]
    with s hs
  exact (h₁.2 s hs).LSeries_eq.symm.trans (h₂.2 s hs).LSeries_eq

/-- This is the unproved classical existence input, not a project axiom.
It contains no moment bound, positivity, AFE, or manuscript estimate. -/
def EllipticContinuationInput : Prop :=
  ∀ W : WeierstrassCurve ℚ, W.IsElliptic → ∃ L, IsNormalizedEllipticContinuation W L

noncomputable def normalizedEllipticL (W : WeierstrassCurve ℚ) : ℂ → ℂ := by
  classical
  exact if h : ∃ L, IsNormalizedEllipticContinuation W L then Classical.choose h else 0

theorem normalizedEllipticL_spec {W : WeierstrassCurve ℚ}
    (h : ∃ L, IsNormalizedEllipticContinuation W L) :
    IsNormalizedEllipticContinuation W (normalizedEllipticL W) := by
  classical
  unfold normalizedEllipticL
  rw [dite_eq_left h]
  exact Classical.choose_spec h

theorem normalizedEllipticL_eq {W : WeierstrassCurve ℚ} {L : ℂ → ℂ}
    (hL : IsNormalizedEllipticContinuation W L) : normalizedEllipticL W = L :=
  normalizedEllipticContinuation_unique (normalizedEllipticL_spec ⟨L, hL⟩) hL

theorem normalizedEllipticL_hasSum (input : EllipticContinuationInput)
    (W : WeierstrassCurve ℚ) (hW : W.IsElliptic) (s : ℂ) (hs : 2 < s.re) :
    LSeriesHasSum (fun n => (W.LFunction n : ℂ)) (s + (1 / 2 : ℂ))
      (normalizedEllipticL W s) :=
  (normalizedEllipticL_spec (input W hW)).2 s hs

theorem normalizedEllipticL_eq_arithmetic_series (input : EllipticContinuationInput)
    (W : WeierstrassCurve ℚ) (hW : W.IsElliptic) (s : ℂ) (hs : 2 < s.re) :
    normalizedEllipticL W s = W.LSeries (s + (1 / 2 : ℂ)) :=
  (normalizedEllipticL_hasSum input W hW s hs).LSeries_eq.symm

noncomputable def ellipticCentralValue (W : WeierstrassCurve ℚ) : ℝ :=
  (normalizedEllipticL W (1 / 2 : ℂ)).re

theorem ellipticCentralValue_eq {W : WeierstrassCurve ℚ} {L : ℂ → ℂ}
    (hL : IsNormalizedEllipticContinuation W L) :
    ellipticCentralValue W = (L (1 / 2 : ℂ)).re := by
  rw [ellipticCentralValue, normalizedEllipticL_eq hL]

/-- A fixed-object target. No proof of this proposition is supplied here. -/
def EllipticFirstMomentStatement : Prop := FirstMomentEpsilonStatement ellipticCentralValue

end EllipticFirstMoment
