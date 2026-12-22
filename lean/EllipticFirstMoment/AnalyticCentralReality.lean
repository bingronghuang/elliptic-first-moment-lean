import EllipticFirstMoment.AnalyticCentralValue
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Reality from integer Euler coefficients and analytic uniqueness

Conjugation is applied to the actual convergent Dirichlet series, and
`conj ∘ L ∘ conj` is an entire function with the same series. Uniqueness
then gives Schwarz reflection. No reality, positivity, or functional
equation hypothesis is added to the continuation input.

The final statements use existence explicitly. They do not obtain the
claimed analytic specification from the zero fallback in the totalized
definition of `normalizedEllipticL`.
-/

namespace EllipticFirstMoment

open Set Complex
open scoped ComplexConjugate

theorem conj_natCast_cpow (n : ℕ) (s : ℂ) :
    conj ((n : ℂ) ^ s) = (n : ℂ) ^ conj s := by
  have harg : (n : ℂ).arg ≠ Real.pi := by
    simpa only [Complex.natCast_arg] using Real.pi_pos.ne
  simpa only [map_natCast] using (Complex.cpow_conj (n : ℂ) s harg).symm

theorem intLSeries_term_conj (a : ℕ → ℤ) (s : ℂ) (n : ℕ) :
    conj (LSeries.term (fun m => (a m : ℂ)) s n) =
      LSeries.term (fun m => (a m : ℂ)) (conj s) n := by
  by_cases hn : n = 0
  · simp [hn]
  · simp only [LSeries.term_of_ne_zero hn, map_div₀, map_intCast, conj_natCast_cpow]

theorem intLSeriesHasSum_conj {a : ℕ → ℤ} {s value : ℂ}
    (h : LSeriesHasSum (fun n => (a n : ℂ)) s value) :
    LSeriesHasSum (fun n => (a n : ℂ)) (conj s) (conj value) := by
  unfold LSeriesHasSum at h ⊢
  simpa only [intLSeries_term_conj] using (Complex.hasSum_conj'.mpr h)

theorem analyticOnNhd_conj_reflection {L : ℂ → ℂ}
    (h : AnalyticOnNhd ℂ L univ) :
    AnalyticOnNhd ℂ (fun s => conj (L (conj s))) univ := by
  apply Complex.analyticOnNhd_univ_iff_differentiable.mpr
  intro s
  change DifferentiableAt ℂ (conj ∘ L ∘ conj) s
  exact differentiableAt_conj_conj_iff.mpr
    ((h (conj s) (mem_univ _)).differentiableAt)

theorem normalizedEllipticContinuation_reflection {W : WeierstrassCurve ℚ}
    {L : ℂ → ℂ} (hL : IsNormalizedEllipticContinuation W L) :
    IsNormalizedEllipticContinuation W (fun s => conj (L (conj s))) := by
  refine ⟨analyticOnNhd_conj_reflection hL.1, ?_⟩
  intro s hs
  have hsum := hL.2 (conj s) (by simpa only [Complex.conj_re] using hs)
  simpa [map_ofNat] using intLSeriesHasSum_conj hsum

theorem normalizedEllipticContinuation_conj {W : WeierstrassCurve ℚ}
    {L : ℂ → ℂ} (hL : IsNormalizedEllipticContinuation W L) (s : ℂ) :
    L (conj s) = conj (L s) := by
  have hfun := normalizedEllipticContinuation_unique hL
    (normalizedEllipticContinuation_reflection hL)
  simpa only [Complex.conj_conj] using congrFun hfun (conj s)

theorem normalizedEllipticContinuation_realPoint_im {W : WeierstrassCurve ℚ}
    {L : ℂ → ℂ} (hL : IsNormalizedEllipticContinuation W L) (x : ℝ) :
    (L (x : ℂ)).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  simpa only [Complex.conj_ofReal] using
    (normalizedEllipticContinuation_conj hL (x : ℂ)).symm

theorem normalizedEllipticL_conj {W : WeierstrassCurve ℚ}
    (h : ∃ L, IsNormalizedEllipticContinuation W L) (s : ℂ) :
    normalizedEllipticL W (conj s) = conj (normalizedEllipticL W s) :=
  normalizedEllipticContinuation_conj (normalizedEllipticL_spec h) s

theorem normalizedEllipticL_realPoint_im {W : WeierstrassCurve ℚ}
    (h : ∃ L, IsNormalizedEllipticContinuation W L) (x : ℝ) :
    (normalizedEllipticL W (x : ℂ)).im = 0 :=
  normalizedEllipticContinuation_realPoint_im (normalizedEllipticL_spec h) x

theorem ellipticCentralValue_coe_eq {W : WeierstrassCurve ℚ}
    (h : ∃ L, IsNormalizedEllipticContinuation W L) :
    (ellipticCentralValue W : ℂ) = normalizedEllipticL W (1 / 2 : ℂ) := by
  change ((normalizedEllipticL W (1 / 2 : ℂ)).re : ℂ) = _
  apply Complex.conj_eq_iff_re.mp
  apply Complex.conj_eq_iff_im.mpr
  simpa using normalizedEllipticL_realPoint_im h ((1 : ℝ) / 2)

theorem ellipticCentralValue_coe_eq_of_input (input : EllipticContinuationInput)
    (W : WeierstrassCurve ℚ) (hW : W.IsElliptic) :
    (ellipticCentralValue W : ℂ) = normalizedEllipticL W (1 / 2 : ℂ) :=
  ellipticCentralValue_coe_eq (input W hW)

#print axioms conj_natCast_cpow
#print axioms intLSeries_term_conj
#print axioms intLSeriesHasSum_conj
#print axioms analyticOnNhd_conj_reflection
#print axioms normalizedEllipticContinuation_reflection
#print axioms normalizedEllipticContinuation_conj
#print axioms normalizedEllipticContinuation_realPoint_im
#print axioms normalizedEllipticL_conj
#print axioms normalizedEllipticL_realPoint_im
#print axioms ellipticCentralValue_coe_eq
#print axioms ellipticCentralValue_coe_eq_of_input

end EllipticFirstMoment
