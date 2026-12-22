import EllipticFirstMoment.SmallPrimeFiniteReduction
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! The finite nodal trace uses the same splitting polynomial as
`WeierstrassCurve.HasSplitMultiplicativeReduction`. -/

namespace EllipticFirstMoment.SmallPrime

open Polynomial
open scoped Classical

noncomputable def nodePolynomial {K : Type*} [CommRing K] (c : Fin 5 → K) : K[X] :=
  let W := coefficientCurve c
  C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X -
    C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)

theorem nodePolynomial_eval {K : Type*} [CommRing K] (c : Fin 5 → K) (z : K) :
    (nodePolynomial c).eval z = nodeValue c z := by
  simp [nodePolynomial, nodeValue]

theorem nodePolynomial_natDegree {K : Type*} [Field K] (c : Fin 5 → K)
    (hc : (coefficientCurve c).c₄ ≠ 0) : (nodePolynomial c).natDegree = 2 := by
  simpa only [nodePolynomial, sub_eq_add_neg, ← map_neg] using
    natDegree_quadratic (b := (coefficientCurve c).a₁ * (coefficientCurve c).c₄)
      (c := -(54 * (coefficientCurve c).b₆ -
        3 * (coefficientCurve c).b₂ * (coefficientCurve c).b₄ +
        (coefficientCurve c).a₂ * (coefficientCurve c).c₄)) hc

theorem nodePolynomial_splits_iff_exists {K : Type*} [Field K] (c : Fin 5 → K)
    (hc : (coefficientCurve c).c₄ ≠ 0) :
    (nodePolynomial c).Splits ↔ ∃ z, nodeValue c z = 0 := by
  have hd := nodePolynomial_natDegree c hc
  constructor
  · intro hs
    have hd0 : (nodePolynomial c).degree ≠ 0 := by
      intro hz
      have hn : (nodePolynomial c).natDegree = 0 := natDegree_eq_of_degree_eq_some hz
      omega
    simpa only [nodePolynomial_eval] using hs.exists_eval_eq_zero hd0
  · rintro ⟨z, hz⟩
    apply Splits.of_natDegree_eq_two hd
    simpa only [nodePolynomial_eval] using hz

theorem nodal_trace_two_splits (c : Fin 5 → ZMod 2)
    (hΔ : (coefficientCurve c).Δ = 0) (hc : (coefficientCurve c).c₄ ≠ 0) :
    finiteTrace 2 c = if (nodePolynomial c).Splits then 1 else -1 := by
  classical
  simpa only [nodePolynomial_splits_iff_exists c hc] using nodal_trace_two c hΔ hc

theorem nodal_trace_three_splits (c : Fin 5 → ZMod 3)
    (hΔ : (coefficientCurve c).Δ = 0) (hc : (coefficientCurve c).c₄ ≠ 0) :
    finiteTrace 3 c = if (nodePolynomial c).Splits then 1 else -1 := by
  classical
  simpa only [nodePolynomial_splits_iff_exists c hc] using nodal_trace_three c hΔ hc

#print axioms nodePolynomial_eval
#print axioms nodePolynomial_natDegree
#print axioms nodePolynomial_splits_iff_exists
#print axioms nodal_trace_two_splits
#print axioms nodal_trace_three_splits

end EllipticFirstMoment.SmallPrime
