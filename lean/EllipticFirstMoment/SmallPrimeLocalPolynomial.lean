import EllipticFirstMoment.SmallPrimeSplitReduction
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction

set_option autoImplicit false

/-!
# The actual local polynomial and finite reduction data at two and three

The first formula here retains mathlib's chosen minimal model. A separate
minimal-model comparison is needed to replace it by the selected integer
model and deduce the manuscript's periodicity statement.
-/

namespace EllipticFirstMoment.SmallPrime

open WeierstrassCurve Polynomial

noncomputable def finiteReductionPolynomial (p : ℕ) [NeZero p] (c : Fin 5 → ZMod p) : ℤ[X] :=
  1 - C (finiteTrace p c) * X +
    if (coefficientCurve c).Δ ≠ 0 then C (p : ℤ) * X ^ 2 else 0

variable {p : ℕ} [Fact p.Prime]

theorem additive_trace_small (hp : p = 2 ∨ p = 3) (c : Fin 5 → ZMod p)
    (hΔ : (coefficientCurve c).Δ = 0) (hc : (coefficientCurve c).c₄ = 0) :
    finiteTrace p c = 0 := by
  rcases hp with rfl | rfl
  · exact additive_trace_two c hΔ hc
  · exact additive_trace_three c hΔ hc

open scoped Classical in
theorem nodal_trace_small (hp : p = 2 ∨ p = 3) (c : Fin 5 → ZMod p)
    (hΔ : (coefficientCurve c).Δ = 0) (hc : (coefficientCurve c).c₄ ≠ 0) :
    finiteTrace p c = if (nodePolynomial c).Splits then 1 else -1 := by
  rcases hp with rfl | rfl
  · exact nodal_trace_two_splits c hΔ hc
  · exact nodal_trace_three_splits c hΔ hc

theorem padic_goodReduction_iff_finite (W : WeierstrassCurve ℚ_[p])
    [WeierstrassCurve.IsMinimal ℤ_[p] W] :
    W.HasGoodReduction ℤ_[p] ↔
      (coefficientCurve (weierstrassCoefficient
        ((W.reduction ℤ_[p]).map PadicInt.residueField.toRingHom))).Δ ≠ 0 := by
  rw [goodReduction_iff_reduction_discriminant]
  simp [coefficientCurve_weierstrassCoefficient]

theorem padic_multiplicativeReduction_iff_finite (W : WeierstrassCurve ℚ_[p])
    [WeierstrassCurve.IsMinimal ℤ_[p] W] :
    W.HasMultiplicativeReduction ℤ_[p] ↔
      (coefficientCurve (weierstrassCoefficient
        ((W.reduction ℤ_[p]).map PadicInt.residueField.toRingHom))).Δ = 0 ∧
      (coefficientCurve (weierstrassCoefficient
        ((W.reduction ℤ_[p]).map PadicInt.residueField.toRingHom))).c₄ ≠ 0 := by
  rw [multiplicativeReduction_iff_reduction_invariants]
  simp [coefficientCurve_weierstrassCoefficient]

theorem localPolynomial_eq_minimal_finite_data (W : WeierstrassCurve ℚ_[p])
    (hp : p = 2 ∨ p = 3) :
    W.localPolynomial ℤ_[p] = finiteReductionPolynomial p
      (weierstrassCoefficient
        (((W.minimal ℤ_[p]).reduction ℤ_[p]).map PadicInt.residueField.toRingHom)) := by
  classical
  let M := W.minimal ℤ_[p]
  let c := weierstrassCoefficient ((M.reduction ℤ_[p]).map PadicInt.residueField.toRingHom)
  change (if M.HasGoodReduction ℤ_[p] then
      1 - C ((Nat.card (IsLocalRing.ResidueField ℤ_[p]) : ℤ) + 1 -
        Nat.card (M.reduction ℤ_[p]).toAffine.Point) * X +
        C (Nat.card (IsLocalRing.ResidueField ℤ_[p]) : ℤ) * X ^ 2
    else if M.HasSplitMultiplicativeReduction ℤ_[p] then 1 - X
    else if M.HasMultiplicativeReduction ℤ_[p] then 1 + X
    else 1) = finiteReductionPolynomial p c
  rw [padic_residueField_card]
  by_cases hg : M.HasGoodReduction ℤ_[p]
  · have hd : (coefficientCurve c).Δ ≠ 0 := (padic_goodReduction_iff_finite M).mp hg
    rw [if_pos hg, padic_goodReduction_trace M hg, finiteReductionPolynomial, if_pos hd]
  · have hd : (coefficientCurve c).Δ = 0 := by
      by_contra hn
      exact hg ((padic_goodReduction_iff_finite M).mpr hn)
    rw [if_neg hg]
    by_cases hm : M.HasMultiplicativeReduction ℤ_[p]
    · have hc : (coefficientCurve c).c₄ ≠ 0 :=
        ((padic_multiplicativeReduction_iff_finite M).mp hm).2
      have ht := nodal_trace_small hp c hd hc
      by_cases hs : M.HasSplitMultiplicativeReduction ℤ_[p]
      · have hn : (nodePolynomial c).Splits := ((padic_splitReduction_iff M).mp hs).2
        rw [if_pos hn] at ht
        simp [hs, finiteReductionPolynomial, hd, ht]
      · have hn : ¬ (nodePolynomial c).Splits := fun hn =>
          hs ((padic_splitReduction_iff M).mpr ⟨hm, hn⟩)
        rw [if_neg hn] at ht
        simp [hs, hm, finiteReductionPolynomial, hd, ht]
    · have hc : (coefficientCurve c).c₄ = 0 := by
        by_contra hn
        exact hm ((padic_multiplicativeReduction_iff_finite M).mpr ⟨hd, hn⟩)
      have hs : ¬ M.HasSplitMultiplicativeReduction ℤ_[p] :=
        fun hs => hm hs.toHasMultiplicativeReduction
      have ht := additive_trace_small hp c hd hc
      simp [hs, hm, finiteReductionPolynomial, hd, ht]

#print axioms additive_trace_small
#print axioms nodal_trace_small
#print axioms padic_goodReduction_iff_finite
#print axioms padic_multiplicativeReduction_iff_finite
#print axioms localPolynomial_eq_minimal_finite_data

end EllipticFirstMoment.SmallPrime
