import EllipticFirstMoment.HighPrimeMinimality
import EllipticFirstMoment.HighPrimeShortReduction
import EllipticFirstMoment.MinimalLocalPolynomialChange
import EllipticFirstMoment.SmallPrimeLocalPolynomial

set_option autoImplicit false

/-! Identification of the actual p-adic Euler polynomial with the short
finite reduction at every prime greater than three. Primitivity is used
to prove minimality; the good, split, nonsplit and additive branches are
all proved for their actual definitions. Development draft awaiting build. -/

namespace EllipticFirstMoment.HighPrime

open WeierstrassCurve SmallPrime LocalModel

variable {p : ℕ} [Fact p.Prime]

theorem padicShortCurve_reduction_eq_short (a b : ℤ)
    [WeierstrassCurve.IsMinimal ℤ_[p] (padicShortCurve (p := p) a b)] :
    ((padicShortCurve (p := p) a b).reduction ℤ_[p]).map
        PadicInt.residueField.toRingHom =
      coefficientCurve ![0, 0, 0, (a : ZMod p), (b : ZMod p)] := by
  let V : WeierstrassCurve ℤ := ⟨0, 0, 0, a, b⟩
  have hV : V.map (Int.castRingHom ℚ_[p]) = padicShortCurve (p := p) a b := by
    ext <;> simp [V, padicShortCurve]
  letI : WeierstrassCurve.IsMinimal ℤ_[p] (V.map (Int.castRingHom ℚ_[p])) := by
    rw [hV]
    infer_instance
  have hr := integerCurve_padic_reduction (p := p) V
  rw [minimal_reduction_congr (R := ℤ_[p]) hV] at hr
  simpa [V, coefficientCurve, WeierstrassCurve.map] using hr

theorem minimalLocalPolynomial_short (a b : ℤ) (hp : 3 < p)
    [WeierstrassCurve.IsMinimal ℤ_[p] (padicShortCurve (p := p) a b)] :
    minimalLocalPolynomial ℤ_[p] (padicShortCurve (p := p) a b) =
      finiteReductionPolynomial p ![0, 0, 0, (a : ZMod p), (b : ZMod p)] := by
  classical
  let W := padicShortCurve (p := p) a b
  let c : Fin 5 → ZMod p := ![0, 0, 0, a, b]
  have hcoeff : weierstrassCoefficient
      ((W.reduction ℤ_[p]).map PadicInt.residueField.toRingHom) = c := by
    rw [padicShortCurve_reduction_eq_short]
    rfl
  have hgood : W.HasGoodReduction ℤ_[p] ↔ (coefficientCurve c).Δ ≠ 0 := by
    rw [padic_goodReduction_iff_finite, hcoeff]
  have hmult : W.HasMultiplicativeReduction ℤ_[p] ↔
      (coefficientCurve c).Δ = 0 ∧ (coefficientCurve c).c₄ ≠ 0 := by
    rw [padic_multiplicativeReduction_iff_finite, hcoeff]
  have hsplit : W.HasSplitMultiplicativeReduction ℤ_[p] ↔
      W.HasMultiplicativeReduction ℤ_[p] ∧ (nodePolynomial c).Splits := by
    rw [padic_splitReduction_iff, hcoeff]
  change minimalLocalPolynomial ℤ_[p] W = finiteReductionPolynomial p c
  unfold minimalLocalPolynomial
  rw [padic_residueField_card]
  by_cases hg : W.HasGoodReduction ℤ_[p]
  · have hd := hgood.mp hg
    rw [if_pos hg, padic_goodReduction_trace W hg, hcoeff,
      finiteReductionPolynomial, if_pos hd]
  · have hd : (coefficientCurve c).Δ = 0 := by
      by_contra hn
      exact hg (hgood.mpr hn)
    rw [if_neg hg]
    by_cases hm : W.HasMultiplicativeReduction ℤ_[p]
    · have hc := (hmult.mp hm).2
      have ht : finiteTrace p c =
          if (nodePolynomial c).Splits then 1 else -1 :=
        finiteTrace_short_nodal hp (a : ZMod p) (b : ZMod p) hd hc
      by_cases hs : W.HasSplitMultiplicativeReduction ℤ_[p]
      · have hn := (hsplit.mp hs).2
        rw [if_pos hn] at ht
        simp [hs, finiteReductionPolynomial, hd, ht]
      · have hn : ¬ (nodePolynomial c).Splits := fun hn => hs (hsplit.mpr ⟨hm, hn⟩)
        rw [if_neg hn] at ht
        simp [hs, hm, finiteReductionPolynomial, hd, ht]
    · have hc : (coefficientCurve c).c₄ = 0 := by
        by_contra hn
        exact hm (hmult.mpr ⟨hd, hn⟩)
      have hs : ¬ W.HasSplitMultiplicativeReduction ℤ_[p] :=
        fun hs => hm hs.toHasMultiplicativeReduction
      have ht : finiteTrace p c = 0 :=
        finiteTrace_short_additive hp (a : ZMod p) (b : ZMod p) hd hc
      simp [hs, hm, finiteReductionPolynomial, hd, ht]

/-- This theorem concerns the actual locally minimal elliptic factor.
Its hypotheses do not assume equality with a formal cubic factor. -/
theorem localPolynomial_short_eq_finite (a b : ℤ) (hp : 3 < p)
    (hprim : PrimitiveAt p a b) (hΔ : (padicShortCurve (p := p) a b).Δ ≠ 0) :
    (padicShortCurve (p := p) a b).localPolynomial ℤ_[p] =
      finiteReductionPolynomial p ![0, 0, 0, (a : ZMod p), (b : ZMod p)] := by
  letI := padicShortCurve_minimal_of_primitive hp a b hprim
  rw [localPolynomial_eq_of_minimal _ hΔ, minimalLocalPolynomial_short a b hp]

#print axioms padicShortCurve_reduction_eq_short
#print axioms minimalLocalPolynomial_short
#print axioms localPolynomial_short_eq_finite

end EllipticFirstMoment.HighPrime
