import EllipticFirstMoment.SmallPrimeLocalPolynomial

/-!
# Periodicity of the actual p-adic local polynomial

The choice of minimal model is removed using unit descent and the
explicit affine equation equivalence. Nonsingularity is retained as an
essential hypothesis for that comparison.
-/

namespace EllipticFirstMoment.SmallPrime

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

/-- Equality of the underlying curves also transports the minimality
instance used by `reduction`. Rewriting only the reduced curve avoids
abstracting over a curve while keeping its old dependent proof term. -/
theorem padic_reduction_congr {U V : WeierstrassCurve ℚ_[p]}
    [WeierstrassCurve.IsMinimal ℤ_[p] U] [WeierstrassCurve.IsMinimal ℤ_[p] V]
    (h : U = V) : U.reduction ℤ_[p] = V.reduction ℤ_[p] := by
  subst V
  rfl

theorem affineSolutions_card_eq_equation_card (V : WeierstrassCurve (ZMod p)) :
    (affineSolutions p (weierstrassCoefficient V)).card =
      Nat.card {xy : ZMod p × ZMod p // V.toAffine.Equation xy.1 xy.2} := by
  have h := Nat.card_congr (affineSolutionsEquiv (weierstrassCoefficient V))
  simpa only [coefficientCurve_weierstrassCoefficient, Nat.card_eq_finsetCard] using h.symm

theorem finiteTrace_variableChange (V : WeierstrassCurve (ZMod p))
    (C : VariableChange (ZMod p)) :
    finiteTrace p (weierstrassCoefficient (C • V)) =
      finiteTrace p (weierstrassCoefficient V) := by
  simp only [finiteTrace, affineSolutions_card_eq_equation_card,
    card_equationSolutions_change]

theorem finiteReductionPolynomial_variableChange (V : WeierstrassCurve (ZMod p))
    (C : VariableChange (ZMod p)) :
    finiteReductionPolynomial p (weierstrassCoefficient (C • V)) =
      finiteReductionPolynomial p (weierstrassCoefficient V) := by
  simp only [finiteReductionPolynomial, finiteTrace_variableChange,
    coefficientCurve_weierstrassCoefficient, ne_eq, discriminant_zero_change_iff]

theorem finiteReductionPolynomial_minimal_change (W : WeierstrassCurve ℚ_[p])
    [WeierstrassCurve.IsMinimal ℤ_[p] W] (C : VariableChange ℚ_[p])
    [WeierstrassCurve.IsMinimal ℤ_[p] (C • W)] (hΔ : W.Δ ≠ 0) :
    finiteReductionPolynomial p (weierstrassCoefficient
      (((C • W).reduction ℤ_[p]).map PadicInt.residueField.toRingHom)) =
    finiteReductionPolynomial p (weierstrassCoefficient
      ((W.reduction ℤ_[p]).map PadicInt.residueField.toRingHom)) := by
  obtain ⟨D, hD⟩ := minimal_change_descends (R := ℤ_[p]) W C hΔ
  rw [reduction_change_of_descent W C D hD, ← map_variableChange]
  exact finiteReductionPolynomial_variableChange _ _

theorem localPolynomial_eq_any_minimal_finite_data (W : WeierstrassCurve ℚ_[p])
    (D : VariableChange ℚ_[p]) [WeierstrassCurve.IsMinimal ℤ_[p] (D • W)]
    (hp : p = 2 ∨ p = 3) (hΔ : W.Δ ≠ 0) :
    W.localPolynomial ℤ_[p] = finiteReductionPolynomial p (weierstrassCoefficient
      (((D • W).reduction ℤ_[p]).map PadicInt.residueField.toRingHom)) := by
  let M := (W.exists_isMinimal ℤ_[p]).choose
  have hM : (M * D⁻¹) • (D • W) = W.minimal ℤ_[p] := by
    rw [mul_smul, inv_smul_smul]
    rfl
  let : WeierstrassCurve.IsMinimal ℤ_[p] ((M * D⁻¹) • (D • W)) := by
    rw [hM]
    infer_instance
  have hd : (D • W).Δ ≠ 0 := (not_congr (discriminant_zero_change_iff W D)).mpr hΔ
  rw [localPolynomial_eq_minimal_finite_data W hp, ← padic_reduction_congr hM]
  exact finiteReductionPolynomial_minimal_change (D • W) (M * D⁻¹) hd

theorem selectedIntegralCurve_is_variableChange (a b : ℤ) :
    ∃ D : VariableChange ℚ_[p], D • padicShortCurve (p := p) a b =
      (selectedIntegralCurve p a b).map (Int.castRingHom ℚ_[p]) := by
  cases hc : canonicalCandidate p a b with
  | none =>
      refine ⟨1, ?_⟩
      simp [selectedIntegralCurve, hc, padicShortCurve, WeierstrassCurve.map]
  | some c =>
      refine ⟨padicDivisionChange (candidateTranslation c), ?_⟩
      simpa only [selectedIntegralCurve, hc] using
        padicDivisionChange_eq_integralCurve a b (candidateTranslation c)
          (canonicalCandidate_some_admissible hc)

theorem localPolynomial_eq_selected_finite_data (a b : ℤ)
    (hp : p = 2 ∨ p = 3) (hprim : PrimitiveAt p a b)
    (hΔ : (padicShortCurve (p := p) a b).Δ ≠ 0) :
    (padicShortCurve (p := p) a b).localPolynomial ℤ_[p] =
      finiteReductionPolynomial p (weierstrassCoefficient (selectedCurve p a b)) := by
  obtain ⟨D, hD⟩ := selectedIntegralCurve_is_variableChange (p := p) a b
  let := selectedIntegralCurve_minimal a b hp hprim
  let : WeierstrassCurve.IsMinimal ℤ_[p] (D • padicShortCurve (p := p) a b) := by
    rw [hD]
    infer_instance
  have h := localPolynomial_eq_any_minimal_finite_data
    (padicShortCurve (p := p) a b) D hp hΔ
  rw [padic_reduction_congr hD, selectedCurve_eq_actual_reduction a b hp hprim] at h
  exact h

theorem actual_localPolynomial_congr (hp : p = 2 ∨ p = 3)
    {a b a' b' : ℤ} (ha : a ≡ a' [ZMOD (p : ℤ) ^ 7])
    (hb : b ≡ b' [ZMOD (p : ℤ) ^ 7]) (hprim : PrimitiveAt p a b)
    (hΔ : (padicShortCurve (p := p) a b).Δ ≠ 0)
    (hΔ' : (padicShortCurve (p := p) a' b').Δ ≠ 0) :
    (padicShortCurve (p := p) a b).localPolynomial ℤ_[p] =
      (padicShortCurve (p := p) a' b').localPolynomial ℤ_[p] := by
  rw [localPolynomial_eq_selected_finite_data a b hp hprim hΔ,
    localPolynomial_eq_selected_finite_data a' b' hp
      ((primitiveAt_congr ha hb).mp hprim) hΔ',
    selectedCurve_congr (Fact.out : p.Prime).pos ha hb]

theorem actual_localPowerSeries_congr (hp : p = 2 ∨ p = 3)
    {a b a' b' : ℤ} (ha : a ≡ a' [ZMOD (p : ℤ) ^ 7])
    (hb : b ≡ b' [ZMOD (p : ℤ) ^ 7]) (hprim : PrimitiveAt p a b)
    (hΔ : (padicShortCurve (p := p) a b).Δ ≠ 0)
    (hΔ' : (padicShortCurve (p := p) a' b').Δ ≠ 0) :
    (padicShortCurve (p := p) a b).localPowerSeries ℤ_[p] =
      (padicShortCurve (p := p) a' b').localPowerSeries ℤ_[p] := by
  unfold WeierstrassCurve.localPowerSeries
  rw [actual_localPolynomial_congr hp ha hb hprim hΔ hΔ']

theorem actual_localEulerFactor_congr (hp : p = 2 ∨ p = 3)
    {a b a' b' : ℤ} (ha : a ≡ a' [ZMOD (p : ℤ) ^ 7])
    (hb : b ≡ b' [ZMOD (p : ℤ) ^ 7]) (hprim : PrimitiveAt p a b)
    (hΔ : (padicShortCurve (p := p) a b).Δ ≠ 0)
    (hΔ' : (padicShortCurve (p := p) a' b').Δ ≠ 0) :
    (padicShortCurve (p := p) a b).localEulerFactor ℤ_[p] =
      (padicShortCurve (p := p) a' b').localEulerFactor ℤ_[p] := by
  unfold WeierstrassCurve.localEulerFactor
  rw [actual_localPowerSeries_congr hp ha hb hprim hΔ hΔ']

#print axioms padic_reduction_congr
#print axioms affineSolutions_card_eq_equation_card
#print axioms finiteTrace_variableChange
#print axioms finiteReductionPolynomial_variableChange
#print axioms finiteReductionPolynomial_minimal_change
#print axioms localPolynomial_eq_any_minimal_finite_data
#print axioms selectedIntegralCurve_is_variableChange
#print axioms localPolynomial_eq_selected_finite_data
#print axioms actual_localPolynomial_congr
#print axioms actual_localPowerSeries_congr
#print axioms actual_localEulerFactor_congr

end EllipticFirstMoment.SmallPrime
