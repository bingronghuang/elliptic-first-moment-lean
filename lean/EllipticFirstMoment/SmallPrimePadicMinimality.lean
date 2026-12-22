import EllipticFirstMoment.SmallPrimePadicIntegralChange
import EllipticFirstMoment.SmallPrimeWeierstrass

/-!
# The selected integer equation is actually minimal at two and three

A successful division has scaling parameter p. Any further improving
integral change would therefore give a total scaling divisible by p^2,
which the primitive short-model invariant bounds exclude. The failed
branch uses the exact p-adic/finite-candidate equivalence.
-/

namespace EllipticFirstMoment.SmallPrime

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

theorem padic_division_minimal (a b : ℤ) (hp : p = 2 ∨ p = 3)
    (hprim : PrimitiveAt p a b) (D : WeierstrassCurve.VariableChange ℚ_[p])
    (hD : (D.u : ℚ_[p]) = p)
    [WeierstrassCurve.IsIntegral ℤ_[p] (D • padicShortCurve (p := p) a b)] :
    WeierstrassCurve.IsMinimal ℤ_[p] (D • padicShortCurve (p := p) a b) := by
  by_contra hn
  obtain ⟨C, hC, hv⟩ := exists_small_scaling_of_not_isMinimal
    (R := ℤ_[p]) (D • padicShortCurve (p := p) a b) hn
  obtain ⟨u, hu, hpu⟩ := exists_padic_scaling_of_valuation_lt_one C hv
  let : WeierstrassCurve.IsIntegral ℤ_[p] ((C * D) • padicShortCurve (p := p) a b) := by
    simpa only [mul_smul] using hC
  have hutotal : algebraMap ℤ_[p] ℚ_[p] (u * p) = ((C * D).u : ℚ_[p]) := by
    simp only [map_mul, map_natCast, hu, VariableChange.mul_def, Units.val_mul, hD]
  apply no_padic_square_scaling_of_primitive a b hp hprim (C * D) hutotal
  simpa only [pow_two] using mul_dvd_mul hpu (dvd_refl (p : ℤ_[p]))

noncomputable def padicDivisionChange (u : Translation) :
    WeierstrassCurve.VariableChange ℚ_[p] :=
  (divisionChange p (Fact.out : p.Prime).pos u).baseChange ℚ_[p]

theorem padicDivisionChange_u (u : Translation) :
    ((padicDivisionChange (p := p) u).u : ℚ_[p]) = p := by
  simp [padicDivisionChange, VariableChange.baseChange, VariableChange.map, divisionChange]

theorem padicDivisionChange_eq_integralCurve (a b : ℤ) (u : Translation)
    (hu : Admissible p a b u) :
    padicDivisionChange (p := p) u • padicShortCurve (p := p) a b =
      (integralDividedCurve p a b u).map (Int.castRingHom ℚ_[p]) := by
  have hshort : (ShortModel.curve ⟨a, b⟩).map (algebraMap ℚ ℚ_[p]) =
      padicShortCurve (p := p) a b := by
    ext <;> simp [ShortModel.curve, padicShortCurve]
  have htarget : ((integralDividedCurve p a b u).map (Int.castRingHom ℚ)).map
      (algebraMap ℚ ℚ_[p]) = (integralDividedCurve p a b u).map
        (Int.castRingHom ℚ_[p]) := by
    ext <;> simp
  rw [padicDivisionChange, VariableChange.baseChange, ← hshort, map_variableChange,
    divisionChange_eq_integralDividedCurve (Fact.out : p.Prime).pos a b u hu, htarget]

theorem padicDivisionChange_integral (a b : ℤ) (u : Translation)
    (hu : Admissible p a b u) :
    WeierstrassCurve.IsIntegral ℤ_[p]
      (padicDivisionChange (p := p) u • padicShortCurve (p := p) a b) := by
  refine ⟨⟨(integralDividedCurve p a b u).map (Int.castRingHom ℤ_[p]), ?_⟩⟩
  rw [padicDivisionChange_eq_integralCurve a b u hu]
  ext <;> simp [WeierstrassCurve.baseChange]

noncomputable def selectedIntegralCurve (p : ℕ) (a b : ℤ) : WeierstrassCurve ℤ :=
  match canonicalCandidate p a b with
  | none => ⟨0, 0, 0, a, b⟩
  | some c => integralDividedCurve p a b (candidateTranslation c)

theorem selectedIntegralCurve_reduction (p : ℕ) (a b : ℤ) :
    (selectedIntegralCurve p a b).map (Int.castRingHom (ZMod p)) = selectedCurve p a b := by
  cases hc : canonicalCandidate p a b with
  | none =>
      simpa only [selectedIntegralCurve, hc] using (selectedCurve_none hc).symm
  | some c =>
      simpa only [selectedIntegralCurve, hc] using (selectedCurve_some hc).symm

/-- This statement uses mathlib's actual minimality class. In particular,
the input does not assume that the finite-search output is minimal. -/
theorem selectedIntegralCurve_minimal (a b : ℤ) (hp : p = 2 ∨ p = 3)
    (hprim : PrimitiveAt p a b) :
    WeierstrassCurve.IsMinimal ℤ_[p]
      ((selectedIntegralCurve p a b).map (Int.castRingHom ℚ_[p])) := by
  cases hc : canonicalCandidate p a b with
  | none =>
      simpa [selectedIntegralCurve, hc, padicShortCurve, WeierstrassCurve.map] using
        padicShortCurve_minimal_of_no_candidate (p := p) a b hc
  | some c =>
      have hadm := canonicalCandidate_some_admissible hc
      let := padicDivisionChange_integral a b (candidateTranslation c) hadm
      have hmin := padic_division_minimal a b hp hprim
        (padicDivisionChange (p := p) (candidateTranslation c))
        (padicDivisionChange_u (candidateTranslation c))
      rw [padicDivisionChange_eq_integralCurve a b (candidateTranslation c) hadm] at hmin
      simpa only [selectedIntegralCurve, hc] using hmin

#print axioms padic_division_minimal
#print axioms padicDivisionChange_u
#print axioms padicDivisionChange_eq_integralCurve
#print axioms padicDivisionChange_integral
#print axioms selectedIntegralCurve_reduction
#print axioms selectedIntegralCurve_minimal

end EllipticFirstMoment.SmallPrime
