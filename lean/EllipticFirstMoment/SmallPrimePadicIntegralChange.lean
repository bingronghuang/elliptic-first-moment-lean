import EllipticFirstMoment.SmallPrimePadicCandidates
import EllipticFirstMoment.SmallPrimeIntegralChange
import EllipticFirstMoment.SmallPrimeMinimalityCriterion
import EllipticFirstMoment.SmallPrimeScalingBound

/-!
# Actual p-adic integral changes and their divisibility consequences

This file uses the genuine `VariableChange` action and `IsIntegral`
predicate. Divisibility of the five short-equation numerators is derived
from integrality of the target. No minimality or periodicity conclusion
is included as an input.
-/

namespace EllipticFirstMoment.SmallPrime

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

noncomputable def padicShortCurve (a b : ℤ) : WeierstrassCurve ℚ_[p] :=
  ⟨0, 0, 0, a, b⟩

instance padicShortCurve_integral (a b : ℤ) :
    WeierstrassCurve.IsIntegral ℤ_[p] (padicShortCurve (p := p) a b) := by
  refine ⟨⟨(⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ_[p]), ?_⟩⟩
  ext <;> simp [padicShortCurve, WeierstrassCurve.baseChange]

def weierstrassCoefficient {R : Type*} (W : WeierstrassCurve R) : Fin 5 → R :=
  ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆]

theorem padicNumerator_eq_scaling_mul (a b : ℤ)
    (C : WeierstrassCurve.VariableChange ℚ_[p])
    [WeierstrassCurve.IsIntegral ℤ_[p] (C • padicShortCurve (p := p) a b)]
    {u : ℤ_[p]} (hu : algebraMap ℤ_[p] ℚ_[p] u = C.u)
    (τ : Fin 3 → ℤ_[p])
    (hr : algebraMap ℤ_[p] ℚ_[p] (τ 0) = C.r)
    (hs : algebraMap ℤ_[p] ℚ_[p] (τ 1) = C.s)
    (ht : algebraMap ℤ_[p] ℚ_[p] (τ 2) = C.t) (i : Fin 5) :
    padicNumerator a b τ i = u ^ denominatorExponent i *
      weierstrassCoefficient (integralModel ℤ_[p] (C • padicShortCurve (p := p) a b)) i := by
  apply IsFractionRing.injective ℤ_[p] ℚ_[p]
  fin_cases i <;>
    simp [-PadicInt.algebraMap_apply, padicNumerator, denominatorExponent, weierstrassCoefficient,
      map_ofNat, hu, hr, hs, ht, integralModel_a₁_eq, integralModel_a₂_eq,
      integralModel_a₃_eq, integralModel_a₄_eq, integralModel_a₆_eq,
      variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, variableChange_a₆, padicShortCurve,
      Units.val_inv_eq_inv_val]
  all_goals field_simp
  all_goals ring

theorem exists_padicAdmissible_of_integral_change (a b : ℤ)
    (C : WeierstrassCurve.VariableChange ℚ_[p])
    [WeierstrassCurve.IsIntegral ℤ_[p] (C • padicShortCurve (p := p) a b)]
    {u : ℤ_[p]} (hu : algebraMap ℤ_[p] ℚ_[p] u = C.u)
    (hp : (p : ℤ_[p]) ∣ u) :
    ∃ τ : Fin 3 → ℤ_[p], PadicAdmissible a b τ := by
  obtain ⟨⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩⟩ :=
    translations_integral_of_integral_scaling (R := ℤ_[p])
      (W := padicShortCurve (p := p) a b) rfl hu
  let τ : Fin 3 → ℤ_[p] := ![r, s, t]
  refine ⟨τ, ?_⟩
  intro i
  rw [padicNumerator_eq_scaling_mul a b C hu τ
    (by simpa [τ] using hr) (by simpa [τ] using hs) (by simpa [τ] using ht)]
  exact (pow_dvd_pow_of_dvd hp (denominatorExponent i)).mul_right _

theorem exists_padic_scaling_of_valuation_lt_one
    (C : WeierstrassCurve.VariableChange ℚ_[p])
    (h : (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p] (C.u : ℚ_[p]) < 1) :
    ∃ u : ℤ_[p], algebraMap ℤ_[p] ℚ_[p] u = C.u ∧ (p : ℤ_[p]) ∣ u := by
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.exists_lift_of_le_one h.le
  refine ⟨u, hu, ?_⟩
  rw [← hu] at h
  have hm := (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem
    (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) u).mp h
  change u ∈ IsLocalRing.maximalIdeal ℤ_[p] at hm
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hm
  exact hm

/-- If the exact finite search fails, the original p-adic short equation
is minimal in mathlib's discriminant-valuation sense. -/
theorem padicShortCurve_minimal_of_no_candidate (a b : ℤ)
    (hc : canonicalCandidate p a b = none) :
    WeierstrassCurve.IsMinimal ℤ_[p] (padicShortCurve (p := p) a b) := by
  by_contra hn
  obtain ⟨C, hC, hu⟩ := exists_small_scaling_of_not_isMinimal
    (R := ℤ_[p]) (padicShortCurve (p := p) a b) hn
  let : WeierstrassCurve.IsIntegral ℤ_[p] (C • padicShortCurve (p := p) a b) := hC
  obtain ⟨u, hu, hpu⟩ := exists_padic_scaling_of_valuation_lt_one C hu
  exact (canonicalCandidate_none_iff_padic a b).mp hc
    (exists_padicAdmissible_of_integral_change a b C hu hpu)

theorem padicShortCurve_integral_c4 (a b : ℤ) :
    (integralModel ℤ_[p] (padicShortCurve (p := p) a b)).c₄ = -48 * (a : ℤ_[p]) := by
  apply IsFractionRing.injective ℤ_[p] ℚ_[p]
  rw [integralModel_c₄_eq]
  norm_num [-PadicInt.algebraMap_apply, map_ofNat, padicShortCurve, c₄, b₂, b₄]
  ring

theorem padicShortCurve_integral_c6 (a b : ℤ) :
    (integralModel ℤ_[p] (padicShortCurve (p := p) a b)).c₆ = -864 * (b : ℤ_[p]) := by
  apply IsFractionRing.injective ℤ_[p] ℚ_[p]
  rw [integralModel_c₆_eq]
  norm_num [-PadicInt.algebraMap_apply, map_ofNat, padicShortCurve, c₆, b₂, b₄, b₆]
  ring

theorem integralScaledInvariants_of_padic_change (a b : ℤ)
    (C : WeierstrassCurve.VariableChange ℚ_[p])
    [WeierstrassCurve.IsIntegral ℤ_[p] (C • padicShortCurve (p := p) a b)]
    {u : ℤ_[p]} (hu : algebraMap ℤ_[p] ℚ_[p] u = C.u)
    {e : ℕ} (he : (p : ℤ_[p]) ^ e ∣ u) : IntegralScaledInvariants p a b e := by
  have h4 := integral_c4_scaling_identity (R := ℤ_[p])
    (W := padicShortCurve (p := p) a b) rfl hu
  have h6 := integral_c6_scaling_identity (R := ℤ_[p])
    (W := padicShortCurve (p := p) a b) rfl hu
  rw [padicShortCurve_integral_c4] at h4
  rw [padicShortCurve_integral_c6] at h6
  have hd4 : (p : ℤ_[p]) ^ (4 * e) ∣ (48 * a : ℤ) := by
    have hd := (pow_dvd_pow_of_dvd he 4).mul_right
      (integralModel ℤ_[p] (C • padicShortCurve (p := p) a b)).c₄
    rw [h4] at hd
    simpa only [← pow_mul, Nat.mul_comm e 4, Int.cast_mul, Int.cast_ofNat,
      neg_mul, dvd_neg] using hd
  have hd6 : (p : ℤ_[p]) ^ (6 * e) ∣ (864 * b : ℤ) := by
    have hd := (pow_dvd_pow_of_dvd he 6).mul_right
      (integralModel ℤ_[p] (C • padicShortCurve (p := p) a b)).c₆
    rw [h6] at hd
    simpa only [← pow_mul, Nat.mul_comm e 6, Int.cast_mul, Int.cast_ofNat,
      neg_mul, dvd_neg] using hd
  exact ⟨(PadicInt.pow_p_dvd_int_iff (4 * e) (48 * a)).mp hd4,
    (PadicInt.pow_p_dvd_int_iff (6 * e) (864 * b)).mp hd6⟩

theorem no_padic_square_scaling_of_primitive (a b : ℤ)
    (hp : p = 2 ∨ p = 3) (hprim : PrimitiveAt p a b)
    (C : WeierstrassCurve.VariableChange ℚ_[p])
    [WeierstrassCurve.IsIntegral ℤ_[p] (C • padicShortCurve (p := p) a b)]
    {u : ℤ_[p]} (hu : algebraMap ℤ_[p] ℚ_[p] u = C.u) :
    ¬ (p : ℤ_[p]) ^ 2 ∣ u := by
  intro hd
  have h := scalingExponent_le_one hp hprim
    (integralScaledInvariants_of_padic_change a b C hu hd)
  omega

#print axioms padicShortCurve_integral
#print axioms padicNumerator_eq_scaling_mul
#print axioms exists_padicAdmissible_of_integral_change
#print axioms exists_padic_scaling_of_valuation_lt_one
#print axioms padicShortCurve_minimal_of_no_candidate
#print axioms padicShortCurve_integral_c4
#print axioms padicShortCurve_integral_c6
#print axioms integralScaledInvariants_of_padic_change
#print axioms no_padic_square_scaling_of_primitive

end EllipticFirstMoment.SmallPrime
