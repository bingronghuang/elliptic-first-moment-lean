import EllipticFirstMoment.FunctionalEquationConductor
import EllipticFirstMoment.PositiveQuotientSquareclass
import EllipticFirstMoment.SmallPrimePadicIntegralChange
import Mathlib.Data.Nat.Prime.Int

/-!
# Standard conductor arithmetic transferred to the fixed FE modulus

Static draft, not compiled or imported by the root target.
The displayed existence input packages only the classical functional equation
and the standard local conductor facts recorded in CONDUCTOR_LOCAL_SOURCES_ZH.md.
It does not contain a counting bound, the squareclass reduction, or a freely
chosen conductor function. FE uniqueness transfers its witness properties to
the canonical modulus already defined from the actual Euler continuation.
-/

namespace EllipticFirstMoment

open WeierstrassCurve
open scoped WithZero

theorem conductor_curve_baseChange_padic {p : ℕ} [Fact p.Prime] (E : ShortModel) :
    E.curve.baseChange ℚ_[p] = SmallPrime.padicShortCurve (p := p) E.a E.b := by
  ext <;> simp [ShortModel.curve, SmallPrime.padicShortCurve, WeierstrassCurve.baseChange]

private theorem conductor_prime_not_dvd_48 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    ¬ (p : ℤ) ∣ 48 := by
  intro h
  have h' : p ∣ 2 ^ 4 * 3 := by norm_num; exact_mod_cast h
  rcases hp.dvd_mul.mp h' with h2 | h3
  · have h := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h2)
    omega
  · have h := Nat.le_of_dvd (by decide : 0 < 3) h3
    omega

theorem conductor_prime_dvd_cubic_of_valuation_one {a b : ℤ} {p : ℕ}
    (hp : p.Prime) (hF : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hv : (4 * a ^ 3 + 27 * b ^ 2).natAbs.factorization p = 1) :
    (p : ℤ) ∣ 4 * a ^ 3 + 27 * b ^ 2 := by
  have h := (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hF)).mpr
    (show 1 ≤ (4 * a ^ 3 + 27 * b ^ 2).natAbs.factorization p by omega)
  apply Int.natAbs_dvd_natAbs.mp
  simpa only [pow_one, Int.natAbs_natCast] using h

theorem conductor_prime_not_dvd_a_of_valuation_one {a b : ℤ} {p : ℕ}
    (hp : p.Prime) (hp3 : 3 < p) (hF : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hv : (4 * a ^ 3 + 27 * b ^ 2).natAbs.factorization p = 1) :
    ¬ (p : ℤ) ∣ a := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp27 : ¬ (p : ℤ) ∣ 27 := by
    intro h
    have h' : p ∣ 3 ^ 3 := by norm_num; exact_mod_cast h
    have hle := Nat.le_of_dvd (by decide : 0 < 3) (hp.dvd_of_dvd_pow h')
    omega
  have hsq : ¬ (p : ℤ) ^ 2 ∣ 4 * a ^ 3 + 27 * b ^ 2 := by
    intro h
    have hn : p ^ 2 ∣ (4 * a ^ 3 + 27 * b ^ 2).natAbs := by
      simpa only [Int.natAbs_pow, Int.natAbs_natCast] using
        (Int.natAbs_dvd_natAbs.mpr h)
    have hle := (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hF)).mp hn
    omega
  intro hpa
  have ha3 : (p : ℤ) ∣ 4 * a ^ 3 :=
    dvd_mul_of_dvd_right (hpa.trans (dvd_pow_self a (by decide : 3 ≠ 0))) 4
  have hb2 : (p : ℤ) ∣ 27 * b ^ 2 := by
    simpa only [add_sub_cancel_left] using
      (conductor_prime_dvd_cubic_of_valuation_one hp hF hv).sub ha3
  have hpb : (p : ℤ) ∣ b := hpz.dvd_of_dvd_pow ((hpz.dvd_mul.mp hb2).resolve_left hp27)
  obtain ⟨a', rfl⟩ := hpa
  obtain ⟨b', rfl⟩ := hpb
  apply hsq
  refine ⟨4 * (p : ℤ) * a' ^ 3 + 27 * b' ^ 2, ?_⟩
  ring

theorem conductor_padicShortCurve_minimal {p : ℕ} [Fact p.Prime]
    (a b : ℤ) (hp3 : 3 < p) (hpa : ¬ (p : ℤ) ∣ a) :
    WeierstrassCurve.IsMinimal ℤ_[p] (SmallPrime.padicShortCurve (p := p) a b) := by
  by_contra hmin
  obtain ⟨C, hC, hu⟩ := SmallPrime.exists_small_scaling_of_not_isMinimal
    (R := ℤ_[p]) (SmallPrime.padicShortCurve (p := p) a b) hmin
  letI : WeierstrassCurve.IsIntegral ℤ_[p]
      (C • SmallPrime.padicShortCurve (p := p) a b) := hC
  obtain ⟨u, hu, hpu⟩ := SmallPrime.exists_padic_scaling_of_valuation_lt_one C hu
  have hs := SmallPrime.integralScaledInvariants_of_padic_change a b C hu
    (e := 1) (by simpa only [pow_one] using hpu)
  have h4 : (p : ℤ) ^ 4 ∣ 48 * a := by simpa only [mul_one] using hs.1
  have h1 := (dvd_pow_self (p : ℤ) (by decide : 4 ≠ 0)).trans h4
  exact hpa (((Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).dvd_mul.mp h1).resolve_left
    (conductor_prime_not_dvd_48 Fact.out hp3))

theorem conductor_padicShortCurve_integral_discriminant {p : ℕ} [Fact p.Prime]
    (a b : ℤ) :
    (integralModel ℤ_[p] (SmallPrime.padicShortCurve (p := p) a b)).Δ =
      ((-16 * (4 * a ^ 3 + 27 * b ^ 2) : ℤ) : ℤ_[p]) := by
  apply IsFractionRing.injective ℤ_[p] ℚ_[p]
  rw [integralModel_Δ_eq]
  norm_num [-PadicInt.algebraMap_apply, map_ofNat, SmallPrime.padicShortCurve,
    WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
  ring

theorem conductor_padicShortCurve_multiplicative_of_valuation_one
    {p : ℕ} [Fact p.Prime] (a b : ℤ) (hp3 : 3 < p)
    (hF : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hv : (4 * a ^ 3 + 27 * b ^ 2).natAbs.factorization p = 1) :
    (SmallPrime.padicShortCurve (p := p) a b).HasMultiplicativeReduction ℤ_[p] := by
  have hp : p.Prime := Fact.out
  have hpa := conductor_prime_not_dvd_a_of_valuation_one hp hp3 hF hv
  have hp48a : ¬ (p : ℤ) ∣ 48 * a := by
    intro h
    exact hpa (((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp h).resolve_left
      (conductor_prime_not_dvd_48 hp hp3))
  letI := conductor_padicShortCurve_minimal a b hp3 hpa
  refine { badReduction := ?_, multiplicativeReduction := ?_ }
  · rw [← integralModel_Δ_eq ℤ_[p] (SmallPrime.padicShortCurve (p := p) a b)]
    apply (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) _).mpr
    change (integralModel ℤ_[p] (SmallPrime.padicShortCurve (p := p) a b)).Δ ∈
      IsLocalRing.maximalIdeal ℤ_[p]
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton,
      conductor_padicShortCurve_integral_discriminant]
    have hi : (p : ℤ) ∣ -16 * (4 * a ^ 3 + 27 * b ^ 2) :=
      dvd_mul_of_dvd_right (conductor_prime_dvd_cubic_of_valuation_one hp hF hv) (-16)
    simpa only [pow_one] using (PadicInt.pow_p_dvd_int_iff 1
      (-16 * (4 * a ^ 3 + 27 * b ^ 2))).mpr (by simpa only [pow_one] using hi)
  · rw [← integralModel_c₄_eq ℤ_[p] (SmallPrime.padicShortCurve (p := p) a b)]
    apply (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p])).mpr
    change (integralModel ℤ_[p] (SmallPrime.padicShortCurve (p := p) a b)).c₄ ∉
      IsLocalRing.maximalIdeal ℤ_[p]
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton,
      SmallPrime.padicShortCurve_integral_c4]
    intro h
    have hi : (p : ℤ) ∣ -48 * a := by
      simpa only [pow_one] using (PadicInt.pow_p_dvd_int_iff 1 (-48 * a)).mp
        (by simpa only [pow_one, Int.cast_mul, Int.cast_neg, Int.cast_ofNat] using h)
    exact hp48a (by simpa only [neg_mul, dvd_neg] using hi)

private theorem conductor_current_discriminant_valuation_le_minimal
    {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [WeierstrassCurve.IsIntegral R W] :
    (IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ ≤
      (IsDiscreteValuationRing.maximalIdeal R).valuation K (W.minimal R).Δ := by
  let C : WeierstrassCurve.VariableChange K := (W.exists_isMinimal R).choose
  have heq : C⁻¹ • W.minimal R = W := by
    change C⁻¹ • (C • W) = W
    exact inv_smul_smul C W
  letI : WeierstrassCurve.IsIntegral R (C⁻¹ • W.minimal R) := by
    rw [heq]
    infer_instance
  have hmax := WeierstrassCurve.IsMinimal.val_Δ_maximal (R := R) (W := W.minimal R)
  have h : valuation_Δ_aux R (C⁻¹ • W.minimal R) ≤
      valuation_Δ_aux R ((1 : WeierstrassCurve.VariableChange K) • W.minimal R) := by
    rcases le_total (valuation_Δ_aux R (C⁻¹ • W.minimal R))
        (valuation_Δ_aux R ((1 : WeierstrassCurve.VariableChange K) • W.minimal R))
        with hle | hle
    · exact hle
    · exact hmax.2 (j := C⁻¹)
        (inferInstance : WeierstrassCurve.IsIntegral R (C⁻¹ • W.minimal R)) hle
  change (valuation_Δ_aux R (C⁻¹ • W.minimal R) : ℤᵐ⁰) ≤
    (valuation_Δ_aux R ((1 : WeierstrassCurve.VariableChange K) • W.minimal R) : ℤᵐ⁰) at h
  simpa only [one_smul, heq, valuation_Δ_aux_eq_of_isIntegral] using h

theorem conductor_padic_discriminant_pow_dvd_of_minimal
    {p : ℕ} [Fact p.Prime] (E : ShortModel) (k : ℕ)
    (hmin : (integralModel ℤ_[p]
        ((SmallPrime.padicShortCurve (p := p) E.a E.b).minimal ℤ_[p])).Δ ∈
      (IsLocalRing.maximalIdeal ℤ_[p]) ^ k) : (p : ℤ) ^ k ∣ E.discriminant := by
  let W := SmallPrime.padicShortCurve (p := p) E.a E.b
  let v := IsDiscreteValuationRing.maximalIdeal ℤ_[p]
  have hmin' : v.valuation ℚ_[p] (W.minimal ℤ_[p]).Δ ≤ WithZero.exp (-(k : ℤ)) := by
    rw [← integralModel_Δ_eq ℤ_[p] (W.minimal ℤ_[p]),
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    exact (v.intValuation_le_pow_iff_mem _ k).mpr hmin
  have hcurrent := (conductor_current_discriminant_valuation_le_minimal (R := ℤ_[p]) W).trans hmin'
  have hmem : (integralModel ℤ_[p] W).Δ ∈ (IsLocalRing.maximalIdeal ℤ_[p]) ^ k := by
    apply (v.intValuation_le_pow_iff_mem _ k).mp
    simpa only [← IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap (K := ℚ_[p]),
      integralModel_Δ_eq] using hcurrent
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at hmem
  have hd : (p : ℤ_[p]) ^ k ∣ (E.discriminant : ℤ_[p]) := by
    simpa only [W, conductor_padicShortCurve_integral_discriminant, ShortModel.discriminant]
      using hmem
  exact (PadicInt.pow_p_dvd_int_iff k E.discriminant).mp hd

/-- Classical boundary: Silverman C.16.3 for the actual FE; the Ogg--Saito
corollary that conductor prime powers divide the actual minimal discriminant;
and the standard conductor exponent 1 at multiplicative reduction.
Current-model divisibility and the valuation-one implication are proved below.
See ARITHMETIC_CONDUCTOR_INPUT_SOURCES_ZH.md. This is an unproved proposition,
not a new axiom or an assumption containing the manuscript's counting bound. -/
def EllipticArithmeticConductorInput : Prop :=
  ∀ E : ShortModel, E.discriminant ≠ 0 →
    ∃ N : ℕ, ∃ ε : ℂ, IsNormalizedEllipticFE E.curve N ε ∧
      (∀ (p : ℕ) (hp : p.Prime), letI : Fact p.Prime := ⟨hp⟩
        (integralModel ℤ_[p] ((SmallPrime.padicShortCurve (p := p) E.a E.b).minimal ℤ_[p])).Δ ∈
          (IsLocalRing.maximalIdeal ℤ_[p]) ^ N.factorization p) ∧
      ∀ (p : ℕ) (hp : p.Prime), letI : Fact p.Prime := ⟨hp⟩
        (SmallPrime.padicShortCurve (p := p) E.a E.b).HasMultiplicativeReduction ℤ_[p] →
          N.factorization p = 1

theorem ellipticFEConductor_dvd_discriminant
    (input : EllipticArithmeticConductorInput) (E : ShortModel)
    (hE : E.discriminant ≠ 0) : ellipticFEConductor E.curve ∣ E.discriminant.natAbs := by
  obtain ⟨N, ε, hFE, hmin, _hlocal⟩ := input E hE
  rw [ellipticFEConductor_eq_of_FE hFE]
  apply (Nat.factorization_le_iff_dvd hFE.positive.ne' (Int.natAbs_ne_zero.mpr hE)).mp
  intro p
  by_cases hp : p.Prime
  · letI : Fact p.Prime := ⟨hp⟩
    have hd := conductor_padic_discriminant_pow_dvd_of_minimal E (N.factorization p) (hmin p hp)
    apply (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hE)).mp
    simpa only [Int.natAbs_pow, Int.natAbs_natCast] using (Int.natAbs_dvd_natAbs.mpr hd)
  · simp only [Nat.factorization_eq_zero_of_not_prime _ hp, le_refl]

theorem ellipticFEConductor_local_valuation_one
    (input : EllipticArithmeticConductorInput) (E : ShortModel)
    (hE : E.discriminant ≠ 0) (p : ℕ) (hp : p.Prime) (hp3 : 3 < p)
    (hv : (4 * E.a ^ 3 + 27 * E.b ^ 2).natAbs.factorization p = 1) :
    p ∣ ellipticFEConductor E.curve := by
  obtain ⟨N, ε, hFE, _hmin, hlocal⟩ := input E hE
  rw [ellipticFEConductor_eq_of_FE hFE]
  letI : Fact p.Prime := ⟨hp⟩
  have hF : 4 * E.a ^ 3 + 27 * E.b ^ 2 ≠ 0 := by
    intro hz
    exact hE (by simp [ShortModel.discriminant, hz])
  have hval := hlocal p hp
    (conductor_padicShortCurve_multiplicative_of_valuation_one E.a E.b hp3 hF hv)
  have hd := (hp.pow_dvd_iff_le_factorization hFE.positive.ne').mpr
    (show 1 ≤ N.factorization p by omega)
  simpa only [pow_one] using hd

noncomputable def conductorSquarefreePart (E : ShortModel) : ℕ :=
  quotientSquarefreePart E.discriminant.natAbs (ellipticFEConductor E.curve)

noncomputable def conductorSquareRootPart (E : ShortModel) : ℕ :=
  quotientSquareRootPart E.discriminant.natAbs (ellipticFEConductor E.curve)

theorem conductorSquareclass_spec (input : EllipticArithmeticConductorInput)
    (E : ShortModel) (hE : E.discriminant ≠ 0) :
    0 < ellipticFEConductor E.curve ∧ 0 < conductorSquarefreePart E ∧
      0 < conductorSquareRootPart E ∧ Squarefree (conductorSquarefreePart E) ∧
      E.discriminant.natAbs = conductorSquarefreePart E *
        conductorSquareRootPart E ^ 2 * ellipticFEConductor E.curve := by
  exact positive_quotient_squareclass_spec
    (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hE))
    (ellipticFEConductor_dvd_discriminant input E hE)

theorem conductorSquareclass_rational (input : EllipticArithmeticConductorInput)
    (E : ShortModel) (hE : E.discriminant ≠ 0) :
    (E.discriminant.natAbs : ℚ) / ellipticFEConductor E.curve =
      (conductorSquarefreePart E : ℚ) * (conductorSquareRootPart E : ℚ) ^ 2 := by
  exact positive_quotient_squareclass_rational
    (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hE))
    (ellipticFEConductor_dvd_discriminant input E hE)

theorem conductorSquareclass_unique (input : EllipticArithmeticConductorInput)
    (E : ShortModel) (hE : E.discriminant ≠ 0) {R s : ℕ}
    (hR : Squarefree R) (hs : 0 < s)
    (he : E.discriminant.natAbs = R * s ^ 2 * ellipticFEConductor E.curve) :
    conductorSquarefreePart E = R ∧ conductorSquareRootPart E = s := by
  exact positive_quotient_squareclass_unique
    (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hE))
    (ellipticFEConductor_dvd_discriminant input E hE) hR hs he

theorem exists_squarefree_divisor_of_large_conductorSquareclass
    (input : EllipticArithmeticConductorInput) (E : ShortModel)
    (hE : E.discriminant ≠ 0) {T : ℝ}
    (hT : T < (conductorSquarefreePart E : ℝ)) :
    ∃ r : ℕ, T / 6 < (r : ℝ) ∧ Squarefree r ∧ r.Coprime 6 ∧
      (r : ℤ) ^ 2 ∣ 4 * E.a ^ 3 + 27 * E.b ^ 2 := by
  have hF : 4 * E.a ^ 3 + 27 * E.b ^ 2 ≠ 0 := by
    intro hz
    exact hE (by simp [ShortModel.discriminant, hz])
  have hΔ : E.discriminant.natAbs = 16 * (4 * E.a ^ 3 + 27 * E.b ^ 2).natAbs := by
    simp [ShortModel.discriminant, Int.natAbs_mul]
  have hdiv := ellipticFEConductor_dvd_discriminant input E hE
  rw [hΔ] at hdiv
  have hT' : T < (quotientSquarefreePart
      (16 * (4 * E.a ^ 3 + 27 * E.b ^ 2).natAbs) (ellipticFEConductor E.curve) : ℝ) := by
    simpa only [conductorSquarefreePart, hΔ] using hT
  exact exists_squarefree_divisor_of_large_quotient_squareclass hF hdiv hT'
    (fun p hp hp3 hv => ellipticFEConductor_local_valuation_one input E hE p hp hp3 hv)

end EllipticFirstMoment
