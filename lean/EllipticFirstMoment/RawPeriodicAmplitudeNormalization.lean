import EllipticFirstMoment.RawPeriodicReciprocity
import EllipticFirstMoment.RawPrincipalDyadicBlock

set_option autoImplicit false

/-!
# Exact amplitude normalization of the original periodic dyadic term

The real power identities are proved with their positivity hypotheses.
The coefficient remains b(r) μ(r) τ_r/sqrt(r), so the normalized amplitude
recovers exactly the original μ(r) τ_r/r² weight. The Fourier arguments
are identified using the original signed h,k and the two fixed signs.

The final identity retains the outside positive k profile, the actual
periodic Fourier transform, Jacobi factor, rational cubic phase and the
coprimality mask r with c|k|². No normalization equality or estimate is a
caller hypothesis. Principal/nonprincipal splitting and infinite summation
are separate. This source awaits root-controlled compilation and axiom audit.
-/

namespace EllipticFirstMoment

open scoped SchwartzMap

/-- The actual signed Fourier coordinates at x=|h|/H and y=r/P.
Only the sign identities themselves are needed for this exact equality. -/
theorem raw_periodic_frequencyMap_normalization
    (A B εH εK H P K : ℝ) {c r : ℕ} [NeZero c] [NeZero r]
    (hH : 0 < H) (hP : 0 < P) (hK : 0 < K) (h k : ℤ)
    (hh : (h : ℝ) = εH * |(h : ℝ)|) (hk : (k : ℝ) = εK * |(k : ℝ)|) :
    RawDyadic.frequencyMap (A * H / ((c : ℝ) * P)) (B * K / ((c : ℝ) * P))
        (|(k : ℝ)| / K) εH εK (|(h : ℝ)| / H, (r : ℝ) / P) =
      (A * (h : ℝ) / ((c : ℝ) * (r : ℝ)),
        B * (k : ℝ) / ((c : ℝ) * (r : ℝ))) := by
  have hc0 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  apply Prod.ext
  · dsimp only [RawDyadic.frequencyMap]
    calc
      _ = A * (εH * |(h : ℝ)|) / ((c : ℝ) * (r : ℝ)) := by
        field_simp [hc0, hr0, hH.ne', hP.ne'] <;> ring
      _ = _ := by rw [← hh]
  · dsimp only [RawDyadic.frequencyMap]
    calc
      _ = B * (εK * |(k : ℝ)|) / ((c : ℝ) * (r : ℝ)) := by
        field_simp [hc0, hr0, hP.ne', hK.ne'] <;> ring
      _ = _ := by rw [← hk]

/-- The outer P power and the actual radial amplitude multiply to the
original r power. Positivity justifies the real-power product rule. -/
theorem raw_periodic_radial_power {P ρ : ℝ} (hP : 0 < P) (hρ : 0 < ρ) :
    P ^ (-(3 / 2 : ℝ)) * (ρ / P) ^ (-(3 / 2 : ℝ)) = ρ ^ (-(3 / 2 : ℝ)) := by
  rw [← Real.mul_rpow hP.le (div_nonneg hρ.le hP.le)]
  have hprod : P * (ρ / P) = ρ := by field_simp [hP.ne'] <;> ring
  rw [hprod]

/-- The sqrt(r) denominator already contained in b′ must be retained:
r^(-3/2)/sqrt(r) equals 1/r², not r^(-3/2). -/
theorem raw_periodic_radial_power_div_sqrt {ρ : ℝ} (hρ : 0 < ρ) :
    ρ ^ (-(3 / 2 : ℝ)) / Real.sqrt ρ = 1 / ρ ^ 2 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hρ]
  have hexp : -(3 / 2 : ℝ) - 1 / 2 = -(2 : ℝ) := by norm_num
  rw [hexp, Real.rpow_neg hρ.le, Real.rpow_two, one_div]

/-- The true amplitude recovers the original Fourier factor and h
profile on the sharp dyadic r interval. The k profile remains outside. -/
theorem raw_periodic_amplitude_normalization
    (w : 𝓢(ℝ × ℝ, ℂ)) (A B εH εK H P K : ℝ)
    {c r : ℕ} [NeZero c] [NeZero r]
    (hH : 0 < H) (hP : 0 < P) (hK : 0 < K) (h k : ℤ)
    (hh : (h : ℝ) = εH * |(h : ℝ)|) (hk : (k : ℝ) = εK * |(k : ℝ)|)
    (hr : P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P) :
    (((P ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
      RawDyadic.amplitude w (A * H / ((c : ℝ) * P)) (B * K / ((c : ℝ) * P))
        (|(k : ℝ)| / K) εH εK (|(h : ℝ)| / H, (r : ℝ) / P)) =
      (((r : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
        fourierTwo w (A * (h : ℝ) / ((c : ℝ) * (r : ℝ)))
          (B * (k : ℝ) / ((c : ℝ) * (r : ℝ))) *
        (RawDyadic.positiveProfile (|(h : ℝ)| / H) : ℂ) := by
  have hrpos : 0 < (r : ℝ) := hP.trans hr.1
  have hf := raw_periodic_frequencyMap_normalization (c := c) (r := r)
    A B εH εK H P K hH hP hK h k hh hk
  have hcut := RawDyadic.rCutoff_div_one hP ⟨hr.1.le, hr.2⟩
  have hpow : (((P ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
      ((((r : ℝ) / P) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)) =
      (((r : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, raw_periodic_radial_power hP hrpos]
  simp only [RawDyadic.amplitude, Real.rpow_eq_pow, hf, hcut, Complex.ofReal_one, mul_one]
  calc
    _ = ((((P ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
        ((((r : ℝ) / P) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)) *
        fourierTwo w (A * (h : ℝ) / ((c : ℝ) * (r : ℝ)))
          (B * (k : ℝ) / ((c : ℝ) * (r : ℝ)))) *
        (RawDyadic.positiveProfile (|(h : ℝ)| / H) : ℂ) := by ring
    _ = _ := by rw [hpow]

/-- Combine the actual Gauss normalization μτ/sqrt(r) with r^(-3/2).
Squarefreeness is not needed for this algebraic equality. -/
theorem raw_periodic_normalized_coefficient_radial
    (b : ℕ → ℂ) (r : ℕ) [NeZero r] (hr : 0 < (r : ℝ)) :
    rawPrincipalNormalizedCoefficient b r *
        (((r : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) =
      b r * ((ArithmeticFunction.moebius r : ℂ) *
        gaussSum (jacobiChar r) ZMod.stdAddChar / (r : ℂ) ^ 2) := by
  have hpow := congrArg (fun x : ℝ => (x : ℂ)) (raw_periodic_radial_power_div_sqrt hr)
  push_cast at hpow
  rw [rawPrincipalNormalizedCoefficient, dif_neg (NeZero.ne r)]
  calc
    _ = b r * ((ArithmeticFunction.moebius r : ℂ) *
        gaussSum (jacobiChar r) ZMod.stdAddChar) *
        ((((r : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) / (Real.sqrt r : ℂ)) := by ring
    _ = b r * ((ArithmeticFunction.moebius r : ℂ) *
        gaussSum (jacobiChar r) ZMod.stdAddChar) * (1 / (r : ℂ) ^ 2) := by rw [hpow]
    _ = _ := by ring

/-- Complete scalar normalization, preserving b′ itself and every
actual Fourier scale and profile. No normalization identity is an input. -/
theorem raw_periodic_coefficient_amplitude_normalization
    (w : 𝓢(ℝ × ℝ, ℂ)) (b : ℕ → ℂ) (A B εH εK H P K : ℝ)
    {c r : ℕ} [NeZero c] [NeZero r]
    (hH : 0 < H) (hP : 0 < P) (hK : 0 < K) (h k : ℤ)
    (hh : (h : ℝ) = εH * |(h : ℝ)|) (hk : (k : ℝ) = εK * |(k : ℝ)|)
    (hr : P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P) :
    (((P ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * rawPrincipalNormalizedCoefficient b r) *
      RawDyadic.amplitude w (A * H / ((c : ℝ) * P)) (B * K / ((c : ℝ) * P))
        (|(k : ℝ)| / K) εH εK (|(h : ℝ)| / H, (r : ℝ) / P) =
      (b r * ((ArithmeticFunction.moebius r : ℂ) *
        gaussSum (jacobiChar r) ZMod.stdAddChar / (r : ℂ) ^ 2)) *
        fourierTwo w (A * (h : ℝ) / ((c : ℝ) * (r : ℝ)))
          (B * (k : ℝ) / ((c : ℝ) * (r : ℝ))) *
        (RawDyadic.positiveProfile (|(h : ℝ)| / H) : ℂ) := by
  have hamp := raw_periodic_amplitude_normalization (c := c) (r := r)
    w A B εH εK H P K hH hP hK h k hh hk hr
  calc
    _ = rawPrincipalNormalizedCoefficient b r *
        ((((P ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
          RawDyadic.amplitude w (A * H / ((c : ℝ) * P)) (B * K / ((c : ℝ) * P))
            (|(k : ℝ)| / K) εH εK (|(h : ℝ)| / H, (r : ℝ) / P))) := by ring
    _ = rawPrincipalNormalizedCoefficient b r *
        ((((r : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
          fourierTwo w (A * (h : ℝ) / ((c : ℝ) * (r : ℝ)))
            (B * (k : ℝ) / ((c : ℝ) * (r : ℝ))) *
          (RawDyadic.positiveProfile (|(h : ℝ)| / H) : ℂ)) := by rw [hamp]
    _ = (rawPrincipalNormalizedCoefficient b r *
        (((r : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)) *
        fourierTwo w (A * (h : ℝ) / ((c : ℝ) * (r : ℝ)))
          (B * (k : ℝ) / ((c : ℝ) * (r : ℝ))) *
        (RawDyadic.positiveProfile (|(h : ℝ)| / H) : ℂ) := by ring
    _ = _ := by rw [raw_periodic_normalized_coefficient_radial b r (hP.trans hr.1)]

/-- The original periodic dyadic term equals its actual normalized
amplitude expression, with the reciprocal additive character and the
full coprimality mask. The outside k profile is present on both sides. -/
theorem raw_periodic_dyadic_term_eq_normalized
    (w : 𝓢(ℝ × ℝ, ℂ)) (b : ℕ → ℂ) (A B εH εK H P K : ℝ)
    {c r : ℕ} [NeZero c] [NeZero r] (hcr : c.Coprime r)
    (G : ZMod c → ZMod c → ℂ)
    (hH : 0 < H) (hP : 0 < P) (hK : 0 < K) (h k : ℤ) (hk0 : k ≠ 0)
    (hh : (h : ℝ) = εH * |(h : ℝ)|) (hk : (k : ℝ) = εK * |(k : ℝ)|)
    (hr : P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P) :
    let Q := c * k.natAbs ^ 2
    letI : NeZero Q :=
      ⟨(Nat.mul_pos (NeZero.pos c) (pow_pos (Int.natAbs_pos.mpr hk0) 2)).ne'⟩
    (RawDyadic.positiveProfile (|(k : ℝ)| / K) : ℂ) *
        (RawDyadic.positiveProfile (|(h : ℝ)| / H) : ℂ) *
        (b r * ((ArithmeticFunction.moebius r : ℂ) *
          gaussSum (jacobiChar r) ZMod.stdAddChar / (r : ℂ) ^ 2)) *
        (periodicCubicDual (r := r) G h k *
          fourierTwo w (A * (h : ℝ) / ((c : ℝ) * (r : ℝ)))
            (B * (k : ℝ) / ((c : ℝ) * (r : ℝ)))) =
      (RawDyadic.positiveProfile (|(k : ℝ)| / K) : ℂ) *
        (if r.Coprime Q then
          (((P ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * rawPrincipalNormalizedCoefficient b r) *
            (RawDyadic.amplitude w (A * H / ((c : ℝ) * P)) (B * K / ((c : ℝ) * P))
              (|(k : ℝ)| / K) εH εK (|(h : ℝ)| / H, (r : ℝ) / P) *
              (normalizedPeriodicFourier G
                  ((h : ZMod c) * (r : ZMod c)⁻¹) ((k : ZMod c) * (r : ZMod c)⁻¹) *
                ZMod.stdAddChar ((h : ZMod Q) ^ 3 * (r : ZMod Q)⁻¹) *
                rawPrincipalCubicPhase c h k r * rawPrincipalJacobiFactor c k r))
        else 0) := by
  let Q := c * k.natAbs ^ 2
  letI : NeZero Q :=
    ⟨(Nat.mul_pos (NeZero.pos c) (pow_pos (Int.natAbs_pos.mpr hk0) 2)).ne'⟩
  dsimp only
  have hnorm := raw_periodic_coefficient_amplitude_normalization (c := c) (r := r)
    w b A B εH εK H P K hH hP hK h k hh hk hr
  by_cases hrQ : r.Coprime Q
  · have hrQ' : r.Coprime (c * k.natAbs ^ 2) := hrQ
    have hrec : periodicCubicDual (r := r) G h k =
        normalizedPeriodicFourier G
            ((h : ZMod c) * (r : ZMod c)⁻¹) ((k : ZMod c) * (r : ZMod c)⁻¹) *
          rawPrincipalJacobiFactor c k r *
          ZMod.stdAddChar ((h : ZMod Q) ^ 3 * (r : ZMod Q)⁻¹) *
          rawPrincipalCubicPhase c h k r := by
      have hrec₀ := raw_periodic_cubic_dual_reciprocity hcr G h k hk0
      dsimp only at hrec₀
      rw [if_pos hrQ'] at hrec₀
      simpa only [rawPrincipalJacobiFactor_eq, rawPrincipalCubicPhase] using hrec₀
    rw [if_pos hrQ, hrec]
    calc
      _ = (RawDyadic.positiveProfile (|(k : ℝ)| / K) : ℂ) *
          ((b r * ((ArithmeticFunction.moebius r : ℂ) *
            gaussSum (jacobiChar r) ZMod.stdAddChar / (r : ℂ) ^ 2)) *
            fourierTwo w (A * (h : ℝ) / ((c : ℝ) * (r : ℝ)))
              (B * (k : ℝ) / ((c : ℝ) * (r : ℝ))) *
            (RawDyadic.positiveProfile (|(h : ℝ)| / H) : ℂ)) *
          (normalizedPeriodicFourier G
              ((h : ZMod c) * (r : ZMod c)⁻¹) ((k : ZMod c) * (r : ZMod c)⁻¹) *
            ZMod.stdAddChar ((h : ZMod Q) ^ 3 * (r : ZMod Q)⁻¹) *
            rawPrincipalCubicPhase c h k r * rawPrincipalJacobiFactor c k r) := by ring
      _ = (RawDyadic.positiveProfile (|(k : ℝ)| / K) : ℂ) *
          ((((P ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * rawPrincipalNormalizedCoefficient b r) *
            RawDyadic.amplitude w (A * H / ((c : ℝ) * P)) (B * K / ((c : ℝ) * P))
              (|(k : ℝ)| / K) εH εK (|(h : ℝ)| / H, (r : ℝ) / P)) *
          (normalizedPeriodicFourier G
              ((h : ZMod c) * (r : ZMod c)⁻¹) ((k : ZMod c) * (r : ZMod c)⁻¹) *
            ZMod.stdAddChar ((h : ZMod Q) ^ 3 * (r : ZMod Q)⁻¹) *
            rawPrincipalCubicPhase c h k r * rawPrincipalJacobiFactor c k r) := by rw [hnorm]
      _ = _ := by ring
  · rw [if_neg hrQ, raw_periodic_cubic_dual_zero_of_not_coprime hcr G h k hrQ]
    simp only [zero_mul, mul_zero]

#print axioms raw_periodic_frequencyMap_normalization
#print axioms raw_periodic_radial_power
#print axioms raw_periodic_radial_power_div_sqrt
#print axioms raw_periodic_amplitude_normalization
#print axioms raw_periodic_normalized_coefficient_radial
#print axioms raw_periodic_coefficient_amplitude_normalization
#print axioms raw_periodic_dyadic_term_eq_normalized

end EllipticFirstMoment
