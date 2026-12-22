import EllipticFirstMoment.RawPeriodicAmplitudeNormalization
import EllipticFirstMoment.RawPrincipalProjection

set_option autoImplicit false

/-!
# The actual periodic finite block splits into principal and nonprincipal parts

The complement uses the same actual χ,ξ,ψ summand and the literal principal
predicate at lcm(q,m). The original character expansion is instantiated at
the gcd values computed from signed h, retaining character values at every
argument. No unit-character values or Jacobi factors are discarded.

The final finite identity starts with a concrete periodicCubicDual summand,
its original μτ/r² weight, actual Fourier factor and both dyadic profiles.
It uses the proved normalization and projection identities, not an abstract
original-block parameter or a supplied decomposition equality. Frequencies
with k=0 are excluded by a stated support hypothesis, not silently removed
from the original summand. This source awaits root-controlled compilation.
-/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped BigOperators Classical SchwartzMap

/-- The literal complement of the principal projection in the original
χ,ξ,ψ order. All coefficient and variable factors are unchanged. -/
noncomputable def rawNonprincipalProjectedBranchTerm
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εH εK H P : ℝ)
    {c Q : ℕ} [NeZero c] [NeZero Q]
    (G : ZMod c → ZMod c → ℂ) (k : ℤ) (g : Q.divisors)
    (e : (c / c.gcd (cubeDivisorRoot g.val)).divisors)
    (h : ℤ) (r : ℕ) (b : ℕ → ℂ) : ℂ := by
  let q := Q / g.val
  let p := c / c.gcd (cubeDivisorRoot g.val)
  let m := p / e.val
  letI : NeZero q := ⟨(divisorQuotient_pos g).ne'⟩
  letI : NeZero p := ⟨(raw_periodic_reduced_period_pos c (cubeDivisorRoot g.val)).ne'⟩
  letI : NeZero m := ⟨(divisorQuotient_pos e).ne'⟩
  exact ∑ χ : DirichletCharacter ℂ q, ∑ ξ : DirichletCharacter ℂ m,
    ∑ ψ : DirichletCharacter ℂ c,
      if (changeLevel (Nat.dvd_lcm_left q m) χ)⁻¹ ^ 3 *
        changeLevel (Nat.dvd_lcm_right q m) ξ = 1 then 0 else
        rawOriginalCharacterCoeff G (cubeDivisorRoot g.val) e.val
          (cubeDivisorRoot g.val ^ 3 / g.val) k χ ξ ψ *
          (((P ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
            (rawPrincipalNormalizedCoefficient b r *
              (RawDyadic.amplitude w X Y κ εH εK (|(h : ℝ)| / H, (r : ℝ) / P) *
                rawPrincipalOscillation χ ξ ψ g.val e.val h k r)))

/-- Principal predicate and its exact complement partition the actual
finite character sum, including nonunit character arguments. -/
theorem raw_periodic_character_branch_split
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εH εK H P : ℝ)
    {c Q : ℕ} [NeZero c] [NeZero Q]
    (G : ZMod c → ZMod c → ℂ) (k : ℤ) (g : Q.divisors)
    (e : (c / c.gcd (cubeDivisorRoot g.val)).divisors)
    (h : ℤ) (r : ℕ) (b : ℕ → ℂ) :
    let q := Q / g.val
    let p := c / c.gcd (cubeDivisorRoot g.val)
    let m := p / e.val
    letI : NeZero q := ⟨(divisorQuotient_pos g).ne'⟩
    letI : NeZero p := ⟨(raw_periodic_reduced_period_pos c (cubeDivisorRoot g.val)).ne'⟩
    letI : NeZero m := ⟨(divisorQuotient_pos e).ne'⟩
    rawPrincipalProjectedBranchTerm w X Y κ εH εK H P G k g e h r b +
        rawNonprincipalProjectedBranchTerm w X Y κ εH εK H P G k g e h r b =
      ∑ χ : DirichletCharacter ℂ q, ∑ ξ : DirichletCharacter ℂ m,
        ∑ ψ : DirichletCharacter ℂ c,
          rawOriginalCharacterCoeff G (cubeDivisorRoot g.val) e.val
            (cubeDivisorRoot g.val ^ 3 / g.val) k χ ξ ψ *
            (((P ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
              (rawPrincipalNormalizedCoefficient b r *
                (RawDyadic.amplitude w X Y κ εH εK (|(h : ℝ)| / H, (r : ℝ) / P) *
                  rawPrincipalOscillation χ ξ ψ g.val e.val h k r))) := by
  unfold rawPrincipalProjectedBranchTerm rawNonprincipalProjectedBranchTerm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro χ _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ξ _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ψ _
  split_ifs <;> simp only [zero_add, add_zero]

/-- The nonprincipal pointwise term computes the same two actual gcds
as the principal term and retains the same r,Q coprimality mask. -/
noncomputable def rawNonprincipalPointwiseTerm
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εH εK H P : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ)
    (h k : ℤ) (r : ℕ) (b : ℕ → ℂ) : ℂ :=
  if hk : k = 0 then 0 else by
    letI : NeZero k.natAbs := ⟨(Int.natAbs_pos.mpr hk).ne'⟩
    let g := rawPrincipalGcdIndex (c * k.natAbs ^ 2) h
    let e := rawPrincipalPeriodicIndex c g.val h
    exact if r.Coprime (c * k.natAbs ^ 2) then
      rawNonprincipalProjectedBranchTerm w X Y κ εH εK H P G k g e h r b else 0

noncomputable def rawNonprincipalPointwiseBlock
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y εH εK H P K : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ)
    (S T : Finset ℤ) (R : Finset ℕ) (b : ℕ → ℂ) : ℂ :=
  ∑ k ∈ T, (RawDyadic.positiveProfile (|(k : ℝ)| / K) : ℂ) *
    ∑ h ∈ S, ∑ r ∈ R,
      rawNonprincipalPointwiseTerm w X Y (|(k : ℝ)| / K) εH εK H P G h k r b

/-- Instantiate the actual original expansion at g(h),e(h), then keep
the common amplitude, Gauss normalization, phase and Jacobi factor. -/
theorem raw_periodic_actual_character_projection_sum
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εH εK H P : ℝ)
    {c r : ℕ} [NeZero c] [NeZero r]
    (G : ZMod c → ZMod c → ℂ) (hG : ∀ x y, ‖G x y‖ ≤ 1)
    (h k : ℤ) (hk0 : k ≠ 0) (hrQ : r.Coprime (c * k.natAbs ^ 2)) (b : ℕ → ℂ) :
    let Q := c * k.natAbs ^ 2
    letI : NeZero Q :=
      ⟨(Nat.mul_pos (NeZero.pos c) (pow_pos (Int.natAbs_pos.mpr hk0) 2)).ne'⟩
    let g := rawPrincipalGcdIndex Q h
    let e := rawPrincipalPeriodicIndex c g.val h
    rawPrincipalProjectedBranchTerm w X Y κ εH εK H P G k g e h r b +
        rawNonprincipalProjectedBranchTerm w X Y κ εH εK H P G k g e h r b =
      (((P ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * rawPrincipalNormalizedCoefficient b r) *
        (RawDyadic.amplitude w X Y κ εH εK (|(h : ℝ)| / H, (r : ℝ) / P) *
          (normalizedPeriodicFourier G
              ((h : ZMod c) * (r : ZMod c)⁻¹) ((k : ZMod c) * (r : ZMod c)⁻¹) *
            ZMod.stdAddChar ((h : ZMod Q) ^ 3 * (r : ZMod Q)⁻¹) *
            rawPrincipalCubicPhase c h k r * rawPrincipalJacobiFactor c k r)) := by
  dsimp only
  let Q := c * k.natAbs ^ 2
  letI : NeZero Q :=
    ⟨(Nat.mul_pos (NeZero.pos c) (pow_pos (Int.natAbs_pos.mpr hk0) 2)).ne'⟩
  let g := rawPrincipalGcdIndex Q h
  let e := rawPrincipalPeriodicIndex c g.val h
  let q := Q / g.val
  let p := c / c.gcd (cubeDivisorRoot g.val)
  let m := p / e.val
  letI : NeZero q := ⟨(divisorQuotient_pos g).ne'⟩
  letI : NeZero p := ⟨(raw_periodic_reduced_period_pos c (cubeDivisorRoot g.val)).ne'⟩
  letI : NeZero m := ⟨(divisorQuotient_pos e).ne'⟩
  have hchar :
      ZMod.stdAddChar ((h : ZMod Q) ^ 3 * (r : ZMod Q)⁻¹) *
          normalizedPeriodicFourier G
            ((h : ZMod c) * (r : ZMod c)⁻¹) ((k : ZMod c) * (r : ZMod c)⁻¹) =
        ∑ χ : DirichletCharacter ℂ q, ∑ ξ : DirichletCharacter ℂ m,
          ∑ ψ : DirichletCharacter ℂ c,
            rawOriginalCharacterCoeff G (cubeDivisorRoot g.val) e.val
              (cubeDivisorRoot g.val ^ 3 / g.val) k χ ξ ψ *
              ((star (χ (((h / (cubeDivisorRoot g.val : ℤ)) / (e.val : ℤ) : ℤ) : ZMod q))) ^ 3 *
                ξ (((h / (cubeDivisorRoot g.val : ℤ)) / (e.val : ℤ) : ℤ) : ZMod m)) *
              (χ (r : ZMod q) * ψ (r : ZMod c)) := by
    simpa only [Q, q, p, m, g, e, rawPrincipalGcdIndex, rawPrincipalPeriodicIndex,
      Int.cast_natCast] using!
      (raw_original_character_expansion G hG h k (r : ℤ) hk0
        (by simpa only [Int.natAbs_natCast] using hrQ)).2.1
  rw [raw_periodic_character_branch_split]
  calc
    _ = ((((P ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * rawPrincipalNormalizedCoefficient b r *
        RawDyadic.amplitude w X Y κ εH εK (|(h : ℝ)| / H, (r : ℝ) / P) *
        rawPrincipalCubicPhase c h k r * rawPrincipalJacobiFactor c k r) *
        (∑ χ : DirichletCharacter ℂ q, ∑ ξ : DirichletCharacter ℂ m,
          ∑ ψ : DirichletCharacter ℂ c,
            rawOriginalCharacterCoeff G (cubeDivisorRoot g.val) e.val
              (cubeDivisorRoot g.val ^ 3 / g.val) k χ ξ ψ *
              ((star (χ (((h / (cubeDivisorRoot g.val : ℤ)) / (e.val : ℤ) : ℤ) : ZMod q))) ^ 3 *
                ξ (((h / (cubeDivisorRoot g.val : ℤ)) / (e.val : ℤ) : ℤ) : ZMod m)) *
              (χ (r : ZMod q) * ψ (r : ZMod c)))) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ _
      apply Finset.sum_congr rfl
      intro ξ _
      apply Finset.sum_congr rfl
      intro ψ _
      rw [rawPrincipalOscillation_original_quotient]
      ring
    _ = _ := by rw [← hchar]; ring

/-- The two pointwise projections sum to the actual reciprocal Fourier
term with its complete r,Q mask. No coprimality value is discarded. -/
theorem raw_periodic_pointwise_character_split
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εH εK H P : ℝ)
    {c r : ℕ} [NeZero c] [NeZero r]
    (G : ZMod c → ZMod c → ℂ) (hG : ∀ x y, ‖G x y‖ ≤ 1)
    (h k : ℤ) (hk0 : k ≠ 0) (b : ℕ → ℂ) :
    let Q := c * k.natAbs ^ 2
    letI : NeZero Q :=
      ⟨(Nat.mul_pos (NeZero.pos c) (pow_pos (Int.natAbs_pos.mpr hk0) 2)).ne'⟩
    rawPrincipalPointwiseTerm w X Y κ εH εK H P G h k r b +
        rawNonprincipalPointwiseTerm w X Y κ εH εK H P G h k r b =
      if r.Coprime Q then
        (((P ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * rawPrincipalNormalizedCoefficient b r) *
          (RawDyadic.amplitude w X Y κ εH εK (|(h : ℝ)| / H, (r : ℝ) / P) *
            (normalizedPeriodicFourier G
                ((h : ZMod c) * (r : ZMod c)⁻¹) ((k : ZMod c) * (r : ZMod c)⁻¹) *
              ZMod.stdAddChar ((h : ZMod Q) ^ 3 * (r : ZMod Q)⁻¹) *
              rawPrincipalCubicPhase c h k r * rawPrincipalJacobiFactor c k r))
      else 0 := by
  dsimp only
  let Q := c * k.natAbs ^ 2
  letI : NeZero k.natAbs := ⟨(Int.natAbs_pos.mpr hk0).ne'⟩
  letI : NeZero Q :=
    ⟨(Nat.mul_pos (NeZero.pos c) (pow_pos (Int.natAbs_pos.mpr hk0) 2)).ne'⟩
  simp only [rawPrincipalPointwiseTerm, rawNonprincipalPointwiseTerm, dif_neg hk0]
  by_cases hrQ : r.Coprime (c * k.natAbs ^ 2)
  · simp only [if_pos hrQ]
    exact raw_periodic_actual_character_projection_sum w X Y κ εH εK H P
      G hG h k hk0 hrQ b
  · simp only [if_neg hrQ, zero_add]

/-- The concrete original periodic dyadic summand, extended by zero
only at r=0. Its k=0 term is not removed by this definition. -/
noncomputable def rawPeriodicOriginalDyadicTerm
    (w : 𝓢(ℝ × ℝ, ℂ)) (A B H K : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ)
    (h k : ℤ) (r : ℕ) (b : ℕ → ℂ) : ℂ :=
  if hr : r = 0 then 0 else by
    letI : NeZero r := ⟨hr⟩
    exact (RawDyadic.positiveProfile (|(k : ℝ)| / K) : ℂ) *
      (RawDyadic.positiveProfile (|(h : ℝ)| / H) : ℂ) *
      (b r * ((ArithmeticFunction.moebius r : ℂ) *
        gaussSum (jacobiChar r) ZMod.stdAddChar / (r : ℂ) ^ 2)) *
      (periodicCubicDual (r := r) G h k *
        fourierTwo w (A * (h : ℝ) / ((c : ℝ) * (r : ℝ)))
          (B * (k : ℝ) / ((c : ℝ) * (r : ℝ))))

noncomputable def rawPeriodicOriginalDyadicBlock
    (w : 𝓢(ℝ × ℝ, ℂ)) (A B H K : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ)
    (S T : Finset ℤ) (R : Finset ℕ) (b : ℕ → ℂ) : ℂ :=
  ∑ k ∈ T, ∑ h ∈ S, ∑ r ∈ R,
    rawPeriodicOriginalDyadicTerm w A B H K G h k r b

/-- The concrete original summand is the sum of the actual two
pointwise projections, with the outside k profile unchanged. -/
theorem raw_periodic_original_dyadic_term_split
    (w : 𝓢(ℝ × ℝ, ℂ)) (b : ℕ → ℂ) (A B εH εK H P K : ℝ)
    {c r : ℕ} [NeZero c] [NeZero r] (hcr : c.Coprime r)
    (G : ZMod c → ZMod c → ℂ) (hG : ∀ x y, ‖G x y‖ ≤ 1)
    (hH : 0 < H) (hP : 0 < P) (hK : 0 < K) (h k : ℤ) (hk0 : k ≠ 0)
    (hh : (h : ℝ) = εH * |(h : ℝ)|) (hk : (k : ℝ) = εK * |(k : ℝ)|)
    (hr : P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P) :
    rawPeriodicOriginalDyadicTerm w A B H K G h k r b =
      (RawDyadic.positiveProfile (|(k : ℝ)| / K) : ℂ) *
        (rawPrincipalPointwiseTerm w (A * H / ((c : ℝ) * P))
          (B * K / ((c : ℝ) * P)) (|(k : ℝ)| / K) εH εK H P G h k r b +
        rawNonprincipalPointwiseTerm w (A * H / ((c : ℝ) * P))
          (B * K / ((c : ℝ) * P)) (|(k : ℝ)| / K) εH εK H P G h k r b) := by
  rw [rawPeriodicOriginalDyadicTerm, dif_neg (NeZero.ne r)]
  rw [raw_periodic_dyadic_term_eq_normalized w b A B εH εK H P K
    hcr G hH hP hK h k hk0 hh hk hr]
  rw [raw_periodic_pointwise_character_split w (A * H / ((c : ℝ) * P))
    (B * K / ((c : ℝ) * P)) (|(k : ℝ)| / K) εH εK H P G hG h k hk0 b]

/-- The original finite h,k,r block equals the existing expanded
principal block plus the explicitly defined nonprincipal block. -/
theorem rawPeriodicOriginalDyadicBlock_eq_principal_add_nonprincipal
    (w : 𝓢(ℝ × ℝ, ℂ)) (b : ℕ → ℂ) (A B εH εK H P K : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ) (hG : ∀ x y, ‖G x y‖ ≤ 1)
    (hH : 0 < H) (hP : 0 < P) (hK : 0 < K)
    (S T : Finset ℤ) (R : Finset ℕ)
    (hS : ∀ h ∈ S, (h : ℝ) = εH * |(h : ℝ)|)
    (hT : ∀ k ∈ T, k ≠ 0 ∧ (k : ℝ) = εK * |(k : ℝ)|)
    (hR : ∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ c.Coprime r) :
    rawPeriodicOriginalDyadicBlock w A B H K G S T R b =
      rawPrincipalDyadicBlock w (A * H / ((c : ℝ) * P))
          (B * K / ((c : ℝ) * P)) εH εK H P K G S T R b +
        rawNonprincipalPointwiseBlock w (A * H / ((c : ℝ) * P))
          (B * K / ((c : ℝ) * P)) εH εK H P K G S T R b := by
  rw [← rawPrincipalPointwiseBlock_eq_expanded]
  unfold rawPeriodicOriginalDyadicBlock rawPrincipalPointwiseBlock rawNonprincipalPointwiseBlock
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hkT
  calc
    _ = ∑ h ∈ S, ∑ r ∈ R,
        (RawDyadic.positiveProfile (|(k : ℝ)| / K) : ℂ) *
          (rawPrincipalPointwiseTerm w (A * H / ((c : ℝ) * P))
            (B * K / ((c : ℝ) * P)) (|(k : ℝ)| / K) εH εK H P G h k r b +
          rawNonprincipalPointwiseTerm w (A * H / ((c : ℝ) * P))
            (B * K / ((c : ℝ) * P)) (|(k : ℝ)| / K) εH εK H P G h k r b) := by
      apply Finset.sum_congr rfl
      intro h hhS
      apply Finset.sum_congr rfl
      intro r hrR
      have hrpos : 0 < r := Nat.cast_pos.mp (hP.trans (hR r hrR).1)
      letI : NeZero r := ⟨hrpos.ne'⟩
      exact raw_periodic_original_dyadic_term_split w b A B εH εK H P K
        (hR r hrR).2.2 G hG hH hP hK h k (hT k hkT).1
        (hS h hhS) (hT k hkT).2 ⟨(hR r hrR).1, (hR r hrR).2.1⟩
    _ = _ := by simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]

#print axioms rawNonprincipalProjectedBranchTerm
#print axioms raw_periodic_character_branch_split
#print axioms rawNonprincipalPointwiseTerm
#print axioms rawNonprincipalPointwiseBlock
#print axioms raw_periodic_actual_character_projection_sum
#print axioms raw_periodic_pointwise_character_split
#print axioms rawPeriodicOriginalDyadicTerm
#print axioms rawPeriodicOriginalDyadicBlock
#print axioms raw_periodic_original_dyadic_term_split
#print axioms rawPeriodicOriginalDyadicBlock_eq_principal_add_nonprincipal

end EllipticFirstMoment
