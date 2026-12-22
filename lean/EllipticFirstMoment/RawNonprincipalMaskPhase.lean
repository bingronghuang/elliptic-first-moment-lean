import EllipticFirstMoment.RawPeriodicGcdReindex
import EllipticFirstMoment.RawPeriodicReciprocity
import EllipticFirstMoment.RawLiftedCubicCharacter
import EllipticFirstMoment.RawPrincipalDyadicBlock
import EllipticFirstMoment.RawSignedMellinPhase
import EllipticFirstMoment.YoungCubicAmplitude

set_option autoImplicit false

/-!
# The actual gcd masks and signed Mellin phase

Both masks are absorbed only after multiplication by the original
character coefficient and the actual lifted z character. Nonunit
constant residues annihilate the coefficient; nonunit z annihilates
the lifted character. The identity includes z=0 and quotient moduli one.

The signed positive variable h=epsilon D n has the original negative
cubic phase exactly when the Young denominator is -epsilon Q/D^3.
The actual normalized dyadic amplitude is retained in the final identity.
No estimate, support-completeness condition, or original-block equality
is introduced as an input.
-/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped SchwartzMap

theorem rawOriginalCharacterCoeff_zero_of_not_coprime_first
    {c q m : ℕ} [NeZero c] [NeZero q] [NeZero m]
    (G : ZMod c → ZMod c → ℂ) (d0 e a₀ : ℕ) (k : ℤ)
    (χ : DirichletCharacter ℂ q) (ξ : DirichletCharacter ℂ m)
    (ψ : DirichletCharacter ℂ c) (ha : ¬a₀.Coprime q) :
    rawOriginalCharacterCoeff G d0 e a₀ k χ ξ ψ = 0 := by
  have hzero : χ (a₀ : ZMod q) = 0 :=
    MulChar.map_nonunit χ
      (fun hu => ha ((ZMod.isUnit_iff_coprime a₀ q).mp hu))
  simp only [rawOriginalCharacterCoeff, hzero, star_zero, mul_zero, zero_mul]

theorem rawOriginalCharacterCoeff_zero_of_not_coprime_second
    {c q m : ℕ} [NeZero c] [NeZero q] [NeZero m]
    (G : ZMod c → ZMod c → ℂ) (d0 e a₀ : ℕ) (k : ℤ)
    (χ : DirichletCharacter ℂ q) (ξ : DirichletCharacter ℂ m)
    (ψ : DirichletCharacter ℂ c) (he : ¬e.Coprime q) :
    rawOriginalCharacterCoeff G d0 e a₀ k χ ξ ψ = 0 := by
  have hzero : χ (e : ZMod q) = 0 :=
    MulChar.map_nonunit χ
      (fun hu => he ((ZMod.isUnit_iff_coprime e q).mp hu))
  simp only [rawOriginalCharacterCoeff, hzero, star_zero,
    zero_pow (by decide : (3 : ℕ) ≠ 0), mul_zero, zero_mul]

/-- Absorb the original two masks into the whole coefficient times
character. No coprimality of a₀,e or z is an extra hypothesis. -/
theorem rawOriginalCharacterCoeff_lifted_two_gcd_mask
    {c Q d e : ℕ} [NeZero c] [NeZero (Q / d)]
    [NeZero ((c / c.gcd (cubeDivisorRoot d)) / e)]
    (hd : 0 < d) (hdQ : d ∣ Q) (he : 0 < e)
    (hep : e ∣ c / c.gcd (cubeDivisorRoot d))
    (G : ZMod c → ZMod c → ℂ) (k z : ℤ)
    (χ : DirichletCharacter ℂ (Q / d))
    (ξ : DirichletCharacter ℂ ((c / c.gcd (cubeDivisorRoot d)) / e))
    (ψ : DirichletCharacter ℂ c) :
    let q := Q / d
    let m := (c / c.gcd (cubeDivisorRoot d)) / e
    let ν := (changeLevel (Nat.dvd_lcm_left q m) χ)⁻¹ ^ 3 *
      changeLevel (Nat.dvd_lcm_right q m) ξ
    (if Int.gcd (((cubeDivisorRoot d : ℤ) * ((e : ℤ) * z)) ^ 3) (Q : ℤ) = d ∧
        Int.gcd (((cubeDivisorRoot d : ℤ) * ((e : ℤ) * z)) /
          (cubeDivisorRoot d : ℤ)) ((c / c.gcd (cubeDivisorRoot d) : ℕ) : ℤ) = e
      then rawOriginalCharacterCoeff G (cubeDivisorRoot d) e
        (cubeDivisorRoot d ^ 3 / d) k χ ξ ψ * ν (z : ZMod (q.lcm m))
      else 0) =
      rawOriginalCharacterCoeff G (cubeDivisorRoot d) e
        (cubeDivisorRoot d ^ 3 / d) k χ ξ ψ * ν (z : ZMod (q.lcm m)) := by
  dsimp only
  by_cases hmask :
      Int.gcd (((cubeDivisorRoot d : ℤ) * ((e : ℤ) * z)) ^ 3) (Q : ℤ) = d ∧
        Int.gcd (((cubeDivisorRoot d : ℤ) * ((e : ℤ) * z)) /
          (cubeDivisorRoot d : ℤ)) ((c / c.gcd (cubeDivisorRoot d) : ℕ) : ℤ) = e
  · rw [if_pos hmask]
  · rw [if_neg hmask]
    have hcop : ¬((cubeDivisorRoot d ^ 3 / d).Coprime (Q / d) ∧
        e.Coprime (Q / d) ∧
          z.natAbs.Coprime ((Q / d).lcm ((c / c.gcd (cubeDivisorRoot d)) / e))) :=
      fun h => hmask ((raw_int_two_gcd_branch_lcm_iff hd hdQ he hep z).mpr h)
    by_cases ha : (cubeDivisorRoot d ^ 3 / d).Coprime (Q / d)
    · by_cases heq : e.Coprime (Q / d)
      · have hz : ¬z.natAbs.Coprime
            ((Q / d).lcm ((c / c.gcd (cubeDivisorRoot d)) / e)) :=
          fun hz => hcop ⟨ha, heq, hz⟩
        rw [raw_lifted_cubic_character_zero_of_not_coprime χ ξ z hz, mul_zero]
      · rw [rawOriginalCharacterCoeff_zero_of_not_coprime_second
          G (cubeDivisorRoot d) e (cubeDivisorRoot d ^ 3 / d) k χ ξ ψ heq, zero_mul]
    · rw [rawOriginalCharacterCoeff_zero_of_not_coprime_first
        G (cubeDivisorRoot d) e (cubeDivisorRoot d ^ 3 / d) k χ ξ ψ ha, zero_mul]

/-- The left side uses the original two character factors; the right
side is the single character used by the Dirichlet L-function. -/
theorem rawOriginalCharacterCoeff_original_two_gcd_mask
    {c Q d e : ℕ} [NeZero c] [NeZero (Q / d)]
    [NeZero ((c / c.gcd (cubeDivisorRoot d)) / e)]
    (hd : 0 < d) (hdQ : d ∣ Q) (he : 0 < e)
    (hep : e ∣ c / c.gcd (cubeDivisorRoot d))
    (G : ZMod c → ZMod c → ℂ) (k z : ℤ)
    (χ : DirichletCharacter ℂ (Q / d))
    (ξ : DirichletCharacter ℂ ((c / c.gcd (cubeDivisorRoot d)) / e))
    (ψ : DirichletCharacter ℂ c) :
    let q := Q / d
    let m := (c / c.gcd (cubeDivisorRoot d)) / e
    (if Int.gcd (((cubeDivisorRoot d : ℤ) * ((e : ℤ) * z)) ^ 3) (Q : ℤ) = d ∧
        Int.gcd (((cubeDivisorRoot d : ℤ) * ((e : ℤ) * z)) /
          (cubeDivisorRoot d : ℤ)) ((c / c.gcd (cubeDivisorRoot d) : ℕ) : ℤ) = e
      then rawOriginalCharacterCoeff G (cubeDivisorRoot d) e
        (cubeDivisorRoot d ^ 3 / d) k χ ξ ψ *
          ((star (χ (z : ZMod q))) ^ 3 * ξ (z : ZMod m))
      else 0) =
      rawOriginalCharacterCoeff G (cubeDivisorRoot d) e
        (cubeDivisorRoot d ^ 3 / d) k χ ξ ψ *
          ((changeLevel (Nat.dvd_lcm_left q m) χ)⁻¹ ^ 3 *
            changeLevel (Nat.dvd_lcm_right q m) ξ) (z : ZMod (q.lcm m)) := by
  dsimp only
  rw [← raw_lifted_cubic_character_intCast χ ξ z]
  exact rawOriginalCharacterCoeff_lifted_two_gcd_mask hd hdQ he hep G k z χ ξ ψ

/-- The positive magnitude on either signed branch, including n=0. -/
theorem raw_signed_nat_frequency_abs (D n : ℕ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    |((ε * (D : ℤ) * (n : ℤ) : ℤ) : ℝ)| = (D : ℝ) * (n : ℝ) := by
  have hs : |(ε : ℝ)| = 1 := by
    rcases hε with rfl | rfl <;> norm_num
  simp only [Int.cast_mul, Int.cast_natCast, abs_mul, hs,
    abs_of_nonneg (Nat.cast_nonneg D : (0 : ℝ) ≤ (D : ℝ)),
    abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ)), one_mul]

theorem raw_signed_normalized_abs_coordinate (D n : ℕ) (H : ℝ)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    |((ε * (D : ℤ) * (n : ℤ) : ℤ) : ℝ)| / H =
      (n : ℝ) / (H / (D : ℝ)) := by
  rw [raw_signed_nat_frequency_abs D n hε, div_div_eq_mul_div]
  ring

/-- Exact equality with the negative original cubic phase. The zero r
case is an algebraic zero-denominator case and is covered separately. -/
theorem raw_signed_actual_cubic_phase {c D : ℕ} (hc : 0 < c) (hD : 0 < D)
    (k : ℤ) (hk : k ≠ 0) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (n r : ℕ) :
    rawPrincipalCubicPhase c (ε * (D : ℤ) * (n : ℤ)) k r =
      Complex.exp
        (((2 * Real.pi * ((n : ℝ) ^ 3 /
          ((r : ℝ) * (rawSignedPhaseDenominator (c * k.natAbs ^ 2) D ε : ℝ))) : ℝ) : ℂ) *
          Complex.I) := by
  by_cases hr : r = 0
  · subst r
    simp only [rawPrincipalCubicPhase, Nat.cast_zero, mul_zero, zero_mul, div_zero,
      Complex.ofReal_zero, Complex.exp_zero]
  · have hQ : 0 < c * k.natAbs ^ 2 :=
      Nat.mul_pos hc (pow_pos (Int.natAbs_pos.mpr hk) 2)
    unfold rawPrincipalCubicPhase
    apply congrArg Complex.exp
    apply congrArg (fun x : ℝ => (x : ℂ) * Complex.I)
    rw [rawSignedPhaseDenominator_phase hQ hD hε (n : ℝ) (r : ℝ)
      (Nat.cast_ne_zero.mpr hr)]
    simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow,
      raw_signed_natAbs_sq_cast, div_eq_mul_inv, mul_inv_rev]
    ring

/-- The actual signed dyadic amplitude and original phase equal the
positive-variable Young amplitude, with U=H/D and V=P exactly. -/
theorem raw_signed_actual_youngCubicAmplitude
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εK H P : ℝ)
    {c D : ℕ} (hc : 0 < c) (hD : 0 < D)
    (k : ℤ) (hk : k ≠ 0) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (n r : ℕ) :
    RawDyadic.amplitude w X Y κ (ε : ℝ) εK
        (|((ε * (D : ℤ) * (n : ℤ) : ℤ) : ℝ)| / H, (r : ℝ) / P) *
        rawPrincipalCubicPhase c (ε * (D : ℤ) * (n : ℤ)) k r =
      youngCubicAmplitude (RawDyadic.amplitude w X Y κ (ε : ℝ) εK)
        (H / (D : ℝ)) P (rawSignedPhaseDenominator (c * k.natAbs ^ 2) D ε)
          ((n : ℝ), (r : ℝ)) := by
  rw [raw_signed_normalized_abs_coordinate D n H hε,
    raw_signed_actual_cubic_phase hc hD k hk hε n r]
  unfold youngCubicAmplitude
  exact mul_comm _ _

#print axioms rawOriginalCharacterCoeff_zero_of_not_coprime_first
#print axioms rawOriginalCharacterCoeff_zero_of_not_coprime_second
#print axioms rawOriginalCharacterCoeff_lifted_two_gcd_mask
#print axioms rawOriginalCharacterCoeff_original_two_gcd_mask
#print axioms raw_signed_nat_frequency_abs
#print axioms raw_signed_normalized_abs_coordinate
#print axioms raw_signed_actual_cubic_phase
#print axioms raw_signed_actual_youngCubicAmplitude

end EllipticFirstMoment
