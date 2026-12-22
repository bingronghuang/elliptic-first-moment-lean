import EllipticFirstMoment.SmallPrimeNodePolynomial
import EllipticFirstMoment.SmallPrimeResidueModel
import EllipticFirstMoment.SingularCubicTrace
import EllipticFirstMoment.CubicPointCount

set_option autoImplicit false

/-! Exact finite reduction data for short equations in characteristic
different from 2 and 3. The nodal trace is proved from the double-root
parameter, and its sign is identified with the actual splitting polynomial.
No classification or trace estimate is assumed. Draft awaiting build. -/

namespace EllipticFirstMoment.HighPrime

open WeierstrassCurve SmallPrime
open scoped Classical

section FiniteField

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem shortResidue_c4 (a b : F) :
    (coefficientCurve ![0, 0, 0, a, b]).c₄ = -48 * a := by
  simp [coefficientCurve, c₄, b₂, b₄]
  ring

theorem shortResidue_discriminant (a b : F) :
    (coefficientCurve ![0, 0, 0, a, b]).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp [coefficientCurve, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
  ring

theorem shortResidue_nodeValue_parameter (t z : F) :
    nodeValue ![0, 0, 0, -3 * t ^ 2, 2 * t ^ 3] z =
      (2 ^ 4 * 3 ^ 2 : F) * t ^ 2 * (z ^ 2 - 3 * t) := by
  simp [nodeValue, coefficientCurve, c₄, b₂, b₄, b₆]
  ring

theorem shortResidue_node_splits_iff (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    {t : F} (ht : t ≠ 0) :
    (nodePolynomial ![0, 0, 0, -3 * t ^ 2, 2 * t ^ 3]).Splits ↔ IsSquare (3 * t) := by
  have hconst : (2 ^ 4 * 3 ^ 2 : F) * t ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 4 h2) (pow_ne_zero 2 h3)) (pow_ne_zero 2 ht)
  have hc : (coefficientCurve ![0, 0, 0, -3 * t ^ 2, 2 * t ^ 3]).c₄ ≠ 0 := by
    rw [shortResidue_c4]
    convert hconst using 1 <;> ring
  rw [nodePolynomial_splits_iff_exists _ hc]
  simp only [shortResidue_nodeValue_parameter, mul_eq_zero, hconst, false_or, sub_eq_zero]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, by simpa only [pow_two] using hz.symm⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, by simpa only [pow_two] using hz.symm⟩

/-- The sign of the singular cubic character sum agrees with split
versus nonsplit multiplicative reduction, for the same nodal polynomial
that appears in mathlib's reduction predicate. -/
theorem cubicTrace_nodal_eq_split (hF : ringChar F ≠ 2)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (a b : F)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 = 0) (ha : a ≠ 0) :
    cubicTrace a b = if (nodePolynomial ![0, 0, 0, a, b]).Splits then 1 else -1 := by
  classical
  obtain ⟨t, hat, hbt⟩ := (singular_short_iff h2 h3 a b).mp hΔ
  have ht : t ≠ 0 := by intro hz; simp [hz] at hat; exact ha hat
  rw [hat, hbt, cubicTrace_singular_parameter hF, shortResidue_node_splits_iff h2 h3 ht]
  by_cases hs : IsSquare (3 * t)
  · rw [if_pos hs]
    exact (quadraticChar_one_iff_isSquare (mul_ne_zero h3 ht)).mpr hs
  · rw [if_neg hs]
    exact quadraticChar_neg_one_iff_not_isSquare.mpr hs

theorem cubicTrace_additive_eq_zero (hF : ringChar F ≠ 2)
    (h3 : (3 : F) ≠ 0) (a b : F)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 = 0) (ha : a = 0) : cubicTrace a b = 0 := by
  subst a
  have h27 : (27 : F) ≠ 0 := by
    convert pow_ne_zero 3 h3 using 1 <;> ring
  have hb : b = 0 := by
    simpa only [zero_pow (by decide : (3 : ℕ) ≠ 0), mul_zero, zero_add,
      mul_eq_zero, h27, false_or, sq_eq_zero_iff] using hΔ
  subst b
  exact cubicTrace_cusp hF

end FiniteField

theorem finiteTrace_short_eq_cubicTrace {p : ℕ} [Fact p.Prime]
    (hF : ringChar (ZMod p) ≠ 2) (a b : ZMod p) :
    finiteTrace p ![0, 0, 0, a, b] = cubicTrace a b := by
  have hset : affineSolutions p ![0, 0, 0, a, b] = cubicAffineSolutions a b := by
    ext xy
    simp [affineSolutions, cubicAffineSolutions]
  have hc := cubicAffineSolutions_card hF a b
  rw [ZMod.card] at hc
  rw [finiteTrace, hset, hc]
  ring

theorem prime_residue_two_three_ne_zero {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    (2 : ZMod p) ≠ 0 ∧ (3 : ZMod p) ≠ 0 := by
  constructor
  · intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) hd
    omega
  · intro h
    have hd := (ZMod.natCast_eq_zero_iff 3 p).mp h
    have := Nat.le_of_dvd (by decide : 0 < (3 : ℕ)) hd
    omega

theorem finiteTrace_short_nodal {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    (a b : ZMod p) (hΔ : (coefficientCurve ![0, 0, 0, a, b]).Δ = 0)
    (hc : (coefficientCurve ![0, 0, 0, a, b]).c₄ ≠ 0) :
    finiteTrace p ![0, 0, 0, a, b] =
      if (nodePolynomial ![0, 0, 0, a, b]).Splits then 1 else -1 := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨h2, h3⟩ := prime_residue_two_three_ne_zero hp
  have h16 : (-16 : ZMod p) ≠ 0 := by
    convert neg_ne_zero.mpr (pow_ne_zero 4 h2) using 1 <;> ring
  have hd : 4 * a ^ 3 + 27 * b ^ 2 = 0 := by
    simpa only [shortResidue_discriminant, mul_eq_zero, h16, false_or] using hΔ
  have ha : a ≠ 0 := by
    rw [shortResidue_c4] at hc
    exact (mul_ne_zero_iff.mp hc).2
  rw [finiteTrace_short_eq_cubicTrace hF]
  exact cubicTrace_nodal_eq_split hF h2 h3 a b hd ha

theorem finiteTrace_short_additive {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    (a b : ZMod p) (hΔ : (coefficientCurve ![0, 0, 0, a, b]).Δ = 0)
    (hc : (coefficientCurve ![0, 0, 0, a, b]).c₄ = 0) :
    finiteTrace p ![0, 0, 0, a, b] = 0 := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨h2, h3⟩ := prime_residue_two_three_ne_zero hp
  have h16 : (-16 : ZMod p) ≠ 0 := by
    convert neg_ne_zero.mpr (pow_ne_zero 4 h2) using 1 <;> ring
  have h48 : (-48 : ZMod p) ≠ 0 := by
    convert neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 4 h2) h3) using 1 <;> ring
  have hd : 4 * a ^ 3 + 27 * b ^ 2 = 0 := by
    simpa only [shortResidue_discriminant, mul_eq_zero, h16, false_or] using hΔ
  have ha : a = 0 := by
    simpa only [shortResidue_c4, mul_eq_zero, h48, false_or] using hc
  rw [finiteTrace_short_eq_cubicTrace hF]
  exact cubicTrace_additive_eq_zero hF h3 a b hd ha

#print axioms shortResidue_c4
#print axioms shortResidue_discriminant
#print axioms shortResidue_nodeValue_parameter
#print axioms shortResidue_node_splits_iff
#print axioms cubicTrace_nodal_eq_split
#print axioms cubicTrace_additive_eq_zero
#print axioms finiteTrace_short_eq_cubicTrace
#print axioms prime_residue_two_three_ne_zero
#print axioms finiteTrace_short_nodal
#print axioms finiteTrace_short_additive

end EllipticFirstMoment.HighPrime
