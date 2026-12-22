import EllipticFirstMoment.RawGcdBranches
import EllipticFirstMoment.GaussCharacterExpansion
import EllipticFirstMoment.CRTFourier
import Mathlib.Data.ZMod.Units

set_option autoImplicit false

/-!
# The actual signed cubic character branch

The additive character is first reduced from Q to q=Q/d, with
d=gcd(h^3,Q). The exact gcd condition supplies the units d₀^3/d and
u=h/d₀; coprimality of r with Q supplies the remaining unit. The
positive additive exponent therefore gives conjugate characters at
d₀^3/d and u, and the direct character at r, with factor 1/φ(q).

The last theorem uses Q=c*|k|^2 and the actual gcd. Both h and r are
signed integers, and q=1 is allowed. No unit conditions on abstract
residues, character estimates, or moment bounds are caller inputs.

Development source outside batch 008; awaiting successful compilation.
-/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped BigOperators

/-- Signed integer coprimality has the same gcd as the natural magnitude. -/
theorem raw_int_isCoprime_of_natAbs {q : ℕ} {r : ℤ}
    (hr : r.natAbs.Coprime q) : IsCoprime r (q : ℤ) := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  simpa only [Int.gcd_def, Int.natAbs_natCast] using hr.gcd_eq_one

/-- Reduction of an inverse phase for a product modulus. No coprimality
between d and q is required. -/
theorem raw_stdAddChar_product_reduction (d q : ℕ) [NeZero d] [NeZero q]
    (t r : ℤ) (hr : r.natAbs.Coprime (d * q)) :
    ZMod.stdAddChar (((((d : ℤ) * t) : ℤ) : ZMod (d * q)) *
        (r : ZMod (d * q))⁻¹) =
      ZMod.stdAddChar ((t : ZMod q) * (r : ZMod q)⁻¹) := by
  have hrC : IsCoprime r ((d * q : ℕ) : ℤ) :=
    raw_int_isCoprime_of_natAbs hr
  have hinv : reduceRight ((r : ZMod (d * q))⁻¹) = (r : ZMod q)⁻¹ := by
    apply Eq.symm
    apply ZMod.inv_eq_of_mul_eq_one
    simpa only [map_mul, map_intCast, map_one] using
      congrArg (reduceRight (m := d) (n := q))
        (ZMod.intCast_mul_inv_eq_one hrC)
  have he := stdAddChar_reduceRight (m := d) (n := q)
    ((t : ZMod (d * q)) * (r : ZMod (d * q))⁻¹)
  rw [map_mul, map_intCast, hinv] at he
  simpa only [Int.cast_mul, Int.cast_natCast, mul_assoc] using he.symm

/-- Exact lowering of the original modulus when the numerator is
divisible by d. The integer quotient retains the sign of the numerator. -/
theorem raw_stdAddChar_divisor_reduction {Q d : ℕ}
    [NeZero Q] [NeZero (Q / d)] (hd : 0 < d) (hdQ : d ∣ Q)
    (n r : ℤ) (hdn : (d : ℤ) ∣ n) (hr : r.natAbs.Coprime Q) :
    ZMod.stdAddChar ((n : ZMod Q) * (r : ZMod Q)⁻¹) =
      ZMod.stdAddChar (((n / (d : ℤ) : ℤ) : ZMod (Q / d)) *
        (r : ZMod (Q / d))⁻¹) := by
  generalize hquot : Q / d = q at *
  letI : NeZero d := ⟨hd.ne'⟩
  have hprod : d * q = Q := by
    rw [← hquot]
    exact Nat.mul_div_cancel' hdQ
  subst Q
  have hn : (d : ℤ) * (n / (d : ℤ)) = n := by
    rw [mul_comm]
    exact Int.ediv_mul_cancel hdn
  have he := raw_stdAddChar_product_reduction d q (n / (d : ℤ)) r hr
  simpa only [hn] using he

/-- The signed cubic quotient is precisely (d₀³/d)u³. -/
theorem raw_int_cubic_quotient {Q d : ℕ} (hd : 0 < d) (h : ℤ)
    (hgcd : Int.gcd (h ^ 3) (Q : ℤ) = d) :
    h ^ 3 / (d : ℤ) =
      ((cubeDivisorRoot d ^ 3 / d : ℕ) : ℤ) *
        (h / (cubeDivisorRoot d : ℤ)) ^ 3 := by
  have hroot := cubeDivisorRoot_cube_dvd d hd
  have hc : (d : ℤ) * ((cubeDivisorRoot d ^ 3 / d : ℕ) : ℤ) =
      (cubeDivisorRoot d : ℤ) ^ 3 := by
    exact_mod_cast Nat.mul_div_cancel' hroot
  have hh := raw_int_gcd_branch_reconstruct hd h hgcd
  have hcube : h ^ 3 = (d : ℤ) *
      (((cubeDivisorRoot d ^ 3 / d : ℕ) : ℤ) *
        (h / (cubeDivisorRoot d : ℤ)) ^ 3) := by
    calc
      _ = ((cubeDivisorRoot d : ℤ) *
          (h / (cubeDivisorRoot d : ℤ))) ^ 3 := by rw [hh]
      _ = _ := by rw [mul_pow, ← hc, mul_assoc]
  rw [hcube]
  exact Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hd.ne')

/-- The reduced character expansion, with every unit obtained from
the original exact gcd and the coprimality of r with Q. -/
theorem raw_cubic_reduced_character_expansion {Q d : ℕ}
    [NeZero (Q / d)] (hd : 0 < d) (hdQ : d ∣ Q) (h r : ℤ)
    (hgcd : Int.gcd (h ^ 3) (Q : ℤ) = d) (hr : r.natAbs.Coprime Q) :
    ZMod.stdAddChar (((h ^ 3 / (d : ℤ) : ℤ) : ZMod (Q / d)) *
        (r : ZMod (Q / d))⁻¹) =
      ((Q / d).totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ (Q / d),
          gaussSum χ ZMod.stdAddChar *
            star (χ ((cubeDivisorRoot d ^ 3 / d : ℕ) : ZMod (Q / d))) *
            (star (χ ((h / (cubeDivisorRoot d : ℤ) : ℤ) : ZMod (Q / d)))) ^ 3 *
            χ (r : ZMod (Q / d)) := by
  obtain ⟨ht, hu⟩ := raw_int_gcd_branch_quotient_conditions hd hdQ h hgcd
  have huC : IsCoprime (h / (cubeDivisorRoot d : ℤ)) ((Q / d : ℕ) : ℤ) :=
    raw_int_isCoprime_of_natAbs hu
  have hrq : r.natAbs.Coprime (Q / d) :=
    hr.of_dvd_right (Nat.div_dvd_of_dvd hdQ)
  have hrC : IsCoprime r ((Q / d : ℕ) : ℤ) :=
    raw_int_isCoprime_of_natAbs hrq
  have he := gauss_character_expansion_cubic
    (ZMod.unitOfCoprime (cubeDivisorRoot d ^ 3 / d) ht)
    (ZMod.unitOfIsCoprime (h / (cubeDivisorRoot d : ℤ)) huC)
    (ZMod.unitOfIsCoprime r hrC)
  rw [raw_int_cubic_quotient hd h hgcd]
  simpa only [Units.val_mul, Units.val_pow_eq_pow_val, ← ZMod.inv_coe_unit,
    ZMod.coe_unitOfCoprime, ZMod.coe_unitOfIsCoprime,
    Int.cast_mul, Int.cast_natCast, Int.cast_pow] using he

/-- The complete original-modulus branch, including its necessary
lowering from e_Q to e_(Q/d). -/
theorem raw_cubic_character_expansion {Q d : ℕ}
    [NeZero Q] [NeZero (Q / d)] (hd : 0 < d) (hdQ : d ∣ Q) (h r : ℤ)
    (hgcd : Int.gcd (h ^ 3) (Q : ℤ) = d) (hr : r.natAbs.Coprime Q) :
    ZMod.stdAddChar ((h : ZMod Q) ^ 3 * (r : ZMod Q)⁻¹) =
      ((Q / d).totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ (Q / d),
          gaussSum χ ZMod.stdAddChar *
            star (χ ((cubeDivisorRoot d ^ 3 / d : ℕ) : ZMod (Q / d))) *
            (star (χ ((h / (cubeDivisorRoot d : ℤ) : ℤ) : ZMod (Q / d)))) ^ 3 *
            χ (r : ZMod (Q / d)) := by
  have hdn := Int.gcd_dvd_left (h ^ 3) (Q : ℤ)
  rw [hgcd] at hdn
  calc
    _ = ZMod.stdAddChar (((h ^ 3 / (d : ℤ) : ℤ) : ZMod (Q / d)) *
        (r : ZMod (Q / d))⁻¹) := by
      simpa only [Int.cast_pow] using
        raw_stdAddChar_divisor_reduction hd hdQ (h ^ 3) r hdn hr
    _ = _ := raw_cubic_reduced_character_expansion hd hdQ h r hgcd hr

/-- The true quotient modulus is positive, including the branch q=1. -/
theorem raw_cubic_gcd_quotient_pos {Q : ℕ} (hQ : 0 < Q) (h : ℤ) :
    0 < Q / Int.gcd (h ^ 3) (Q : ℤ) := by
  have hd : 0 < Int.gcd (h ^ 3) (Q : ℤ) := by
    simpa only [Int.gcd_def, Int.natAbs_natCast] using
      Nat.gcd_pos_of_pos_right (h ^ 3).natAbs hQ
  have hdQ : Int.gcd (h ^ 3) (Q : ℤ) ∣ Q := by
    simpa only [Int.gcd_def, Int.natAbs_natCast] using
      Nat.gcd_dvd_right (h ^ 3).natAbs Q
  exact Nat.div_pos (Nat.le_of_dvd hQ hdQ) hd

/-- The manuscript's raw:character-expansion for actual signed
frequencies. Its divisor and all three character arguments are computed
from c,k,h,r, rather than supplied as abstract units. -/
theorem raw_signed_cubic_character_expansion {c : ℕ} (hc : 0 < c)
    (h k r : ℤ) (hk : k ≠ 0)
    (hr : r.natAbs.Coprime (c * k.natAbs ^ 2)) :
    let Q := c * k.natAbs ^ 2
    let d := Int.gcd (h ^ 3) (Q : ℤ)
    letI : NeZero Q := ⟨(mul_pos hc (pow_pos (Int.natAbs_pos.mpr hk) 2)).ne'⟩
    letI : NeZero (Q / d) :=
      ⟨(raw_cubic_gcd_quotient_pos (mul_pos hc (pow_pos (Int.natAbs_pos.mpr hk) 2)) h).ne'⟩
    ZMod.stdAddChar ((h : ZMod Q) ^ 3 * (r : ZMod Q)⁻¹) =
      ((Q / d).totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ (Q / d),
          gaussSum χ ZMod.stdAddChar *
            star (χ ((cubeDivisorRoot d ^ 3 / d : ℕ) : ZMod (Q / d))) *
            (star (χ ((h / (cubeDivisorRoot d : ℤ) : ℤ) : ZMod (Q / d)))) ^ 3 *
            χ (r : ZMod (Q / d)) := by
  dsimp only
  have hQ : 0 < c * k.natAbs ^ 2 := mul_pos hc (pow_pos (Int.natAbs_pos.mpr hk) 2)
  letI : NeZero (c * k.natAbs ^ 2) := ⟨hQ.ne'⟩
  letI : NeZero (c * k.natAbs ^ 2 / Int.gcd (h ^ 3) ((c * k.natAbs ^ 2 : ℕ) : ℤ)) :=
    ⟨(raw_cubic_gcd_quotient_pos hQ h).ne'⟩
  have hd : 0 < Int.gcd (h ^ 3) ((c * k.natAbs ^ 2 : ℕ) : ℤ) := by
    simpa only [Int.gcd_def, Int.natAbs_natCast] using
      Nat.gcd_pos_of_pos_right (h ^ 3).natAbs hQ
  have hdQ : Int.gcd (h ^ 3) ((c * k.natAbs ^ 2 : ℕ) : ℤ) ∣ c * k.natAbs ^ 2 := by
    simpa only [Int.gcd_def, Int.natAbs_natCast] using
      Nat.gcd_dvd_right (h ^ 3).natAbs (c * k.natAbs ^ 2)
  exact raw_cubic_character_expansion hd hdQ h r rfl hr

#print axioms raw_int_isCoprime_of_natAbs
#print axioms raw_stdAddChar_product_reduction
#print axioms raw_stdAddChar_divisor_reduction
#print axioms raw_int_cubic_quotient
#print axioms raw_cubic_reduced_character_expansion
#print axioms raw_cubic_character_expansion
#print axioms raw_cubic_gcd_quotient_pos
#print axioms raw_signed_cubic_character_expansion

end EllipticFirstMoment
