import EllipticFirstMoment.CRTFourier
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# The Jacobi character and its CRT factors

The character is constructed from mathlib's actual `jacobiSym`. This is the
arithmetic character required for the squarefree-modulus Fourier calculation.
-/

namespace EllipticFirstMoment

open scoped BigOperators

variable (r : ℕ) [NeZero r]

def jacobiResidue (x : ZMod r) : ℂ := (jacobiSym (x.val : ℤ) r : ℂ)

@[simp] theorem jacobiResidue_intCast (j : ℤ) :
    jacobiResidue r (j : ZMod r) = (jacobiSym j r : ℂ) := by
  simp only [jacobiResidue, ZMod.val_intCast, ← jacobiSym.mod_left]

theorem jacobiResidue_mul (x y : ZMod r) :
    jacobiResidue r (x * y) = jacobiResidue r x * jacobiResidue r y := by
  have hx : x = ((x.val : ℤ) : ZMod r) := by simp
  have hy : y = ((y.val : ℤ) : ZMod r) := by simp
  rw [hx, hy, ← Int.cast_mul, jacobiResidue_intCast, jacobiResidue_intCast,
    jacobiResidue_intCast, jacobiSym.mul_left, Int.cast_mul]

theorem jacobiResidue_nonunit (x : ZMod r) (hx : ¬ IsUnit x) :
    jacobiResidue r x = 0 := by
  have hcop : ¬ Nat.Coprime x.val r := by
    intro h
    apply hx
    simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime x.val r).mpr h
  have hg : (x.val : ℤ).gcd (r : ℤ) ≠ 1 := by
    simpa only [Int.gcd_natCast_natCast, Nat.coprime_iff_gcd_eq_one] using hcop
  have hz := (jacobiSym.eq_zero_iff_not_coprime (a := (x.val : ℤ)) (b := r)).mpr hg
  simp only [jacobiResidue, hz, Int.cast_zero]

/-- The actual Jacobi symbol, regarded as a complex-valued multiplicative character. -/
def jacobiChar : MulChar (ZMod r) ℂ where
  toFun := jacobiResidue r
  map_one' := by simpa using jacobiResidue_intCast r (1 : ℤ)
  map_mul' := jacobiResidue_mul r
  map_nonunit' := jacobiResidue_nonunit r

@[simp] theorem jacobiChar_apply (x : ZMod r) :
    jacobiChar r x = jacobiResidue r x := rfl

@[simp] theorem jacobiChar_intCast (j : ℤ) :
    jacobiChar r (j : ZMod r) = (jacobiSym j r : ℂ) :=
  jacobiResidue_intCast r j

theorem jacobiChar_isQuadratic : (jacobiChar r).IsQuadratic := by
  intro x
  rcases jacobiSym.trichotomy (x.val : ℤ) r with h | h | h
  · exact Or.inl (by simp only [jacobiChar_apply, jacobiResidue, h, Int.cast_zero])
  · exact Or.inr (Or.inl (by simp only [jacobiChar_apply, jacobiResidue, h, Int.cast_one]))
  · exact Or.inr (Or.inr (by simp only [jacobiChar_apply, jacobiResidue, h,
      Int.cast_neg, Int.cast_one]))

theorem jacobiChar_prime (p : ℕ) [Fact p.Prime] :
    jacobiChar p = complexQuadraticChar (ZMod p) := by
  apply MulChar.ext'
  intro x
  have hx : x = ((x.val : ℤ) : ZMod p) := by simp
  rw [hx, jacobiChar_intCast, ← jacobiSym.legendreSym.to_jacobiSym]
  rfl

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- Pointwise factorization of the genuine Jacobi character under CRT. -/
theorem jacobiChar_crt (x : ZMod (m * n)) :
    jacobiChar (m * n) x = jacobiChar m (reduceLeft x) * jacobiChar n (reduceRight x) := by
  have hx : x = ((x.val : ℤ) : ZMod (m * n)) := by simp
  rw [hx]
  simp only [map_intCast, jacobiChar_intCast, jacobiSym.mul_right, Int.cast_mul]

/-- CRT factorization of the actual Jacobi Gauss sum, retaining the two
unit shifts of the standard additive characters. -/
theorem jacobi_gaussSum_crt (hc : m.Coprime n) :
    gaussSum (jacobiChar (m * n)) ZMod.stdAddChar =
      gaussSum (jacobiChar m) (ZMod.stdAddChar.mulShift (n : ZMod m)⁻¹) *
        gaussSum (jacobiChar n) (ZMod.stdAddChar.mulShift (m : ZMod n)⁻¹) := by
  unfold gaussSum
  rw [sum_chineseRemainder hc]
  simp only [jacobiChar_crt, stdAddChar_crt hc,
    reduceLeft_chineseRemainder_symm, reduceRight_chineseRemainder_symm,
    AddChar.mulShift_apply]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

#print axioms jacobiChar
#print axioms jacobiChar_isQuadratic
#print axioms jacobiChar_prime
#print axioms jacobiChar_crt
#print axioms jacobi_gaussSum_crt

end EllipticFirstMoment
