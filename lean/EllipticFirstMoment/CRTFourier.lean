import EllipticFirstMoment.PrimeFourier
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Chinese-remainder decomposition of finite Fourier sums

All residue maps are genuine ring maps, and the additive characters are the
standard complex exponentials. This is the finite factorization needed to
attach an arbitrary coprime periodic weight to the arithmetic coefficients.
-/

namespace EllipticFirstMoment

open scoped BigOperators

section CRT

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- Reduction to the first factor of a product modulus. -/
def reduceLeft : ZMod (m * n) →+* ZMod m :=
  ZMod.castHom (Nat.dvd_mul_right m n) (ZMod m)

/-- Reduction to the second factor of a product modulus. -/
def reduceRight : ZMod (m * n) →+* ZMod n :=
  ZMod.castHom (Nat.dvd_mul_left n m) (ZMod n)

theorem stdAddChar_reduceLeft (x : ZMod (m * n)) :
    ZMod.stdAddChar (reduceLeft x : ZMod m) =
      ZMod.stdAddChar ((n : ZMod (m * n)) * x) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hi (j : ℤ) : ZMod.stdAddChar (j : ZMod m) =
      ZMod.stdAddChar ((n : ZMod (m * n)) * (j : ZMod (m * n))) := by
    rw [show (n : ZMod (m * n)) * (j : ZMod (m * n)) =
      ((n : ℤ) * j : ℤ) by push_cast; rfl]
    rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    field_simp
  have hx : x = ((x.val : ℤ) : ZMod (m * n)) := by simp
  rw [hx, map_intCast]
  exact hi x.val

theorem stdAddChar_reduceRight (x : ZMod (m * n)) :
    ZMod.stdAddChar (reduceRight x : ZMod n) =
      ZMod.stdAddChar ((m : ZMod (m * n)) * x) := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hi (j : ℤ) : ZMod.stdAddChar (j : ZMod n) =
      ZMod.stdAddChar ((m : ZMod (m * n)) * (j : ZMod (m * n))) := by
    rw [show (m : ZMod (m * n)) * (j : ZMod (m * n)) =
      ((m : ℤ) * j : ℤ) by push_cast; rfl]
    rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    field_simp
  have hx : x = ((x.val : ℤ) : ZMod (m * n)) := by simp
  rw [hx, map_intCast]
  exact hi x.val

theorem chineseRemainder_fst (hc : m.Coprime n) (x : ZMod (m * n)) :
    (ZMod.chineseRemainder hc x).1 = reduceLeft x := by
  have hx : x = ((x.val : ℤ) : ZMod (m * n)) := by simp
  rw [hx, map_intCast, map_intCast]
  rfl

theorem chineseRemainder_snd (hc : m.Coprime n) (x : ZMod (m * n)) :
    (ZMod.chineseRemainder hc x).2 = reduceRight x := by
  have hx : x = ((x.val : ℤ) : ZMod (m * n)) := by simp
  rw [hx, map_intCast, map_intCast]
  rfl

/-- The exact CRT splitting of the standard additive character. -/
theorem stdAddChar_crt (hc : m.Coprime n) (x : ZMod (m * n)) :
    ZMod.stdAddChar x =
      ZMod.stdAddChar ((n : ZMod m)⁻¹ * reduceLeft x) *
        ZMod.stdAddChar ((m : ZMod n)⁻¹ * reduceRight x) := by
  let u : ZMod m := (n : ZMod m)⁻¹
  let v : ZMod n := (m : ZMod n)⁻¹
  let U : ZMod (m * n) := u.val
  let V : ZMod (m * n) := v.val
  have hu : (n : ZMod m) * u = 1 :=
    ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime n m).mpr hc.symm)
  have hv : (m : ZMod n) * v = 1 :=
    ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime m n).mpr hc)
  have hid : (n : ZMod (m * n)) * U + (m : ZMod (m * n)) * V = 1 := by
    apply (ZMod.chineseRemainder hc).injective
    apply Prod.ext
    · rw [chineseRemainder_fst, chineseRemainder_fst]
      simpa only [map_add, map_mul, map_natCast, map_one, U, V,
        ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val] using hu
    · rw [chineseRemainder_snd, chineseRemainder_snd]
      simpa only [map_add, map_mul, map_natCast, map_one, U, V,
        ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val] using hv
  calc
    _ = ZMod.stdAddChar (((n : ZMod (m * n)) * U + (m : ZMod (m * n)) * V) * x) := by
      rw [hid, one_mul]
    _ = ZMod.stdAddChar ((n : ZMod (m * n)) * (U * x)) *
        ZMod.stdAddChar ((m : ZMod (m * n)) * (V * x)) := by
      rw [add_mul, AddChar.map_add_eq_mul, mul_assoc, mul_assoc]
    _ = ZMod.stdAddChar (reduceLeft (U * x) : ZMod m) *
        ZMod.stdAddChar (reduceRight (V * x) : ZMod n) := by
      rw [stdAddChar_reduceLeft, stdAddChar_reduceRight]
    _ = _ := by
      simp only [map_mul, U, V, map_natCast, ZMod.natCast_zmod_val, u, v]

@[simp] theorem reduceLeft_chineseRemainder_symm (hc : m.Coprime n)
    (a : ZMod m) (b : ZMod n) :
    reduceLeft ((ZMod.chineseRemainder hc).symm (a, b)) = a := by
  rw [← chineseRemainder_fst hc, RingEquiv.apply_symm_apply]

@[simp] theorem reduceRight_chineseRemainder_symm (hc : m.Coprime n)
    (a : ZMod m) (b : ZMod n) :
    reduceRight ((ZMod.chineseRemainder hc).symm (a, b)) = b := by
  rw [← chineseRemainder_snd hc, RingEquiv.apply_symm_apply]

/-- Exact CRT reindexing, valid for every complex function on the full modulus. -/
theorem sum_chineseRemainder (hc : m.Coprime n) (f : ZMod (m * n) → ℂ) :
    (∑ x : ZMod (m * n), f x) =
      ∑ a : ZMod m, ∑ b : ZMod n, f ((ZMod.chineseRemainder hc).symm (a, b)) := by
  calc
    _ = ∑ z : ZMod m × ZMod n, f ((ZMod.chineseRemainder hc).symm z) :=
      (Equiv.sum_comp (ZMod.chineseRemainder hc).symm.toEquiv f).symm
    _ = _ := Fintype.sum_prod_type _

/-- The additional periodic factor and the arithmetic coefficient separate
exactly, with both inverse-modulus frequencies retained. No periodicity or
Fourier identity is assumed: `G` and `f` are functions on actual residue rings. -/
theorem periodic_fourier_crt (hc : m.Coprime n)
    (G : ZMod m → ZMod m → ℂ) (f : ZMod n → ZMod n → ℂ) (h k : ℤ) :
    (∑ a : ZMod (m * n), ∑ b : ZMod (m * n),
      G (reduceLeft a) (reduceLeft b) * f (reduceRight a) (reduceRight b) *
        ZMod.stdAddChar ((h : ZMod (m * n)) * a + (k : ZMod (m * n)) * b)) =
      (∑ a : ZMod m, ∑ b : ZMod m,
        G a b * ZMod.stdAddChar ((n : ZMod m)⁻¹ * ((h : ZMod m) * a + (k : ZMod m) * b))) *
      (∑ a : ZMod n, ∑ b : ZMod n,
        f a b * ZMod.stdAddChar ((m : ZMod n)⁻¹ * ((h : ZMod n) * a + (k : ZMod n) * b))) := by
  simp_rw [sum_chineseRemainder hc]
  simp only [stdAddChar_crt hc, map_add, map_mul, map_intCast,
    reduceLeft_chineseRemainder_symm, reduceRight_chineseRemainder_symm]
  let A (a b : ZMod m) := G a b *
    ZMod.stdAddChar ((n : ZMod m)⁻¹ * ((h : ZMod m) * a + (k : ZMod m) * b))
  let B (a b : ZMod n) := f a b *
    ZMod.stdAddChar ((m : ZMod n)⁻¹ * ((h : ZMod n) * a + (k : ZMod n) * b))
  calc
    _ = ∑ a : ZMod m, ∑ c : ZMod n, ∑ b : ZMod m, ∑ d : ZMod n,
        A a b * B c d := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro d _
      dsimp [A, B]
      ring
    _ = ∑ a : ZMod m, ∑ b : ZMod m, ∑ c : ZMod n, ∑ d : ZMod n,
        A a b * B c d := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      simp only [Finset.mul_sum]
      rfl

end CRT

#print axioms stdAddChar_reduceLeft
#print axioms stdAddChar_reduceRight
#print axioms stdAddChar_crt
#print axioms sum_chineseRemainder
#print axioms periodic_fourier_crt

end EllipticFirstMoment
