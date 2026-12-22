import EllipticFirstMoment.LocalRecurrence
import EllipticFirstMoment.DeletedAFE
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# The local model identities underlying Euler deletion

The finite-field coefficients are concrete cubic character sums and their
Euler recurrence. At p dividing v, the scaled short equation is the cusp;
at p not dividing v, scaling by (v^4,v^6) is a square twist and preserves
every prime-power coefficient. The normalized coefficients below are the
ones used at p > 3. Identifying the primitive model with its actual local
L factor, and the small-prime interface, remain separate arithmetic steps.
-/

namespace EllipticFirstMoment

section FiniteField

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem cubicTrace_scale (a b : F) {u : F} (hu : u ≠ 0) :
    cubicTrace (u ^ 4 * a) (u ^ 6 * b) = cubicTrace a b := by
  have h4 : (u ^ 2) ^ 2 = u ^ 4 := by ring
  have h6 : (u ^ 2) ^ 3 = u ^ 6 := by ring
  simpa only [h4, h6, map_pow, quadraticChar_sq_one hu, one_mul] using
    cubicTrace_twist a b (pow_ne_zero 2 hu)

omit [Fintype F] in
theorem cubicGood_scale (a b : F) {u : F} (hu : u ≠ 0) :
    cubicGood (u ^ 4 * a) (u ^ 6 * b) = cubicGood a b := by
  have h4 : (u ^ 2) ^ 2 = u ^ 4 := by ring
  have h6 : (u ^ 2) ^ 3 = u ^ 6 := by ring
  simpa only [h4, h6] using cubicGood_twist a b (pow_ne_zero 2 hu)

theorem cubicLocalCoeff_scale (a b : F) {u : F} (hu : u ≠ 0) (n : ℕ) :
    cubicLocalCoeff (u ^ 4 * a) (u ^ 6 * b) n = cubicLocalCoeff a b n := by
  simp only [cubicLocalCoeff, cubicTrace_scale a b hu, cubicGood_scale a b hu]

end FiniteField

section PrimeModel

variable {p : ℕ} [Fact p.Prime]

/-- The analytic normalization of the concrete short-cubic local recurrence.
For p > 3 this is the formal prime-power coefficient of the manuscript. -/
noncomputable def primeCubicCoeff (p : ℕ) [Fact p.Prime] (a b : ℤ) (n : ℕ) : ℝ :=
  localCoeff ((cubicTrace (a : ZMod p) (b : ZMod p) : ℝ) / Real.sqrt p)
    (cubicGood (a : ZMod p) (b : ZMod p) : ℝ) n

theorem primeCubicCoeff_zero (a b : ℤ) : primeCubicCoeff p a b 0 = 1 := rfl

theorem primeCubicCoeff_one (a b : ℤ) :
    primeCubicCoeff p a b 1 =
      (cubicTrace (a : ZMod p) (b : ZMod p) : ℝ) / Real.sqrt p := rfl

theorem primeCubicCoeff_scale_of_not_dvd (a b : ℤ) {v : ℕ} (hv : ¬p ∣ v) (n : ℕ) :
    primeCubicCoeff p ((v : ℤ) ^ 4 * a) ((v : ℤ) ^ 6 * b) n =
      primeCubicCoeff p a b n := by
  have hv0 : (v : ZMod p) ≠ 0 := by
    intro h
    exact hv ((ZMod.natCast_eq_zero_iff v p).mp h)
  simp only [primeCubicCoeff, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    cubicTrace_scale _ _ hv0, cubicGood_scale _ _ hv0]

theorem primeCubicCoeff_scale_of_dvd (hp : p ≠ 2) (a b : ℤ) {v : ℕ}
    (hv : p ∣ v) (n : ℕ) :
    primeCubicCoeff p ((v : ℤ) ^ 4 * a) ((v : ℤ) ^ 6 * b) (n + 1) = 0 := by
  have hv0 : (v : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff v p).mpr hv
  have hchar : ringChar (ZMod p) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hp
  simp [primeCubicCoeff, hv0, cubicTrace_cusp hchar, cubicGood]

/-- Every local positive coefficient of the scaled model is either retained
or zero, according to the exact divisibility condition on v. -/
theorem primeCubicCoeff_scale (hp : p ≠ 2) (a b : ℤ) (v n : ℕ) :
    primeCubicCoeff p ((v : ℤ) ^ 4 * a) ((v : ℤ) ^ 6 * b) (n + 1) =
      if p ∣ v then 0 else primeCubicCoeff p a b (n + 1) := by
  split_ifs with hv
  · exact primeCubicCoeff_scale_of_dvd hp a b hv n
  · exact primeCubicCoeff_scale_of_not_dvd a b hv (n + 1)

end PrimeModel

section Normalization

/-- Scalar extension commutes with the explicit Euler recurrence. -/
theorem map_localCoeff {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a g : R) (n : ℕ) :
    f (localCoeff a g n) = localCoeff (f a) (f g) n := by
  have h : ∀ k, f (localCoeff a g k) = localCoeff (f a) (f g) k ∧
      f (localCoeff a g (k + 1)) = localCoeff (f a) (f g) (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      constructor
      · exact ih.2
      · rw [show k + 1 + 1 = k + 2 by omega, localCoeff_add_two,
          localCoeff_add_two, map_sub, map_mul, map_mul, ih.1, ih.2]
  exact (h n).1

/-- The analytic recurrence divides the integer coefficient by p^(n/2).
This checks that the normalization is on the prime-power exponent. -/
theorem primeCubicCoeff_eq_normalized {p : ℕ} [Fact p.Prime] (a b : ℤ) (n : ℕ) :
    primeCubicCoeff p a b n =
      (cubicLocalCoeff (a : ZMod p) (b : ZMod p) n : ℝ) / (Real.sqrt p) ^ n := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hsq : Real.sqrt p ^ 2 = (p : ℝ) := Real.sq_sqrt hp.le
  have hscale := localCoeff_scale (Real.sqrt p)⁻¹
    (cubicTrace (a : ZMod p) (b : ZMod p) : ℝ)
    ((p : ℝ) * (cubicGood (a : ZMod p) (b : ZMod p) : ℝ)) n
  have hg : (Real.sqrt p)⁻¹ ^ 2 *
      ((p : ℝ) * (cubicGood (a : ZMod p) (b : ZMod p) : ℝ)) =
        (cubicGood (a : ZMod p) (b : ZMod p) : ℝ) := by
    rw [inv_pow, hsq, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
  have hcast := map_localCoeff (Int.castRingHom ℝ)
    (cubicTrace (a : ZMod p) (b : ZMod p))
    (Fintype.card (ZMod p) * cubicGood (a : ZMod p) (b : ZMod p)) n
  simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast, ZMod.card] at hcast
  rw [hg] at hscale
  unfold primeCubicCoeff cubicLocalCoeff
  simp only [ZMod.card]
  rw [hcast]
  simpa only [div_eq_mul_inv, inv_pow, mul_comm] using hscale

end Normalization

section LocalDeletion

/-- Convolution of the actual degree-two reciprocal Euler polynomial with
its local recurrence cancels every positive coefficient. -/
theorem localDeletion_convolution (a : ℝ) (g : Bool) (n : ℕ) :
    (∑ j : Fin 3, if j.val ≤ n then
      EulerDeletion.localCoeff a g j * localCoeff a (if g then 1 else 0) (n - j.val)
      else 0) = if n = 0 then 1 else 0 := by
  rcases n with _ | n
  · simp [EulerDeletion.localCoeff]
  rcases n with _ | n
  · simp [Fin.sum_univ_three, EulerDeletion.localCoeff]
  have hn0 : 0 ≤ n + 1 + 1 := by omega
  have hn1 : 1 ≤ n + 1 + 1 := by omega
  have hn2 : 2 ≤ n + 1 + 1 := by omega
  simp only [Fin.sum_univ_three]
  norm_num [EulerDeletion.localCoeff, hn0, hn1, hn2, localCoeff]
  ring

/-- The boolean good-reduction indicator of the concrete cubic. -/
def primeCubicGood (p : ℕ) (a b : ℤ) : Bool :=
  decide (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2 ≠ 0)

theorem primeCubicGood_eq {p : ℕ} [Fact p.Prime] (a b : ℤ) :
    (cubicGood (a : ZMod p) (b : ZMod p) : ℝ) =
      if primeCubicGood p a b then 1 else 0 := by
  simp only [cubicGood, primeCubicGood]
  split_ifs <;> simp_all

/-- The concrete model coefficient is the recurrence canceled by its
explicit normalized reciprocal Euler polynomial. -/
theorem primeCubicCoeff_eq_localCoeff {p : ℕ} [Fact p.Prime] (a b : ℤ) (n : ℕ) :
    primeCubicCoeff p a b n =
      localCoeff (primeCubicCoeff p a b 1) (if primeCubicGood p a b then 1 else 0) n := by
  unfold primeCubicCoeff
  rw [localCoeff_one, primeCubicGood_eq]

theorem primeCubicCoeff_deletion_convolution {p : ℕ} [Fact p.Prime]
    (a b : ℤ) (n : ℕ) :
    (∑ j : Fin 3, if j.val ≤ n then
      EulerDeletion.localCoeff (primeCubicCoeff p a b 1) (primeCubicGood p a b) j *
        primeCubicCoeff p a b (n - j.val) else 0) =
      if n = 0 then 1 else 0 := by
  have h := localDeletion_convolution (primeCubicCoeff p a b 1) (primeCubicGood p a b) n
  convert h using 1
  apply Finset.sum_congr rfl
  intro j _
  rw [primeCubicCoeff_eq_localCoeff a b (n - j.val)]

/-- At a deleted prime, the coefficient of the scaled model is exactly the
local polynomial convolution; this is a coefficient identity, not merely
an equality of formal rational Euler factors. -/
theorem primeCubicCoeff_scaled_eq_local_convolution {p : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) (a b : ℤ) {v : ℕ} (hv : p ∣ v) (n : ℕ) :
    primeCubicCoeff p ((v : ℤ) ^ 4 * a) ((v : ℤ) ^ 6 * b) n =
      ∑ j : Fin 3, if j.val ≤ n then
        EulerDeletion.localCoeff (primeCubicCoeff p a b 1) (primeCubicGood p a b) j *
          primeCubicCoeff p a b (n - j.val) else 0 := by
  rw [primeCubicCoeff_deletion_convolution]
  cases n with
  | zero => simp [primeCubicCoeff_zero]
  | succ n => simp [primeCubicCoeff_scale_of_dvd hp a b hv n]

end LocalDeletion

#print axioms cubicTrace_scale
#print axioms cubicGood_scale
#print axioms cubicLocalCoeff_scale
#print axioms primeCubicCoeff_zero
#print axioms primeCubicCoeff_one
#print axioms primeCubicCoeff_scale_of_not_dvd
#print axioms primeCubicCoeff_scale_of_dvd
#print axioms primeCubicCoeff_scale
#print axioms map_localCoeff
#print axioms primeCubicCoeff_eq_normalized
#print axioms localDeletion_convolution
#print axioms primeCubicGood_eq
#print axioms primeCubicCoeff_eq_localCoeff
#print axioms primeCubicCoeff_deletion_convolution
#print axioms primeCubicCoeff_scaled_eq_local_convolution

end EllipticFirstMoment
