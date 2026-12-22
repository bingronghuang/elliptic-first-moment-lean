import EllipticFirstMoment.RawFourierLattice
import EllipticFirstMoment.RawPeriodicPoisson
import Mathlib.Topology.Algebra.InfiniteSum.Group

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# The actual periodic cubic multiplier on the Fourier lattice

The arithmetic multiplier is periodicCubicDual from the proved finite
transform. Its norm is at most one when the original periodic weight has
norm at most one. This supplies the boundedness needed by the Schwartz
lattice and dyadic rearrangement theorems without an additional arithmetic
estimate. All lattice and joint lattice/scale series below converge
absolutely before they are rearranged.

For r>1, the entire k=0 axis vanishes. The h=0 axis is retained exactly;
the complementary lattice is reconstructed by the actual smooth dyadic
partition. Only the final Poisson corollary uses StandardPoissonTwo, which
remains an explicit unproved input. No raw moment or axis-tail estimate
is assumed or claimed. New module awaiting root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators SchwartzMap

theorem standardAddChar_norm {q : ℕ} [NeZero q] (x : ZMod q) :
    ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact (ZMod.toCircle x).norm_coe

theorem jacobiChar_norm_le_one (r : ℕ) [NeZero r] (x : ZMod r) :
    ‖jacobiChar r x‖ ≤ 1 := by
  rcases jacobiChar_isQuadratic r x with h | h | h
  · rw [h, norm_zero]
    norm_num
  · rw [h, norm_one]
  · rw [h, norm_neg, norm_one]

/-- Pointwise boundedness follows from the already proved normalized
Parseval inequality, retaining both powers of the modulus. -/
theorem normalizedPeriodicFourier_norm_le_one {q : ℕ} [NeZero q]
    (G : ZMod q → ZMod q → ℂ) (hG : ∀ a b, ‖G a b‖ ≤ 1) (u v : ZMod q) :
    ‖normalizedPeriodicFourier G u v‖ ≤ 1 := by
  have hrow : ‖normalizedPeriodicFourier G u v‖ ^ 2 ≤
      ∑ b : ZMod q, ‖normalizedPeriodicFourier G u b‖ ^ 2 :=
    Finset.single_le_sum
      (f := fun b : ZMod q => ‖normalizedPeriodicFourier G u b‖ ^ 2)
      (fun b _ => sq_nonneg (‖normalizedPeriodicFourier G u b‖)) (Finset.mem_univ v)
  have hall : (∑ b : ZMod q, ‖normalizedPeriodicFourier G u b‖ ^ 2) ≤
      ∑ a : ZMod q, ∑ b : ZMod q, ‖normalizedPeriodicFourier G a b‖ ^ 2 :=
    Finset.single_le_sum
      (f := fun a : ZMod q => ∑ b : ZMod q, ‖normalizedPeriodicFourier G a b‖ ^ 2)
      (fun a _ => Finset.sum_nonneg
        (fun b _ => sq_nonneg (‖normalizedPeriodicFourier G a b‖))) (Finset.mem_univ u)
  have hsq := (hrow.trans hall).trans (normalizedPeriodicFourier_mass_le_one G hG)
  nlinarith [norm_nonneg (normalizedPeriodicFourier G u v)]

variable {c r : ℕ} [NeZero c] [NeZero r]

theorem periodicCubicDual_norm_le_one
    (G : ZMod c → ZMod c → ℂ) (hG : ∀ a b, ‖G a b‖ ≤ 1) (h k : ℤ) :
    ‖periodicCubicDual (r := r) G h k‖ ≤ 1 := by
  by_cases hk : IsUnit (k : ZMod r)
  · rw [periodicCubicDual, if_pos hk, norm_mul, norm_mul,
      standardAddChar_norm, mul_one]
    calc
      _ ≤ 1 * 1 := mul_le_mul
        (normalizedPeriodicFourier_norm_le_one G hG _ _)
        (jacobiChar_norm_le_one r _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · simp only [periodicCubicDual, if_neg hk, norm_zero]
    norm_num

/-- The r=1 case must not be discarded: zero is a unit in ZMod 1. -/
theorem periodicCubicDual_zero_second (hr : 1 < r)
    (G : ZMod c → ZMod c → ℂ) (h : ℤ) :
    periodicCubicDual (r := r) G h 0 = 0 := by
  have hk : ¬ IsUnit (0 : ZMod r) := by
    intro hu
    have hcop : Nat.Coprime 0 r := (ZMod.isUnit_iff_coprime 0 r).mp
      (by simpa only [Nat.cast_zero] using hu)
    have hrone : r = 1 := by simpa using hcop
    omega
  simp only [periodicCubicDual, Int.cast_zero, if_neg hk]

theorem periodicCubicDual_zero_first (G : ZMod c → ZMod c → ℂ) (k : ℤ) :
    periodicCubicDual (r := r) G 0 k =
      if IsUnit (k : ZMod r) then
        normalizedPeriodicFourier G 0 ((r : ZMod c)⁻¹ * (k : ZMod c)) *
          jacobiChar r ((c : ZMod r) * (k : ZMod r))
      else 0 := by
  simp [periodicCubicDual]

/-- The actual dual lattice summand, with the original two Fourier scales. -/
noncomputable def periodicCubicFourierTerm (G : ZMod c → ZMod c → ℂ)
    (w : 𝓢(ℝ × ℝ, ℂ)) (A B : ℝ) (z : ℤ × ℤ) : ℂ :=
  periodicCubicDual (r := r) G z.1 z.2 *
    fourierTwo w (A * (z.1 : ℝ) / (c * r)) (B * (z.2 : ℝ) / (c * r))

theorem periodicCubicFourierTerm_norm_summable
    (G : ZMod c → ZMod c → ℂ) (hG : ∀ a b, ‖G a b‖ ≤ 1)
    (w : 𝓢(ℝ × ℝ, ℂ)) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    Summable (fun z : ℤ × ℤ => ‖periodicCubicFourierTerm (r := r) G w A B z‖) := by
  have hcr : (0 : ℝ) < (c : ℝ) * (r : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (NeZero.pos c)) (Nat.cast_pos.mpr (NeZero.pos r))
  simpa only [periodicCubicFourierTerm, div_mul_eq_mul_div] using
    weighted_scaled_fourierTwo_lattice_norm_summable w
      (A / (c * r)) (B / (c * r)) (div_pos hA hcr) (div_pos hB hcr)
        (fun z : ℤ × ℤ => periodicCubicDual (r := r) G z.1 z.2)
        (fun z => periodicCubicDual_norm_le_one (r := r) G hG z.1 z.2)

theorem periodicCubicFourierTerm_summable
    (G : ZMod c → ZMod c → ℂ) (hG : ∀ a b, ‖G a b‖ ≤ 1)
    (w : 𝓢(ℝ × ℝ, ℂ)) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    Summable (periodicCubicFourierTerm (r := r) G w A B) :=
  (periodicCubicFourierTerm_norm_summable (r := r) G hG w hA hB).of_norm

theorem periodicCubicFourierTerm_zero_second (hr : 1 < r)
    (G : ZMod c → ZMod c → ℂ) (w : 𝓢(ℝ × ℝ, ℂ)) (A B : ℝ) (h : ℤ) :
    periodicCubicFourierTerm (r := r) G w A B (h, 0) = 0 := by
  simp only [periodicCubicFourierTerm, periodicCubicDual_zero_second hr, zero_mul]

theorem periodicCubicFourierTerm_zero_first (G : ZMod c → ZMod c → ℂ)
    (w : 𝓢(ℝ × ℝ, ℂ)) (A B : ℝ) (k : ℤ) :
    periodicCubicFourierTerm (r := r) G w A B (0, k) =
      (if IsUnit (k : ZMod r) then
        normalizedPeriodicFourier G 0 ((r : ZMod c)⁻¹ * (k : ZMod c)) *
          jacobiChar r ((c : ZMod r) * (k : ZMod r))
      else 0) * fourierTwo w 0 (B * (k : ℝ) / (c * r)) := by
  simp only [periodicCubicFourierTerm, periodicCubicDual_zero_first,
    Int.cast_zero, mul_zero, zero_div]

namespace RawDyadic

theorem blockPiece_mul_offAxes_eq (p : ℕ × ℕ) (a : ℤ × ℤ → ℂ) (z : ℤ × ℤ) :
    (blockPiece p (z.1 : ℝ) (z.2 : ℝ) : ℂ) * offAxes a z =
      (blockPiece p (z.1 : ℝ) (z.2 : ℝ) : ℂ) * a z := by
  have hp0 (n : ℕ) : piece n 0 = 0 :=
    piece_zero_of_abs_le (by simpa only [abs_zero] using (length_pos n).le)
  by_cases hz : z.1 = 0 ∨ z.2 = 0
  · rw [offAxes, if_pos hz, mul_zero]
    rcases hz with hh | hk
    · simp only [hh, Int.cast_zero, blockPiece, hp0, zero_mul,
        Complex.ofReal_zero]
    · simp only [hk, Int.cast_zero, blockPiece, hp0, mul_zero,
        Complex.ofReal_zero, zero_mul]
  · rw [offAxes, if_neg hz]

/-- Absolute summability permits separation of the surviving axis.
The hypothesis on the other axis is a pointwise equality, instantiated
below by the actual unit condition in periodicCubicDual. -/
theorem tsum_eq_zero_first_add_offAxes {a : ℤ × ℤ → ℂ}
    (ha : Summable (fun z => ‖a z‖)) (hzero : ∀ h : ℤ, a (h, 0) = 0) :
    (∑' z : ℤ × ℤ, a z) =
      (∑' k : ℤ, a (0, k)) + ∑' z : ℤ × ℤ, offAxes a z := by
  have hs : Summable a := ha.of_norm
  have ho : Summable (offAxes a) := (offAxes_norm_summable ha).of_norm
  have heq : (∑' z : ℤ × ℤ, offAxes a z) =
      ∑' h : ℤ, if h = 0 then 0 else ∑' k : ℤ, a (h, k) := by
    rw [ho.tsum_prod]
    apply tsum_congr
    intro h
    by_cases hh : h = 0
    · simp [offAxes, hh]
    · rw [if_neg hh]
      apply tsum_congr
      intro k
      by_cases hk : k = 0
      · simp [offAxes, hh, hk, hzero]
      · simp [offAxes, hh, hk]
  calc
    _ = ∑' h : ℤ, ∑' k : ℤ, a (h, k) := hs.tsum_prod
    _ = (∑' k : ℤ, a (0, k)) +
        ∑' h : ℤ, if h = 0 then 0 else ∑' k : ℤ, a (h, k) :=
      hs.prod.tsum_eq_add_tsum_ite 0
    _ = _ := by rw [← heq]

end RawDyadic

theorem periodicCubicFourierTerm_axis_norm_summable
    (G : ZMod c → ZMod c → ℂ) (hG : ∀ a b, ‖G a b‖ ≤ 1)
    (w : 𝓢(ℝ × ℝ, ℂ)) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    Summable (fun k : ℤ => ‖periodicCubicFourierTerm (r := r) G w A B (0, k)‖) :=
  (periodicCubicFourierTerm_norm_summable (r := r) G hG w hA hB).prod_factor 0

theorem periodicCubicFourierTerm_joint_blocks_norm_summable
    (G : ZMod c → ZMod c → ℂ) (hG : ∀ a b, ‖G a b‖ ≤ 1)
    (w : 𝓢(ℝ × ℝ, ℂ)) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    Summable (fun q : (ℤ × ℤ) × (ℕ × ℕ) =>
      ‖(RawDyadic.blockPiece q.2 (q.1.1 : ℝ) (q.1.2 : ℝ) : ℂ) *
        periodicCubicFourierTerm (r := r) G w A B q.1‖) := by
  simpa only [RawDyadic.blockPiece_mul_offAxes_eq] using
    RawDyadic.joint_blockPiece_norm_summable
      (periodicCubicFourierTerm_norm_summable (r := r) G hG w hA hB)

theorem periodicCubicFourierTerm_block_sums_norm_summable
    (G : ZMod c → ZMod c → ℂ) (hG : ∀ a b, ‖G a b‖ ≤ 1)
    (w : 𝓢(ℝ × ℝ, ℂ)) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    Summable (fun p : ℕ × ℕ => ‖∑' z : ℤ × ℤ,
      (RawDyadic.blockPiece p (z.1 : ℝ) (z.2 : ℝ) : ℂ) *
        periodicCubicFourierTerm (r := r) G w A B z‖) := by
  simpa only [RawDyadic.blockPiece_mul_offAxes_eq] using
    RawDyadic.block_sums_norm_summable
      (periodicCubicFourierTerm_norm_summable (r := r) G hG w hA hB)

/-- The whole actual Fourier lattice equals its surviving zero-frequency
axis plus the absolutely convergent sum of nonzero dyadic blocks. -/
theorem periodicCubicFourierTerm_tsum_eq_axis_add_blocks (hr : 1 < r)
    (G : ZMod c → ZMod c → ℂ) (hG : ∀ a b, ‖G a b‖ ≤ 1)
    (w : 𝓢(ℝ × ℝ, ℂ)) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (∑' z : ℤ × ℤ, periodicCubicFourierTerm (r := r) G w A B z) =
      (∑' k : ℤ, periodicCubicFourierTerm (r := r) G w A B (0, k)) +
        ∑' p : ℕ × ℕ, ∑' z : ℤ × ℤ,
          (RawDyadic.blockPiece p (z.1 : ℝ) (z.2 : ℝ) : ℂ) *
            periodicCubicFourierTerm (r := r) G w A B z := by
  have hs := periodicCubicFourierTerm_norm_summable (r := r) G hG w hA hB
  rw [RawDyadic.tsum_eq_zero_first_add_offAxes hs
    (periodicCubicFourierTerm_zero_second hr G w A B)]
  rw [RawDyadic.tsum_offAxes_eq_tsum_blocks hs]
  simp only [RawDyadic.blockPiece_mul_offAxes_eq]

/-- The original primal cubic series converges without a Poisson premise.
This uses finiteness of its actual residue weight and Schwartz decay. -/
theorem raw_cubic_weight_summable_without_poisson
    (G : ZMod c → ZMod c → ℂ) (w : 𝓢(ℝ × ℝ, ℂ))
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    Summable (fun n : ℤ × ℤ => G (n.1 : ZMod c) (n.2 : ZMod c) *
      jacobiCubicCoefficient r (n.1 : ZMod r) (n.2 : ZMod r) *
        w ((n.1 : ℝ) / A, (n.2 : ℝ) / B)) := by
  have hw : Summable (fun n : ℤ × ℤ => w ((n.1 : ℝ) / A, (n.2 : ℝ) / B)) := by
    simpa only [div_eq_inv_mul] using
      (scaled_schwartz_two_lattice_norm_summable w A⁻¹ B⁻¹
        (inv_pos.mpr hA) (inv_pos.mpr hB)).of_norm
  exact finite_weight_summable
    (fun z : (ZMod c × ZMod c) × (ZMod r × ZMod r) =>
      G z.1.1 z.1.2 * jacobiCubicCoefficient r z.2.1 z.2.2)
    (fun n : ℤ × ℤ => (((n.1 : ZMod c), (n.2 : ZMod c)),
      ((n.1 : ZMod r), (n.2 : ZMod r)))) _ hw

/-- Poisson is the sole unproved premise of this exact assembled formula.
No estimate for the nonzero blocks or the surviving axis is included. -/
theorem raw_periodic_poisson_axis_add_blocks (poisson : StandardPoissonTwo)
    (hc : c.Coprime r) (hr : Squarefree r) (h6 : r.Coprime 6) (hr1 : 1 < r)
    (G : ZMod c → ZMod c → ℂ) (hG : ∀ a b, ‖G a b‖ ≤ 1)
    (w : 𝓢(ℝ × ℝ, ℂ)) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    (∑' n : ℤ × ℤ, G (n.1 : ZMod c) (n.2 : ZMod c) *
      jacobiCubicCoefficient r (n.1 : ZMod r) (n.2 : ZMod r) *
        w ((n.1 : ℝ) / A, (n.2 : ℝ) / B)) / ((A * B : ℝ) : ℂ) /
          (Real.sqrt r : ℂ) =
      ((ArithmeticFunction.moebius r : ℂ) * gaussSum (jacobiChar r) ZMod.stdAddChar /
        (r : ℂ) ^ 2) *
        ((∑' k : ℤ, periodicCubicFourierTerm (r := r) G w A B (0, k)) +
          ∑' p : ℕ × ℕ, ∑' z : ℤ × ℤ,
            (RawDyadic.blockPiece p (z.1 : ℝ) (z.2 : ℝ) : ℂ) *
              periodicCubicFourierTerm (r := r) G w A B z) := by
  rw [raw_periodic_poisson poisson hc hr h6 G w A B hA hB]
  change _ * (∑' z : ℤ × ℤ, periodicCubicFourierTerm (r := r) G w A B z) = _
  rw [periodicCubicFourierTerm_tsum_eq_axis_add_blocks hr1 G hG w hA hB]

#print axioms standardAddChar_norm
#print axioms jacobiChar_norm_le_one
#print axioms normalizedPeriodicFourier_norm_le_one
#print axioms periodicCubicDual_norm_le_one
#print axioms periodicCubicDual_zero_second
#print axioms periodicCubicDual_zero_first
#print axioms periodicCubicFourierTerm
#print axioms periodicCubicFourierTerm_norm_summable
#print axioms periodicCubicFourierTerm_summable
#print axioms periodicCubicFourierTerm_zero_second
#print axioms periodicCubicFourierTerm_zero_first
#print axioms RawDyadic.blockPiece_mul_offAxes_eq
#print axioms RawDyadic.tsum_eq_zero_first_add_offAxes
#print axioms periodicCubicFourierTerm_axis_norm_summable
#print axioms periodicCubicFourierTerm_joint_blocks_norm_summable
#print axioms periodicCubicFourierTerm_block_sums_norm_summable
#print axioms periodicCubicFourierTerm_tsum_eq_axis_add_blocks
#print axioms raw_cubic_weight_summable_without_poisson
#print axioms raw_periodic_poisson_axis_add_blocks

end EllipticFirstMoment
