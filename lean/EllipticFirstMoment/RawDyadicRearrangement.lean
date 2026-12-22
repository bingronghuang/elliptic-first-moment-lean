import EllipticFirstMoment.RawDyadicPartition
import EllipticFirstMoment.SchwartzLatticeSummability

set_option autoImplicit false

/-!
# Legitimate rearrangement of the nonzero lattice into dyadic blocks

The dyadic pieces are the actual nonnegative smooth partition already
constructed in RawDyadicPartition. Absolute summability of the original
lattice series implies absolute summability of the joint lattice-and-scale
series, because each nonzero lattice point has total partition mass one.
The equality of the two iterated sums therefore follows from a genuine
summable family. The final corollaries apply to actual Schwartz functions
and to fourierTwo, without a summability assumption for either one.

This draft awaits root-controlled compilation.
-/

namespace EllipticFirstMoment.RawDyadic

open scoped SchwartzMap

/-- Extend the sum over two nonzero coordinates by zero on the axes. -/
noncomputable def offAxes (a : ℤ × ℤ → ℂ) (z : ℤ × ℤ) : ℂ :=
  if z.1 = 0 ∨ z.2 = 0 then 0 else a z

theorem offAxes_norm_le (a : ℤ × ℤ → ℂ) (z : ℤ × ℤ) :
    ‖offAxes a z‖ ≤ ‖a z‖ := by
  by_cases hz : z.1 = 0 ∨ z.2 = 0 <;> simp [offAxes, hz]

theorem offAxes_norm_summable {a : ℤ × ℤ → ℂ}
    (ha : Summable (fun z => ‖a z‖)) :
    Summable (fun z => ‖offAxes a z‖) := by
  apply ha.of_norm_bounded
  intro z
  simpa only [norm_norm] using offAxes_norm_le a z

theorem hasSum_offAxes_blockPiece (a : ℤ × ℤ → ℂ) (z : ℤ × ℤ) :
    HasSum (fun p : ℕ × ℕ =>
      (blockPiece p (z.1 : ℝ) (z.2 : ℝ) : ℂ) * offAxes a z) (offAxes a z) := by
  by_cases hz : z.1 = 0 ∨ z.2 = 0
  · simp [offAxes, hz]
  · exact hasSum_weighted_blockPiece_int (fun h => hz (Or.inl h))
      (fun h => hz (Or.inr h)) (offAxes a z)

/-- The equality of total absolute mass at each point uses nonnegativity,
not only the partition's pointwise reconstruction identity. -/
theorem hasSum_norm_offAxes_blockPiece (a : ℤ × ℤ → ℂ) (z : ℤ × ℤ) :
    HasSum (fun p : ℕ × ℕ =>
      ‖(blockPiece p (z.1 : ℝ) (z.2 : ℝ) : ℂ) * offAxes a z‖) ‖offAxes a z‖ := by
  by_cases hz : z.1 = 0 ∨ z.2 = 0
  · simp [offAxes, hz]
  · have hs := (hasSum_blockPiece_int (fun h => hz (Or.inl h))
      (fun h => hz (Or.inr h))).mul_right ‖offAxes a z‖
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (blockPiece_nonneg _ _ _), one_mul] using hs

theorem joint_blockPiece_norm_summable {a : ℤ × ℤ → ℂ}
    (ha : Summable (fun z => ‖a z‖)) :
    Summable (fun q : (ℤ × ℤ) × (ℕ × ℕ) =>
      ‖(blockPiece q.2 (q.1.1 : ℝ) (q.1.2 : ℝ) : ℂ) * offAxes a q.1‖) := by
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
  constructor
  · intro z
    exact (hasSum_norm_offAxes_blockPiece a z).summable
  · have heq : (fun z : ℤ × ℤ => ∑' p : ℕ × ℕ,
        ‖(blockPiece p (z.1 : ℝ) (z.2 : ℝ) : ℂ) * offAxes a z‖) =
        fun z => ‖offAxes a z‖ := by
      funext z
      exact (hasSum_norm_offAxes_blockPiece a z).tsum_eq
    rw [heq]
    exact offAxes_norm_summable ha

theorem joint_blockPiece_summable {a : ℤ × ℤ → ℂ}
    (ha : Summable (fun z => ‖a z‖)) :
    Summable (fun q : (ℤ × ℤ) × (ℕ × ℕ) =>
      (blockPiece q.2 (q.1.1 : ℝ) (q.1.2 : ℝ) : ℂ) * offAxes a q.1) :=
  (joint_blockPiece_norm_summable ha).of_norm

/-- All lattice and scale exchanges are justified before this identity. -/
theorem tsum_offAxes_eq_tsum_blocks {a : ℤ × ℤ → ℂ}
    (ha : Summable (fun z => ‖a z‖)) :
    (∑' z : ℤ × ℤ, offAxes a z) =
      ∑' p : ℕ × ℕ, ∑' z : ℤ × ℤ,
        (blockPiece p (z.1 : ℝ) (z.2 : ℝ) : ℂ) * offAxes a z := by
  calc
    _ = ∑' z : ℤ × ℤ, ∑' p : ℕ × ℕ,
        (blockPiece p (z.1 : ℝ) (z.2 : ℝ) : ℂ) * offAxes a z := by
      apply tsum_congr
      intro z
      exact (hasSum_offAxes_blockPiece a z).tsum_eq.symm
    _ = _ := (joint_blockPiece_summable ha).tsum_comm.symm

/-- The outer dyadic sum is itself absolutely summable. -/
theorem block_sums_norm_summable {a : ℤ × ℤ → ℂ}
    (ha : Summable (fun z => ‖a z‖)) :
    Summable (fun p : ℕ × ℕ =>
      ‖∑' z : ℤ × ℤ,
        (blockPiece p (z.1 : ℝ) (z.2 : ℝ) : ℂ) * offAxes a z‖) := by
  have hs := (joint_blockPiece_norm_summable ha).prod_symm
  apply hs.prod.of_norm_bounded
  intro p
  rw [norm_norm]
  exact norm_tsum_le_tsum_norm (hs.prod_factor p)

theorem schwartz_tsum_offAxes_eq_tsum_blocks (f : 𝓢(ℝ × ℝ, ℂ)) :
    (∑' z : ℤ × ℤ, offAxes (fun q => f ((q.1 : ℝ), (q.2 : ℝ))) z) =
      ∑' p : ℕ × ℕ, ∑' z : ℤ × ℤ,
        (blockPiece p (z.1 : ℝ) (z.2 : ℝ) : ℂ) *
          offAxes (fun q => f ((q.1 : ℝ), (q.2 : ℝ))) z :=
  tsum_offAxes_eq_tsum_blocks (schwartz_two_lattice_norm_summable f)

theorem fourierTwo_tsum_offAxes_eq_tsum_blocks (f : 𝓢(ℝ × ℝ, ℂ)) :
    (∑' z : ℤ × ℤ, offAxes (fun q => fourierTwo f (q.1 : ℝ) (q.2 : ℝ)) z) =
      ∑' p : ℕ × ℕ, ∑' z : ℤ × ℤ,
        (blockPiece p (z.1 : ℝ) (z.2 : ℝ) : ℂ) *
          offAxes (fun q => fourierTwo f (q.1 : ℝ) (q.2 : ℝ)) z :=
  tsum_offAxes_eq_tsum_blocks (fourierTwo_lattice_norm_summable f)

#print axioms offAxes_norm_le
#print axioms offAxes_norm_summable
#print axioms hasSum_offAxes_blockPiece
#print axioms hasSum_norm_offAxes_blockPiece
#print axioms joint_blockPiece_norm_summable
#print axioms joint_blockPiece_summable
#print axioms tsum_offAxes_eq_tsum_blocks
#print axioms block_sums_norm_summable
#print axioms schwartz_tsum_offAxes_eq_tsum_blocks
#print axioms fourierTwo_tsum_offAxes_eq_tsum_blocks

end EllipticFirstMoment.RawDyadic
