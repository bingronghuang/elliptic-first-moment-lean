import EllipticFirstMoment.RawDyadicRearrangement

set_option autoImplicit false

/-!
# The scaled, boundedly weighted Fourier lattice in the raw moment

The positive scales may be A/(c*r) and B/(c*r). The lattice multiplier
may contain the actual periodic finite transform, Jacobi character and
unit exponential. Its only hypothesis here is a uniform norm bound;
the Fourier factor is the actual integral fourierTwo.

Absolute summability is proved for every positive pair of scales before
the dyadic rearrangement is invoked. These are convergence statements;
they do not assert a quantitative bound uniform in the scales.
This draft awaits root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped SchwartzMap

theorem scaled_schwartz_two_lattice_norm_summable (f : 𝓢(ℝ × ℝ, ℂ))
    (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    Summable (fun z : ℤ × ℤ => ‖f (c * (z.1 : ℝ), d * (z.2 : ℝ))‖) := by
  simpa only [scaledSchwartzTwo_apply] using
    schwartz_two_lattice_norm_summable (scaledSchwartzTwo f c d hc hd)

theorem scaled_fourierTwo_lattice_norm_summable (f : 𝓢(ℝ × ℝ, ℂ))
    (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    Summable (fun z : ℤ × ℤ =>
      ‖fourierTwo f (c * (z.1 : ℝ)) (d * (z.2 : ℝ))‖) := by
  simpa only [fourierTwoSchwartzCLM_apply] using
    scaled_schwartz_two_lattice_norm_summable (fourierTwoSchwartzCLM f) c d hc hd

theorem weighted_scaled_fourierTwo_lattice_norm_summable (f : 𝓢(ℝ × ℝ, ℂ))
    (c d : ℝ) (hc : 0 < c) (hd : 0 < d)
    (a : ℤ × ℤ → ℂ) {C : ℝ} (ha : ∀ z, ‖a z‖ ≤ C) :
    Summable (fun z : ℤ × ℤ =>
      ‖a z * fourierTwo f (c * (z.1 : ℝ)) (d * (z.2 : ℝ))‖) := by
  apply ((scaled_fourierTwo_lattice_norm_summable f c d hc hd).mul_left C).of_norm_bounded
  intro z
  rw [norm_norm, norm_mul]
  exact mul_le_mul_of_nonneg_right (ha z) (norm_nonneg _)

theorem weighted_scaled_fourierTwo_lattice_summable (f : 𝓢(ℝ × ℝ, ℂ))
    (c d : ℝ) (hc : 0 < c) (hd : 0 < d)
    (a : ℤ × ℤ → ℂ) {C : ℝ} (ha : ∀ z, ‖a z‖ ≤ C) :
    Summable (fun z : ℤ × ℤ =>
      a z * fourierTwo f (c * (z.1 : ℝ)) (d * (z.2 : ℝ))) :=
  (weighted_scaled_fourierTwo_lattice_norm_summable f c d hc hd a ha).of_norm

theorem weighted_scaled_fourierTwo_tsum_eq_blocks (f : 𝓢(ℝ × ℝ, ℂ))
    (c d : ℝ) (hc : 0 < c) (hd : 0 < d)
    (a : ℤ × ℤ → ℂ) {C : ℝ} (ha : ∀ z, ‖a z‖ ≤ C) :
    (∑' z : ℤ × ℤ, RawDyadic.offAxes
      (fun q => a q * fourierTwo f (c * (q.1 : ℝ)) (d * (q.2 : ℝ))) z) =
      ∑' p : ℕ × ℕ, ∑' z : ℤ × ℤ,
        (RawDyadic.blockPiece p (z.1 : ℝ) (z.2 : ℝ) : ℂ) *
          RawDyadic.offAxes
            (fun q => a q * fourierTwo f (c * (q.1 : ℝ)) (d * (q.2 : ℝ))) z :=
  RawDyadic.tsum_offAxes_eq_tsum_blocks
    (weighted_scaled_fourierTwo_lattice_norm_summable f c d hc hd a ha)

theorem weighted_scaled_fourierTwo_block_sums_norm_summable
    (f : 𝓢(ℝ × ℝ, ℂ)) (c d : ℝ) (hc : 0 < c) (hd : 0 < d)
    (a : ℤ × ℤ → ℂ) {C : ℝ} (ha : ∀ z, ‖a z‖ ≤ C) :
    Summable (fun p : ℕ × ℕ => ‖∑' z : ℤ × ℤ,
      (RawDyadic.blockPiece p (z.1 : ℝ) (z.2 : ℝ) : ℂ) *
        RawDyadic.offAxes
          (fun q => a q * fourierTwo f (c * (q.1 : ℝ)) (d * (q.2 : ℝ))) z‖) :=
  RawDyadic.block_sums_norm_summable
    (weighted_scaled_fourierTwo_lattice_norm_summable f c d hc hd a ha)

#print axioms scaled_schwartz_two_lattice_norm_summable
#print axioms scaled_fourierTwo_lattice_norm_summable
#print axioms weighted_scaled_fourierTwo_lattice_norm_summable
#print axioms weighted_scaled_fourierTwo_lattice_summable
#print axioms weighted_scaled_fourierTwo_tsum_eq_blocks
#print axioms weighted_scaled_fourierTwo_block_sums_norm_summable

end EllipticFirstMoment
