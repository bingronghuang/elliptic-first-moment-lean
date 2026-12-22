import EllipticFirstMoment.RawDyadicSummation
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Archimedean.Basic

set_option autoImplicit false
set_option maxHeartbeats 800000

/-!
# An actual smooth dyadic partition for the raw periodic moment

The cutoff is the explicit inner-product-space bump from mathlib. Its radial
monotonicity follows from Real.smoothTransition.monotone; it is not an
additional hypothesis about an unspecified bump.

The lengths are exactly RawDyadic.length n = 2^n / 2. The nonnegative
pieces have support inside length n < |x| < 4 * length n, are locally
finite, and sum to one for every |x| ≥ 1, hence at every nonzero integer.
All rescaled derivatives have a common bound independent of the scale.

This is the actual partition used before raw:dyadic-sum. It does not
prove the oscillatory Mellin kernel estimate or the raw periodic bound.
Development draft; root-controlled compilation is still required.
-/

namespace EllipticFirstMoment.RawDyadic

open Set
open scoped BigOperators ContDiff

/-- The explicit radial cutoff with inner radius one and outer radius two. -/
noncomputable def cutoff (x : ℝ) : ℝ :=
  (ContDiffBumpBase.ofInnerProductSpace ℝ).toFun 2 x

theorem cutoff_eq (x : ℝ) :
    cutoff x = Real.smoothTransition (2 - |x|) := by
  norm_num [cutoff, ContDiffBumpBase.ofInnerProductSpace, Real.norm_eq_abs]

theorem cutoff_contDiff : ContDiff ℝ ∞ cutoff := by
  have hcut (b : ContDiffBumpBase ℝ) :
      ContDiff ℝ ∞ (fun x : ℝ => b.toFun 2 x) := by
    have hpair : ContDiff ℝ ∞ (fun x : ℝ => ((2 : ℝ), x)) :=
      (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => (2 : ℝ))).prodMk
        (contDiff_id : ContDiff ℝ ∞ (fun x : ℝ => x))
    have hmem (x : ℝ) : ((2 : ℝ), x) ∈
        Set.Ioi (1 : ℝ) ×ˢ (Set.univ : Set ℝ) :=
      ⟨by norm_num, Set.mem_univ x⟩
    exact ContDiffOn.comp_contDiff
      (g := Function.uncurry b.toFun) (f := fun x : ℝ => ((2 : ℝ), x))
      b.smooth hpair hmem
  exact hcut (ContDiffBumpBase.ofInnerProductSpace ℝ)

theorem cutoff_nonneg (x : ℝ) : 0 ≤ cutoff x := by
  rw [cutoff_eq]
  exact Real.smoothTransition.nonneg _

theorem cutoff_le_one (x : ℝ) : cutoff x ≤ 1 := by
  rw [cutoff_eq]
  exact Real.smoothTransition.le_one _

theorem cutoff_one {x : ℝ} (hx : |x| ≤ 1) : cutoff x = 1 := by
  rw [cutoff_eq]
  exact Real.smoothTransition.one_of_one_le (by linarith)

theorem cutoff_zero {x : ℝ} (hx : 2 ≤ |x|) : cutoff x = 0 := by
  rw [cutoff_eq]
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

theorem cutoff_antitone_abs {x y : ℝ} (hxy : |x| ≤ |y|) :
    cutoff y ≤ cutoff x := by
  rw [cutoff_eq, cutoff_eq]
  exact Real.smoothTransition.monotone (by linarith)

/-- The single fixed smooth annular profile, before scaling. -/
noncomputable def profile (x : ℝ) : ℝ := cutoff (x / 2) - cutoff x

theorem profile_contDiff : ContDiff ℝ ∞ profile :=
  (cutoff_contDiff.comp (contDiff_id.div_const 2)).sub cutoff_contDiff

theorem profile_nonneg (x : ℝ) : 0 ≤ profile x := by
  apply sub_nonneg.mpr
  apply cutoff_antitone_abs
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith [abs_nonneg x]

theorem profile_le_one (x : ℝ) : profile x ≤ 1 := by
  dsimp [profile]
  linarith [cutoff_le_one (x / 2), cutoff_nonneg x]

theorem profile_zero_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    profile x = 0 := by
  have hh : |x / 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  simp only [profile, cutoff_one hh, cutoff_one hx, sub_self]

theorem profile_zero_of_four_le_abs {x : ℝ} (hx : 4 ≤ |x|) :
    profile x = 0 := by
  have hh : 2 ≤ |x / 2| := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  simp only [profile, cutoff_zero hh, cutoff_zero (by linarith : 2 ≤ |x|),
    sub_self]

theorem profile_support {x : ℝ} (hx : profile x ≠ 0) :
    1 < |x| ∧ |x| < 4 := by
  constructor
  · exact lt_of_not_ge (fun h => hx (profile_zero_of_abs_le_one h))
  · exact lt_of_not_ge (fun h => hx (profile_zero_of_four_le_abs h))

theorem profile_hasCompactSupport : HasCompactSupport profile := by
  refine HasCompactSupport.intro
    (isCompact_Icc : IsCompact (Icc (-4 : ℝ) 4)) ?_
  intro x hx
  apply profile_zero_of_four_le_abs
  have hh : ¬ |x| ≤ 4 := fun h => hx (abs_le.mp h)
  exact (lt_of_not_ge hh).le

theorem length_zero : length 0 = 1 / 2 := by
  norm_num [length]

theorem length_succ (n : ℕ) : length (n + 1) = 2 * length n := by
  simp only [length, pow_succ]
  ring

theorem length_mono : Monotone length := by
  intro m n hmn
  exact div_le_div_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hmn) (by norm_num)

/-- The actual dyadic pieces; the first scale is one half. -/
noncomputable def piece (n : ℕ) (x : ℝ) : ℝ := profile (x / length n)

theorem piece_eq_cutoff (n : ℕ) (x : ℝ) :
    piece n x = cutoff (x / length (n + 1)) - cutoff (x / length n) := by
  simp only [piece, profile, length_succ, div_div, mul_comm (length n) 2]

theorem piece_contDiff (n : ℕ) : ContDiff ℝ ∞ (piece n) :=
  profile_contDiff.comp (contDiff_id.div_const (length n))

theorem piece_nonneg (n : ℕ) (x : ℝ) : 0 ≤ piece n x :=
  profile_nonneg _

theorem piece_le_one (n : ℕ) (x : ℝ) : piece n x ≤ 1 :=
  profile_le_one _

theorem piece_zero_of_abs_le {n : ℕ} {x : ℝ} (hx : |x| ≤ length n) :
    piece n x = 0 := by
  apply profile_zero_of_abs_le_one
  rw [abs_div, abs_of_pos (length_pos n)]
  exact (div_le_one (length_pos n)).mpr hx

theorem piece_zero_of_four_mul_le {n : ℕ} {x : ℝ}
    (hx : 4 * length n ≤ |x|) : piece n x = 0 := by
  apply profile_zero_of_four_le_abs
  rw [abs_div, abs_of_pos (length_pos n)]
  exact (le_div_iff₀ (length_pos n)).mpr hx

theorem piece_support {n : ℕ} {x : ℝ} (hx : piece n x ≠ 0) :
    length n < |x| ∧ |x| < 4 * length n := by
  constructor
  · exact lt_of_not_ge (fun h => hx (piece_zero_of_abs_le h))
  · exact lt_of_not_ge (fun h => hx (piece_zero_of_four_mul_le h))

theorem piece_rescale (n : ℕ) :
    (fun x : ℝ => piece n (length n * x)) = profile := by
  funext x
  dsimp [piece]
  congr 1
  field_simp [(length_pos n).ne']

/-- One bound controls every rescaled derivative through the specified order;
the constant is chosen before the scale and evaluation point. -/
theorem rescaled_derivatives_bounded (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n i : ℕ, i ≤ m → ∀ x : ℝ,
      ‖iteratedFDeriv ℝ i (fun y : ℝ => piece n (length n * y)) x‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ :=
    profile_hasCompactSupport.exists_bound_iteratedFDeriv profile_contDiff m
  refine ⟨C + 1, by linarith, ?_⟩
  intro n i hi x
  rw [piece_rescale]
  exact (hb i hi x).trans (by linarith)

theorem sum_piece_range (N : ℕ) (x : ℝ) :
    (∑ n ∈ Finset.range N, piece n x) =
      cutoff (x / length N) - cutoff (2 * x) := by
  induction N with
  | zero => simp [length_zero, div_eq_mul_inv, mul_comm]
  | succ N hN =>
      rw [Finset.sum_range_succ, hN, piece_eq_cutoff]
      ring

/-- On each bounded set, all sufficiently large scale pieces vanish
identically. This supplies local finiteness before differentiation. -/
theorem piece_eventually_zero_on_bounded (R : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x : ℝ, |x| ≤ R → piece n x = 0 := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 * R) (by norm_num : (1 : ℝ) < 2)
  have hRN : R ≤ length N := by
    dsimp [length]
    linarith
  refine ⟨N, ?_⟩
  intro n hn x hx
  exact piece_zero_of_abs_le (hx.trans (hRN.trans (length_mono hn)))

theorem piece_hasFiniteSupport (x : ℝ) :
    (Function.support (fun n : ℕ => piece n x)).Finite := by
  obtain ⟨N, hN⟩ := piece_eventually_zero_on_bounded |x|
  refine (Finset.range N).finite_toSet.subset ?_
  intro n hn
  simp only [Finset.mem_coe, Finset.mem_range]
  by_contra h
  exact hn (hN n (le_of_not_gt h) x le_rfl)

theorem hasSum_piece (x : ℝ) :
    HasSum (fun n : ℕ => piece n x) (1 - cutoff (2 * x)) := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 * |x|) (by norm_num : (1 : ℝ) < 2)
  have hxN : |x| ≤ length N := by
    dsimp [length]
    linarith
  have htail : ∀ n ∉ Finset.range N, piece n x = 0 := by
    intro n hn
    exact piece_zero_of_abs_le
      (hxN.trans (length_mono (by simpa only [Finset.mem_range, not_lt] using hn)))
  have hcut : cutoff (x / length N) = 1 := by
    apply cutoff_one
    rw [abs_div, abs_of_pos (length_pos N)]
    exact (div_le_one (length_pos N)).mpr hxN
  have hsum : HasSum (fun n : ℕ => piece n x)
      (∑ n ∈ Finset.range N, piece n x) :=
    hasSum_sum_of_ne_finset_zero (f := fun n : ℕ => piece n x)
      (s := Finset.range N) (L := SummationFilter.unconditional ℕ) htail
  simpa only [sum_piece_range, hcut] using hsum

theorem summable_piece (x : ℝ) : Summable (fun n : ℕ => piece n x) :=
  (hasSum_piece x).summable

theorem tsum_piece (x : ℝ) :
    (∑' n : ℕ, piece n x) = 1 - cutoff (2 * x) :=
  (hasSum_piece x).tsum_eq

theorem hasSum_piece_one {x : ℝ} (hx : 1 ≤ |x|) :
    HasSum (fun n : ℕ => piece n x) 1 := by
  have hh : 2 ≤ |2 * x| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  simpa only [cutoff_zero hh, sub_zero] using hasSum_piece x

theorem hasSum_piece_int {z : ℤ} (hz : z ≠ 0) :
    HasSum (fun n : ℕ => piece n (z : ℝ)) 1 := by
  apply hasSum_piece_one
  have hh : (1 : ℤ) ≤ |z| := by
    have hp : (0 : ℤ) < |z| := abs_pos.mpr hz
    omega
  exact_mod_cast hh

/-- The product partition for the two nonzero dual frequency coordinates. -/
noncomputable def blockPiece (p : ℕ × ℕ) (x y : ℝ) : ℝ :=
  piece p.1 x * piece p.2 y

theorem blockPiece_nonneg (p : ℕ × ℕ) (x y : ℝ) :
    0 ≤ blockPiece p x y :=
  mul_nonneg (piece_nonneg _ _) (piece_nonneg _ _)

theorem summable_blockPiece (x y : ℝ) :
    Summable (fun p : ℕ × ℕ => blockPiece p x y) := by
  change Summable (fun p : ℕ × ℕ => piece p.1 x * piece p.2 y)
  exact Summable.mul_of_nonneg
    (f := fun n : ℕ => piece n x) (g := fun n : ℕ => piece n y)
    (summable_piece x) (summable_piece y)
    (fun n => piece_nonneg n x) (fun n => piece_nonneg n y)

theorem hasSum_blockPiece {x y : ℝ} (hx : 1 ≤ |x|) (hy : 1 ≤ |y|) :
    HasSum (fun p : ℕ × ℕ => blockPiece p x y) 1 := by
  simpa only [blockPiece, one_mul] using
    (hasSum_piece_one hx).mul (hasSum_piece_one hy) (summable_blockPiece x y)

theorem hasSum_abs_blockPiece {x y : ℝ} (hx : 1 ≤ |x|) (hy : 1 ≤ |y|) :
    HasSum (fun p : ℕ × ℕ => |blockPiece p x y|) 1 := by
  simpa only [abs_of_nonneg (blockPiece_nonneg _ _ _)] using hasSum_blockPiece hx hy

theorem hasSum_blockPiece_int {h k : ℤ} (hh : h ≠ 0) (hk : k ≠ 0) :
    HasSum (fun p : ℕ × ℕ => blockPiece p (h : ℝ) (k : ℝ)) 1 := by
  simpa only [blockPiece, one_mul] using
    (hasSum_piece_int hh).mul (hasSum_piece_int hk) (summable_blockPiece h k)

/-- Exact, unconditional reconstruction of each complex lattice summand
on the nonzero dual axes. -/
theorem hasSum_weighted_blockPiece_int {h k : ℤ} (hh : h ≠ 0) (hk : k ≠ 0)
    (z : ℂ) :
    HasSum (fun p : ℕ × ℕ => (blockPiece p (h : ℝ) (k : ℝ) : ℂ) * z) z := by
  have hs : HasSum
      (fun p : ℕ × ℕ => (blockPiece p (h : ℝ) (k : ℝ) : ℂ)) (1 : ℂ) :=
    Complex.hasSum_ofReal.mpr (hasSum_blockPiece_int hh hk)
  simpa only [one_mul] using hs.mul_right z

#print axioms cutoff_eq
#print axioms cutoff_contDiff
#print axioms cutoff_nonneg
#print axioms cutoff_le_one
#print axioms cutoff_one
#print axioms cutoff_zero
#print axioms cutoff_antitone_abs
#print axioms profile_contDiff
#print axioms profile_nonneg
#print axioms profile_le_one
#print axioms profile_zero_of_abs_le_one
#print axioms profile_zero_of_four_le_abs
#print axioms profile_support
#print axioms profile_hasCompactSupport
#print axioms length_zero
#print axioms length_succ
#print axioms length_mono
#print axioms piece_eq_cutoff
#print axioms piece_contDiff
#print axioms piece_nonneg
#print axioms piece_le_one
#print axioms piece_zero_of_abs_le
#print axioms piece_zero_of_four_mul_le
#print axioms piece_support
#print axioms piece_rescale
#print axioms rescaled_derivatives_bounded
#print axioms sum_piece_range
#print axioms piece_eventually_zero_on_bounded
#print axioms piece_hasFiniteSupport
#print axioms hasSum_piece
#print axioms summable_piece
#print axioms tsum_piece
#print axioms hasSum_piece_one
#print axioms hasSum_piece_int
#print axioms blockPiece_nonneg
#print axioms summable_blockPiece
#print axioms hasSum_blockPiece
#print axioms hasSum_abs_blockPiece
#print axioms hasSum_blockPiece_int
#print axioms hasSum_weighted_blockPiece_int

end EllipticFirstMoment.RawDyadic
