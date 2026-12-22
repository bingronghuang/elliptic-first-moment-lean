import EllipticFirstMoment.RawDyadicPartition

set_option autoImplicit false

/-!
# The positive branch of the actual dyadic profile

The original profile is even and vanishes on the interval [-1,1]. Its
restriction to the positive half line, extended by zero, is therefore
globally smooth. The support lies in (1,4), and its closure lies in [1,4].

The final identities split the original dyadic piece into its two signed
branches and identify either rescaled branch with this fixed positive
cutoff. No regularity or derivative estimate is added as a hypothesis.
-/

namespace EllipticFirstMoment.RawDyadic

open Set Filter Topology
open scoped ContDiff

theorem cutoff_neg (x : ℝ) : cutoff (-x) = cutoff x := by
  simp only [cutoff_eq, abs_neg]

theorem profile_neg (x : ℝ) : profile (-x) = profile x := by
  simp only [profile, neg_div, cutoff_neg]

/-- The actual positive branch, extended by zero to the real line. -/
noncomputable def positiveProfile (x : ℝ) : ℝ :=
  if 0 < x then profile x else 0

theorem positiveProfile_eq_profile {x : ℝ} (hx : 0 < x) :
    positiveProfile x = profile x := by
  simp only [positiveProfile, if_pos hx]

theorem positiveProfile_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    positiveProfile x = 0 := by
  simp only [positiveProfile, if_neg (not_lt.mpr hx)]

theorem positiveProfile_nonneg (x : ℝ) : 0 ≤ positiveProfile x := by
  unfold positiveProfile
  split_ifs
  · exact profile_nonneg x
  · exact le_rfl

theorem positiveProfile_le_one (x : ℝ) : positiveProfile x ≤ 1 := by
  unfold positiveProfile
  split_ifs
  · exact profile_le_one x
  · norm_num

theorem positiveProfile_zero_of_le_one {x : ℝ} (hx : x ≤ 1) :
    positiveProfile x = 0 := by
  by_cases hxpos : 0 < x
  · rw [positiveProfile_eq_profile hxpos]
    apply profile_zero_of_abs_le_one
    simpa only [abs_of_pos hxpos] using hx
  · exact positiveProfile_zero_of_nonpos (le_of_not_gt hxpos)

theorem positiveProfile_zero_of_four_le {x : ℝ} (hx : 4 ≤ x) :
    positiveProfile x = 0 := by
  have hxpos : 0 < x := by linarith
  rw [positiveProfile_eq_profile hxpos]
  apply profile_zero_of_four_le_abs
  simpa only [abs_of_pos hxpos] using hx

theorem positiveProfile_support {x : ℝ} (hx : positiveProfile x ≠ 0) :
    1 < x ∧ x < 4 := by
  constructor
  · exact lt_of_not_ge (fun h => hx (positiveProfile_zero_of_le_one h))
  · exact lt_of_not_ge (fun h => hx (positiveProfile_zero_of_four_le h))

theorem positiveProfile_tsupport_subset :
    tsupport positiveProfile ⊆ Icc (1 : ℝ) 4 := by
  change closure (Function.support positiveProfile) ⊆ Icc (1 : ℝ) 4
  apply closure_minimal ?_ isClosed_Icc
  intro x hx
  exact ⟨(positiveProfile_support hx).1.le, (positiveProfile_support hx).2.le⟩

theorem positiveProfile_hasCompactSupport : HasCompactSupport positiveProfile := by
  refine HasCompactSupport.intro
    (isCompact_Icc : IsCompact (Icc (1 : ℝ) 4)) ?_
  intro x hx
  by_contra h
  exact hx ⟨(positiveProfile_support h).1.le, (positiveProfile_support h).2.le⟩

/-- The positive branch is identically zero on a neighbourhood of the origin. -/
theorem positiveProfile_eventually_zero :
    positiveProfile =ᶠ[𝓝 (0 : ℝ)] (fun _ => (0 : ℝ)) := by
  filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)] with x hx
  exact positiveProfile_zero_of_le_one hx.le

/-- Smoothness across zero follows from actual local vanishing, while on
the positive half line the function agrees locally with the original profile. -/
theorem positiveProfile_contDiff : ContDiff ℝ ∞ positiveProfile := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : 0 < x
  · apply profile_contDiff.contDiffAt.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact positiveProfile_eq_profile hy
  · have hzero : ContDiffAt ℝ ∞ (fun _ : ℝ => (0 : ℝ)) x :=
      contDiff_const.contDiffAt
    apply hzero.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds (show x < (1 : ℝ) by linarith)] with y hy
    exact positiveProfile_zero_of_le_one hy.le

/-- Exact reconstruction of the even profile from its two signed branches. -/
theorem profile_eq_positiveProfile_add_neg (x : ℝ) :
    profile x = positiveProfile x + positiveProfile (-x) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [positiveProfile_zero_of_nonpos hx.le,
      positiveProfile_eq_profile (neg_pos.mpr hx), zero_add, profile_neg]
  · have hzero : profile 0 = 0 :=
      profile_zero_of_abs_le_one (by norm_num)
    simp only [neg_zero, positiveProfile_zero_of_nonpos le_rfl, hzero, add_zero]
  · rw [positiveProfile_eq_profile hx,
      positiveProfile_zero_of_nonpos (neg_nonpos.mpr hx.le), add_zero]

theorem profile_signed_eq_positiveProfile {ε x : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hx : 0 < x) :
    profile (ε * x) = positiveProfile x := by
  rcases hε with rfl | rfl
  · simpa only [one_mul] using (positiveProfile_eq_profile hx).symm
  · simpa only [neg_one_mul, profile_neg] using (positiveProfile_eq_profile hx).symm

/-- The original scaled piece is exactly the sum of the positive and negative branches. -/
theorem piece_eq_positiveProfile_add_neg (n : ℕ) (x : ℝ) :
    piece n x = positiveProfile (x / length n) +
      positiveProfile (-x / length n) := by
  simpa only [piece, neg_div] using profile_eq_positiveProfile_add_neg (x / length n)

/-- On either signed rescaled block, the cutoff is the same fixed positive profile. -/
theorem piece_signed_rescale (n : ℕ) {ε x : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hx : 0 < x) :
    piece n (ε * (length n * x)) = positiveProfile x := by
  calc
    piece n (ε * (length n * x)) = piece n (length n * (ε * x)) := by
      congr 1
      ring
    _ = profile (ε * x) := congrFun (piece_rescale n) (ε * x)
    _ = positiveProfile x := profile_signed_eq_positiveProfile hε hx

#print axioms cutoff_neg
#print axioms profile_neg
#print axioms positiveProfile_eq_profile
#print axioms positiveProfile_zero_of_nonpos
#print axioms positiveProfile_nonneg
#print axioms positiveProfile_le_one
#print axioms positiveProfile_zero_of_le_one
#print axioms positiveProfile_zero_of_four_le
#print axioms positiveProfile_support
#print axioms positiveProfile_tsupport_subset
#print axioms positiveProfile_hasCompactSupport
#print axioms positiveProfile_eventually_zero
#print axioms positiveProfile_contDiff
#print axioms profile_eq_positiveProfile_add_neg
#print axioms profile_signed_eq_positiveProfile
#print axioms piece_eq_positiveProfile_add_neg
#print axioms piece_signed_rescale

end EllipticFirstMoment.RawDyadic
