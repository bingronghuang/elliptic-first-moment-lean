import EllipticFirstMoment.RawCentralMellinSplit
import EllipticFirstMoment.RawJointSmallGFinal

set_option autoImplicit false
set_option maxHeartbeats 2200000

/-!
# Exact small-g and large-g splitting of the original central contour

Both cutoffs act on the same original divisor g of c|k|^2. The
small-g frequency sum is reindexed to the precise positive support
used by the joint large-sieve estimate. No branches or character
coefficients are replaced during this finite rearrangement.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

noncomputable def rawSmallGCentralSignedFrequency
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εK H P J : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ) (k ε : ℤ)
    (R : Finset ℕ) (b : ℕ → ℂ) : ℂ :=
  ∑ g : (c * k.natAbs ^ 2).divisors,
    if (cubeDivisorRoot g.val : ℝ) ≤ J then
      ∑ e : (c / c.gcd (cubeDivisorRoot g.val)).divisors,
        rawAllCentralSignedBranch w X Y κ εK H P G k ε g e R b
    else 0

theorem rawAllCentralSignedFrequency_eq_small_add_large
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εK H P J : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ) (k ε : ℤ)
    (R : Finset ℕ) (b : ℕ → ℂ) :
    rawAllCentralSignedFrequency w X Y κ εK H P G k ε R b =
      rawSmallGCentralSignedFrequency w X Y κ εK H P J G k ε R b +
        rawLargeGCentralSignedFrequency w X Y κ εK H P J G k ε R b := by
  unfold rawAllCentralSignedFrequency rawSmallGCentralSignedFrequency rawLargeGCentralSignedFrequency
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro g _
  by_cases h : (cubeDivisorRoot g.val : ℝ) ≤ J
  · simp only [h, not_lt.mpr h, if_true, if_false, add_zero]
  · simp only [h, lt_of_not_ge h, if_true, if_false, zero_add]

noncomputable def rawSmallGCentralPointwiseBlock
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y εK H P K J : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ) (ε : ℤ)
    (T : Finset ℤ) (R : Finset ℕ) (b : ℕ → ℂ) : ℂ :=
  ∑ k ∈ T, (RawDyadic.positiveProfile (|(k : ℝ)| / K) : ℂ) *
    rawSmallGCentralSignedFrequency w X Y (|(k : ℝ)| / K) εK H P J G k ε R b

theorem rawAllCentralPointwiseBlock_eq_small_add_large
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y εK H P K J : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ) (ε : ℤ)
    (T : Finset ℤ) (R : Finset ℕ) (b : ℕ → ℂ) :
    rawAllCentralPointwiseBlock w X Y εK H P K G ε T R b =
      rawSmallGCentralPointwiseBlock w X Y εK H P K J G ε T R b +
        rawLargeGCentralPointwiseBlock w X Y εK H P K J G ε T R b := by
  unfold rawAllCentralPointwiseBlock rawSmallGCentralPointwiseBlock rawLargeGCentralPointwiseBlock
  simp_rw [rawAllCentralSignedFrequency_eq_small_add_large w X Y _ εK H P J G _ ε R b]
  simp only [mul_add, Finset.sum_add_distrib]

/-- A generic exact support rearrangement; its use below retains the
actual central frequency function, including all original characters. -/
theorem raw_profile_signed_sum_eq_positive (T : Finset ℤ) (K : ℝ) (neg : Bool)
    (hT : ∀ k ∈ T, k = RawPrincipalFourier.frequencySign neg * |k|) (F : ℤ → ℂ) :
    (∑ k ∈ T, (RawDyadic.positiveProfile (|(k : ℝ)| / K) : ℂ) * F k) =
      ∑ n ∈ RawPrincipalFourier.positiveSupport T K neg,
        (RawDyadic.positiveProfile (((n : ℕ) : ℝ) / K) : ℂ) *
          F (RawPrincipalFourier.signedFrequency neg n) := by
  let f : ℤ → ℂ := fun k => (RawDyadic.positiveProfile (|(k : ℝ)| / K) : ℂ) * F k
  let A := rawSignedNatSupport T 1 (RawPrincipalFourier.frequencySign neg)
  have hfilter : T.filter (fun k => ((1 : ℕ) : ℤ) ∣ k ∧
      k = RawPrincipalFourier.frequencySign neg * |k|) = T := by
    apply Finset.filter_true_of_mem
    intro k hk
    exact ⟨one_dvd k, hT k hk⟩
  have hfirst : (∑ k ∈ T, f k) =
      ∑ n ∈ A, f (RawPrincipalFourier.frequencySign neg * ((1 : ℕ) : ℤ) * (n : ℤ)) := by
    simpa only [hfilter, A] using raw_signed_divisible_sum T 1 (RawPrincipalFourier.frequencySign neg) f
  have hzero (n : ℕ) (hn : RawDyadic.positiveProfile ((n : ℝ) / K) = 0) :
      f (RawPrincipalFourier.frequencySign neg * ((1 : ℕ) : ℤ) * (n : ℤ)) = 0 := by
    cases neg <;> simp [f, RawPrincipalFourier.frequencySign, hn]
  have hsecond : (∑ n ∈ A, f (RawPrincipalFourier.frequencySign neg * ((1 : ℕ) : ℤ) * (n : ℤ))) =
      ∑ n ∈ A.filter (fun n : ℕ => RawDyadic.positiveProfile ((n : ℝ) / K) ≠ 0),
        f (RawPrincipalFourier.frequencySign neg * ((1 : ℕ) : ℤ) * (n : ℤ)) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : RawDyadic.positiveProfile ((n : ℝ) / K) = 0
    · rw [if_neg (not_not_intro hn), hzero n hn]
    · rw [if_pos hn]
  have hthird : (∑ n ∈ A.filter (fun n : ℕ => RawDyadic.positiveProfile ((n : ℝ) / K) ≠ 0),
      f (RawPrincipalFourier.frequencySign neg * ((1 : ℕ) : ℤ) * (n : ℤ))) =
      ∑ n ∈ RawPrincipalFourier.positiveSupport T K neg,
        f (RawPrincipalFourier.frequencySign neg * ((1 : ℕ) : ℤ) * ((n : ℕ) : ℤ)) := by
    symm
    convert (Finset.sum_subtype_of_mem
        (s := A.filter (fun n : ℕ => RawDyadic.positiveProfile ((n : ℝ) / K) ≠ 0))
        (p := fun n : ℕ => 0 < n)
        (fun n : ℕ => f
          (RawPrincipalFourier.frequencySign neg * ((1 : ℕ) : ℤ) * (n : ℤ)))
        (fun n hn => RawPrincipalFourier.profile_nonzero_pos
          (Finset.mem_filter.mp hn).2)) using 1 <;> rfl
  change (∑ k ∈ T, f k) = _
  rw [hfirst, hsecond, hthird]
  apply Finset.sum_congr rfl
  intro n _
  have hk : RawPrincipalFourier.frequencySign neg * ((1 : ℕ) : ℤ) * ((n : ℕ) : ℤ) =
      RawPrincipalFourier.signedFrequency neg n := by
    cases neg <;> simp [RawPrincipalFourier.frequencySign, RawPrincipalFourier.signedFrequency]
  rw [hk]
  dsimp only [f]
  rw [RawPrincipalFourier.signedFrequency_abs_real]

/-- One original frequency, with exactly the cutoff used by smallGCentralBlock. -/
theorem rawSmallGCentralSignedFrequency_profile_eq
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y H P K J : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ) (neg : Bool) (ε : ℤ)
    (R : Finset ℕ) (b : ℕ → ℂ) (n : ℕ+) :
    (RawDyadic.positiveProfile (((n : ℕ) : ℝ) / K) : ℂ) *
      rawSmallGCentralSignedFrequency w X Y (((n : ℕ) : ℝ) / K)
        (RawPrincipalFourier.frequencySign neg : ℝ) H P J G
        (RawPrincipalFourier.signedFrequency neg n) ε R b =
      ∑ g ∈ (c * (n : ℕ) ^ 2).divisors with (cubeDivisorRoot g : ℝ) ≤ J,
        RawJoint.fixedGFrequencyTerm g n G w X Y H P K neg ε b R := by
  rcases n with ⟨n, hn⟩
  cases n with
  | zero => omega
  | succ n =>
    have hcpos : 0 < c * (n + 1) ^ 2 :=
      Nat.mul_pos (NeZero.pos c) (pow_pos (Nat.succ_pos n) 2)
    cases neg <;>
      simp only [rawSmallGCentralSignedFrequency, RawPrincipalFourier.signedFrequency_natAbs,
        Finset.mul_sum, mul_ite, mul_zero]
    all_goals
      conv_rhs => rw [Finset.sum_filter, ← Finset.sum_coe_sort]
      apply Finset.sum_congr rfl
      intro g _
      split_ifs
      · have hg : g.val ∈ (c * (n + 1) ^ 2).divisors := g.property
        have hq : 0 < c * (n + 1) ^ 2 / g.val :=
          Nat.div_pos (Nat.le_of_dvd hcpos (Nat.dvd_of_mem_divisors hg))
            (Nat.pos_of_mem_divisors hg)
        unfold RawJoint.fixedGFrequencyTerm RawJoint.FixedGFourierDatum
        rw [Fintype.sum_sigma]
        apply Finset.sum_congr rfl
        intro e _
        rw [Fintype.sum_prod_type]
        unfold rawAllCentralSignedBranch
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ξ _
        apply Finset.sum_congr rfl
        intro ψ _
        apply Finset.sum_congr rfl
        intro χ _
        unfold RawJoint.originalCentralComponent
        erw [dif_pos hq]
        simp only [RawPrincipalFourier.frequencySign, RawPrincipalFourier.signedFrequency,
          Bool.coe_false, Bool.coe_true, if_false, if_true,
          Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, Int.cast_one] <;> rfl
      · rfl

/-- The small-g object in the joint estimate is the literal original
central contour on the same signed frequency support. -/
theorem rawSmallGCentralPointwiseBlock_eq_joint
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y H P K J : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ) (neg : Bool) (ε : ℤ)
    (T : Finset ℤ) (hT : ∀ k ∈ T, k = RawPrincipalFourier.frequencySign neg * |k|)
    (R : Finset ℕ) (b : ℕ → ℂ) :
    rawSmallGCentralPointwiseBlock w X Y (RawPrincipalFourier.frequencySign neg : ℝ) H P K J G ε T R b =
      RawJoint.smallGCentralBlock G w X Y H P K J neg ε b R
        (RawPrincipalFourier.positiveSupport T K neg) := by
  unfold rawSmallGCentralPointwiseBlock
  rw [raw_profile_signed_sum_eq_positive T K neg hT]
  rw [RawJoint.smallGCentralBlock_eq_original_order]
  apply Finset.sum_congr rfl
  intro n hn
  rw [RawPrincipalFourier.signedFrequency_abs_real]
  exact rawSmallGCentralSignedFrequency_profile_eq w X Y H P K J G neg ε R b n

/-- The exact finite decomposition used for the long mean. -/
theorem rawAllCentralPointwiseBlock_eq_joint_add_large
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y H P K J : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ) (neg : Bool) (ε : ℤ)
    (T : Finset ℤ) (hT : ∀ k ∈ T, k = RawPrincipalFourier.frequencySign neg * |k|)
    (R : Finset ℕ) (b : ℕ → ℂ) :
    rawAllCentralPointwiseBlock w X Y (RawPrincipalFourier.frequencySign neg : ℝ) H P K G ε T R b =
      RawJoint.smallGCentralBlock G w X Y H P K J neg ε b R
        (RawPrincipalFourier.positiveSupport T K neg) +
      rawLargeGCentralPointwiseBlock w X Y (RawPrincipalFourier.frequencySign neg : ℝ) H P K J G ε T R b := by
  rw [rawAllCentralPointwiseBlock_eq_small_add_large w X Y _ H P K J,
    rawSmallGCentralPointwiseBlock_eq_joint w X Y H P K J G neg ε T hT R b]

#print axioms rawSmallGCentralSignedFrequency
#print axioms rawAllCentralSignedFrequency_eq_small_add_large
#print axioms rawSmallGCentralPointwiseBlock
#print axioms rawAllCentralPointwiseBlock_eq_small_add_large
#print axioms raw_profile_signed_sum_eq_positive
#print axioms rawSmallGCentralSignedFrequency_profile_eq
#print axioms rawSmallGCentralPointwiseBlock_eq_joint
#print axioms rawAllCentralPointwiseBlock_eq_joint_add_large

end EllipticFirstMoment
