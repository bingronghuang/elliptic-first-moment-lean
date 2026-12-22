import EllipticFirstMoment.RawSignedSupportBridge
import EllipticFirstMoment.RawPeriodicFourierLattice

set_option autoImplicit false

/-!
# The actual Poisson blocks as four complete signed finite blocks

The signed positive profiles have finite lattice support inside the
specified complete signed intervals. Their four HasSum identities
reconstruct the actual blockPiece, including its exact dyadic lengths.
The resulting singleton-r blocks retain b(r), the Moebius and Gauss
factor, both Fourier scales, and the original Fourier normalization.

The sum of the four signs at each scale is absolutely summable in the
scales by the proved Fourier-lattice bound. The final fixed-r formula
uses only the existing StandardPoissonTwo input. No block identity,
support condition, or analytic estimate is supplied as an input.
This source awaits root-controlled compilation and axiom audit.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

/-- Outside the specified signed interval, the actual signed profile
vanishes. The sign and the size bound both follow from its support. -/
theorem raw_signed_positiveProfile_zero_outside
    {H : ℝ} (hH : 0 < H) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (h : ℤ) (hh : h ∉ rawSignedCompleteSupport H ε) :
    RawDyadic.positiveProfile ((ε : ℝ) * (h : ℝ) / H) = 0 := by
  by_contra hp
  have hband := RawDyadic.positiveProfile_support hp
  apply hh
  rcases hε with rfl | rfl
  · simp only [Int.cast_one, one_mul] at hband
    have hhR : 0 < (h : ℝ) := by
      have := (lt_div_iff₀ hH).mp hband.1
      linarith
    have hhI : (0 : ℤ) ≤ h := by exact_mod_cast hhR.le
    exact rawSignedCompleteSupport_mem_of_abs_le H 1 h
      (by simp only [one_mul, abs_of_nonneg hhI])
      (by simpa only [abs_of_nonneg hhR.le] using
        (div_le_iff₀ hH).mp hband.2.le)
  · simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at hband
    have hhR : (h : ℝ) < 0 := by
      have := (lt_div_iff₀ hH).mp hband.1
      linarith
    have hhI : h ≤ (0 : ℤ) := by exact_mod_cast hhR.le
    exact rawSignedCompleteSupport_mem_of_abs_le H (-1) h
      (by simp only [abs_of_nonpos hhI, neg_one_mul, neg_neg])
      (by simpa only [abs_of_nonpos hhR.le] using
        (div_le_iff₀ hH).mp hband.2.le)

/-- On the complete signed interval, the signed argument is exactly
the absolute-value argument used in the original dyadic term. -/
theorem raw_signed_positiveProfile_eq_abs
    (H : ℝ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {h : ℤ}
    (hh : h ∈ rawSignedCompleteSupport H ε) :
    RawDyadic.positiveProfile ((ε : ℝ) * (h : ℝ) / H) =
      RawDyadic.positiveProfile (|(h : ℝ)| / H) := by
  have hs := rawSignedCompleteSupport_real_sign H ε hh
  have hεsq : (ε : ℝ) * (ε : ℝ) = 1 := by
    rcases hε with rfl | rfl <;> norm_num
  have hm : (ε : ℝ) * (h : ℝ) = |(h : ℝ)| := by
    calc
      _ = (ε : ℝ) * ((ε : ℝ) * |(h : ℝ)|) := congrArg (fun x : ℝ => (ε : ℝ) * x) hs
      _ = _ := by rw [← mul_assoc, hεsq, one_mul]
  rw [hm]

/-- Each signed lattice sum has the stated finite sum for every
coefficient function; the zero terms are proved from the actual profile. -/
theorem raw_signed_profile_pair_hasSum
    {H K : ℝ} (hH : 0 < H) (hK : 0 < K)
    {εH εK : ℤ} (hεH : εH = 1 ∨ εH = -1) (hεK : εK = 1 ∨ εK = -1)
    (a : ℤ × ℤ → ℂ) :
    HasSum (fun z : ℤ × ℤ =>
      (RawDyadic.positiveProfile ((εK : ℝ) * (z.2 : ℝ) / K) : ℂ) *
        (RawDyadic.positiveProfile ((εH : ℝ) * (z.1 : ℝ) / H) : ℂ) * a z)
      (∑ k ∈ rawSignedCompleteSupport K εK, ∑ h ∈ rawSignedCompleteSupport H εH,
        (RawDyadic.positiveProfile (|(k : ℝ)| / K) : ℂ) *
          (RawDyadic.positiveProfile (|(h : ℝ)| / H) : ℂ) * a (h, k)) := by
  have hzero (z : ℤ × ℤ)
      (hz : z ∉ (rawSignedCompleteSupport H εH).product (rawSignedCompleteSupport K εK)) :
      (RawDyadic.positiveProfile ((εK : ℝ) * (z.2 : ℝ) / K) : ℂ) *
        (RawDyadic.positiveProfile ((εH : ℝ) * (z.1 : ℝ) / H) : ℂ) * a z = 0 := by
    by_cases hh : z.1 ∈ rawSignedCompleteSupport H εH
    · have hk : z.2 ∉ rawSignedCompleteSupport K εK :=
        fun hk => hz (Finset.mem_product.mpr ⟨hh, hk⟩)
      rw [raw_signed_positiveProfile_zero_outside hK hεK z.2 hk,
        Complex.ofReal_zero, zero_mul, zero_mul]
    · rw [raw_signed_positiveProfile_zero_outside hH hεH z.1 hh,
        Complex.ofReal_zero, mul_zero, zero_mul]
  have hs := hasSum_sum_of_ne_finset_zero
    (s := (rawSignedCompleteSupport H εH).product (rawSignedCompleteSupport K εK))
    (L := SummationFilter.unconditional (ℤ × ℤ)) hzero
  convert hs using 1
  symm
  rw [Finset.product_eq_sprod, Finset.sum_product_right]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro h hh
  rw [raw_signed_positiveProfile_eq_abs K hεK hk,
    raw_signed_positiveProfile_eq_abs H hεH hh]

/-- A single signed HasSum is exactly the original finite block at
R={r}, with its unchanged Gauss coefficient and two Fourier scales. -/
theorem rawPeriodicOriginalDyadicBlock_singleton_hasSum
    (w : 𝓢(ℝ × ℝ, ℂ)) (A B : ℝ) {H K : ℝ} (hH : 0 < H) (hK : 0 < K)
    {c r : ℕ} [NeZero c] [NeZero r] (G : ZMod c → ZMod c → ℂ)
    (b : ℕ → ℂ) {εH εK : ℤ}
    (hεH : εH = 1 ∨ εH = -1) (hεK : εK = 1 ∨ εK = -1) :
    HasSum (fun z : ℤ × ℤ =>
      (RawDyadic.positiveProfile ((εK : ℝ) * (z.2 : ℝ) / K) : ℂ) *
        (RawDyadic.positiveProfile ((εH : ℝ) * (z.1 : ℝ) / H) : ℂ) *
        ((b r * ((ArithmeticFunction.moebius r : ℂ) *
          gaussSum (jacobiChar r) ZMod.stdAddChar / (r : ℂ) ^ 2)) *
          periodicCubicFourierTerm (r := r) G w A B z))
      (rawPeriodicOriginalDyadicBlock w A B H K G
        (rawSignedCompleteSupport H εH) (rawSignedCompleteSupport K εK) {r} b) := by
  have hs := raw_signed_profile_pair_hasSum hH hK hεH hεK
    (fun z => (b r * ((ArithmeticFunction.moebius r : ℂ) *
      gaussSum (jacobiChar r) ZMod.stdAddChar / (r : ℂ) ^ 2)) *
        periodicCubicFourierTerm (r := r) G w A B z)
  simpa only [rawPeriodicOriginalDyadicBlock, Finset.sum_singleton,
    rawPeriodicOriginalDyadicTerm, dif_neg (NeZero.ne r), periodicCubicFourierTerm,
    mul_assoc] using hs

/-- The four complete signed original blocks at one actual dyadic scale.
The same finite r set and coefficient sequence occur in all four terms. -/
noncomputable def rawPeriodicFourSignedDyadicBlock
    (w : 𝓢(ℝ × ℝ, ℂ)) (A B : ℝ) (p : ℕ × ℕ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ) (R : Finset ℕ) (b : ℕ → ℂ) : ℂ :=
  let H := RawDyadic.length p.1
  let K := RawDyadic.length p.2
  rawPeriodicOriginalDyadicBlock w A B H K G
      (rawSignedCompleteSupport H 1) (rawSignedCompleteSupport K 1) R b +
    rawPeriodicOriginalDyadicBlock w A B H K G
      (rawSignedCompleteSupport H (-1)) (rawSignedCompleteSupport K 1) R b +
    rawPeriodicOriginalDyadicBlock w A B H K G
      (rawSignedCompleteSupport H 1) (rawSignedCompleteSupport K (-1)) R b +
    rawPeriodicOriginalDyadicBlock w A B H K G
      (rawSignedCompleteSupport H (-1)) (rawSignedCompleteSupport K (-1)) R b

/-- The fixed-scale Poisson lattice block equals the four actual finite
signed blocks. This identity requires neither Poisson nor a bound for G. -/
theorem raw_periodic_poisson_block_eq_four_signed
    (w : 𝓢(ℝ × ℝ, ℂ)) (A B : ℝ) (p : ℕ × ℕ)
    {c r : ℕ} [NeZero c] [NeZero r] (G : ZMod c → ZMod c → ℂ) (b : ℕ → ℂ) :
    (b r * ((ArithmeticFunction.moebius r : ℂ) *
      gaussSum (jacobiChar r) ZMod.stdAddChar / (r : ℂ) ^ 2)) *
      (∑' z : ℤ × ℤ, (RawDyadic.blockPiece p (z.1 : ℝ) (z.2 : ℝ) : ℂ) *
        periodicCubicFourierTerm (r := r) G w A B z) =
      rawPeriodicFourSignedDyadicBlock w A B p G {r} b := by
  have hpp := rawPeriodicOriginalDyadicBlock_singleton_hasSum (r := r) w A B
    (RawDyadic.length_pos p.1) (RawDyadic.length_pos p.2) G b
    (εH := 1) (εK := 1) (Or.inl rfl) (Or.inl rfl)
  have hmp := rawPeriodicOriginalDyadicBlock_singleton_hasSum (r := r) w A B
    (RawDyadic.length_pos p.1) (RawDyadic.length_pos p.2) G b
    (εH := -1) (εK := 1) (Or.inr rfl) (Or.inl rfl)
  have hpm := rawPeriodicOriginalDyadicBlock_singleton_hasSum (r := r) w A B
    (RawDyadic.length_pos p.1) (RawDyadic.length_pos p.2) G b
    (εH := 1) (εK := -1) (Or.inl rfl) (Or.inr rfl)
  have hmm := rawPeriodicOriginalDyadicBlock_singleton_hasSum (r := r) w A B
    (RawDyadic.length_pos p.1) (RawDyadic.length_pos p.2) G b
    (εH := -1) (εK := -1) (Or.inr rfl) (Or.inr rfl)
  have hall := ((hpp.add hmp).add hpm).add hmm
  have hactual : HasSum (fun z : ℤ × ℤ =>
      (b r * ((ArithmeticFunction.moebius r : ℂ) *
        gaussSum (jacobiChar r) ZMod.stdAddChar / (r : ℂ) ^ 2)) *
        ((RawDyadic.blockPiece p (z.1 : ℝ) (z.2 : ℝ) : ℂ) *
          periodicCubicFourierTerm (r := r) G w A B z))
      (rawPeriodicFourSignedDyadicBlock w A B p G {r} b) := by
    apply hall.congr_fun
    intro z
    simp only [RawDyadic.blockPiece, RawDyadic.piece_eq_positiveProfile_add_neg,
      Complex.ofReal_mul, Complex.ofReal_add, Int.cast_one, Int.cast_neg,
      one_mul, neg_one_mul]
    ring
  simpa only [tsum_mul_left] using hactual.tsum_eq

/-- The four signs stay grouped at each scale. Their actual grouped
blocks have an absolutely convergent outer dyadic sum. -/
theorem rawPeriodicFourSignedDyadicBlock_singleton_norm_summable
    (w : 𝓢(ℝ × ℝ, ℂ)) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {c r : ℕ} [NeZero c] [NeZero r]
    (G : ZMod c → ZMod c → ℂ) (hG : ∀ x y, ‖G x y‖ ≤ 1) (b : ℕ → ℂ) :
    Summable (fun p : ℕ × ℕ => ‖rawPeriodicFourSignedDyadicBlock w A B p G {r} b‖) := by
  have hs := (periodicCubicFourierTerm_block_sums_norm_summable
    (r := r) G hG w hA hB).mul_left
      ‖b r * ((ArithmeticFunction.moebius r : ℂ) *
        gaussSum (jacobiChar r) ZMod.stdAddChar / (r : ℂ) ^ 2)‖
  apply hs.congr
  intro p
  rw [← raw_periodic_poisson_block_eq_four_signed (r := r) w A B p G b]
  exact (norm_mul _ _).symm

/-- The original normalized fixed-r average is its surviving axis plus
the absolutely convergent series of four complete signed finite blocks. -/
theorem raw_periodic_poisson_axis_add_signed_blocks (poisson : StandardPoissonTwo)
    {c r : ℕ} [NeZero c] [NeZero r]
    (hc : c.Coprime r) (hr : Squarefree r) (h6 : r.Coprime 6) (hr1 : 1 < r)
    (G : ZMod c → ZMod c → ℂ) (hG : ∀ x y, ‖G x y‖ ≤ 1)
    (w : 𝓢(ℝ × ℝ, ℂ)) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (b : ℕ → ℂ) :
    b r * ((∑' n : ℤ × ℤ, G (n.1 : ZMod c) (n.2 : ZMod c) *
      jacobiCubicCoefficient r (n.1 : ZMod r) (n.2 : ZMod r) *
        w ((n.1 : ℝ) / A, (n.2 : ℝ) / B)) / ((A * B : ℝ) : ℂ) /
          (Real.sqrt r : ℂ)) =
      (b r * ((ArithmeticFunction.moebius r : ℂ) *
        gaussSum (jacobiChar r) ZMod.stdAddChar / (r : ℂ) ^ 2)) *
        (∑' k : ℤ, periodicCubicFourierTerm (r := r) G w A B (0, k)) +
      ∑' p : ℕ × ℕ, rawPeriodicFourSignedDyadicBlock w A B p G {r} b := by
  rw [raw_periodic_poisson_axis_add_blocks poisson hc hr h6 hr1 G hG w A B hA hB]
  calc
    _ = (b r * ((ArithmeticFunction.moebius r : ℂ) *
        gaussSum (jacobiChar r) ZMod.stdAddChar / (r : ℂ) ^ 2)) *
        (∑' k : ℤ, periodicCubicFourierTerm (r := r) G w A B (0, k)) +
      (b r * ((ArithmeticFunction.moebius r : ℂ) *
        gaussSum (jacobiChar r) ZMod.stdAddChar / (r : ℂ) ^ 2)) *
        (∑' p : ℕ × ℕ, ∑' z : ℤ × ℤ,
          (RawDyadic.blockPiece p (z.1 : ℝ) (z.2 : ℝ) : ℂ) *
            periodicCubicFourierTerm (r := r) G w A B z) := by ring
    _ = (b r * ((ArithmeticFunction.moebius r : ℂ) *
        gaussSum (jacobiChar r) ZMod.stdAddChar / (r : ℂ) ^ 2)) *
        (∑' k : ℤ, periodicCubicFourierTerm (r := r) G w A B (0, k)) +
      ∑' p : ℕ × ℕ,
        (b r * ((ArithmeticFunction.moebius r : ℂ) *
          gaussSum (jacobiChar r) ZMod.stdAddChar / (r : ℂ) ^ 2)) *
          (∑' z : ℤ × ℤ, (RawDyadic.blockPiece p (z.1 : ℝ) (z.2 : ℝ) : ℂ) *
            periodicCubicFourierTerm (r := r) G w A B z) := by rw [tsum_mul_left]
    _ = _ := by
      congr 1
      exact tsum_congr (fun p =>
        raw_periodic_poisson_block_eq_four_signed (r := r) w A B p G b)

#print axioms raw_signed_positiveProfile_zero_outside
#print axioms raw_signed_positiveProfile_eq_abs
#print axioms raw_signed_profile_pair_hasSum
#print axioms rawPeriodicOriginalDyadicBlock_singleton_hasSum
#print axioms rawPeriodicFourSignedDyadicBlock
#print axioms raw_periodic_poisson_block_eq_four_signed
#print axioms rawPeriodicFourSignedDyadicBlock_singleton_norm_summable
#print axioms raw_periodic_poisson_axis_add_signed_blocks

end EllipticFirstMoment
