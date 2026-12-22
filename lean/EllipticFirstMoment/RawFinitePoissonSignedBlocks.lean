import EllipticFirstMoment.RawPoissonSignedBlocks

set_option autoImplicit false

/-!
# The actual Poisson decomposition over a finite r set

Finite Fubini identifies the original block on R with the sum of its
singleton-r blocks. Their proved absolute convergence supplies a summable
majorant for the block on R and justifies the finite-r/scale exchange.

The final formula keeps the actual model average inside the finite r sum.
Its model and axis terms are indexed by the subtype R, so their NeZero
instances are derived from the stated support hypotheses. The four signed
blocks still use the original Finset R and the same coefficient function.
No new estimate or interchange premise is introduced. This source awaits
root-controlled compilation and axiom audit.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

/-- The three finite sums may be reordered for the actual original
term, including its specified zero extension at r=0. -/
theorem rawPeriodicOriginalDyadicBlock_eq_sum_singletons
    (w : 𝓢(ℝ × ℝ, ℂ)) (A B H K : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ)
    (S T : Finset ℤ) (R : Finset ℕ) (b : ℕ → ℂ) :
    rawPeriodicOriginalDyadicBlock w A B H K G S T R b =
      ∑ r ∈ R, rawPeriodicOriginalDyadicBlock w A B H K G S T {r} b := by
  simp only [rawPeriodicOriginalDyadicBlock, Finset.sum_singleton]
  calc
    _ = ∑ k ∈ T, ∑ r ∈ R, ∑ h ∈ S,
        rawPeriodicOriginalDyadicTerm w A B H K G h k r b := by
      apply Finset.sum_congr rfl
      intro k _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- All four signed blocks retain the same finite r set and the same
coefficients when the singleton-r blocks are recombined. -/
theorem rawPeriodicFourSignedDyadicBlock_eq_sum_singletons
    (w : 𝓢(ℝ × ℝ, ℂ)) (A B : ℝ) (p : ℕ × ℕ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ) (R : Finset ℕ) (b : ℕ → ℂ) :
    rawPeriodicFourSignedDyadicBlock w A B p G R b =
      ∑ r ∈ R, rawPeriodicFourSignedDyadicBlock w A B p G {r} b := by
  have hpp := rawPeriodicOriginalDyadicBlock_eq_sum_singletons w A B
    (RawDyadic.length p.1) (RawDyadic.length p.2) G
    (rawSignedCompleteSupport (RawDyadic.length p.1) 1)
    (rawSignedCompleteSupport (RawDyadic.length p.2) 1) R b
  have hmp := rawPeriodicOriginalDyadicBlock_eq_sum_singletons w A B
    (RawDyadic.length p.1) (RawDyadic.length p.2) G
    (rawSignedCompleteSupport (RawDyadic.length p.1) (-1))
    (rawSignedCompleteSupport (RawDyadic.length p.2) 1) R b
  have hpm := rawPeriodicOriginalDyadicBlock_eq_sum_singletons w A B
    (RawDyadic.length p.1) (RawDyadic.length p.2) G
    (rawSignedCompleteSupport (RawDyadic.length p.1) 1)
    (rawSignedCompleteSupport (RawDyadic.length p.2) (-1)) R b
  have hmm := rawPeriodicOriginalDyadicBlock_eq_sum_singletons w A B
    (RawDyadic.length p.1) (RawDyadic.length p.2) G
    (rawSignedCompleteSupport (RawDyadic.length p.1) (-1))
    (rawSignedCompleteSupport (RawDyadic.length p.2) (-1)) R b
  simpa only [rawPeriodicFourSignedDyadicBlock, Finset.sum_add_distrib] using
    congrArg₂ (fun x y : ℂ => x + y)
      (congrArg₂ (fun x y : ℂ => x + y)
        (congrArg₂ (fun x y : ℂ => x + y) hpp hmp) hpm) hmm

/-- A finite sum of the genuine singleton-r absolute majorants controls
the norm of the four-sign block on R at every scale. -/
theorem rawPeriodicFourSignedDyadicBlock_norm_summable
    (w : 𝓢(ℝ × ℝ, ℂ)) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ)
    (hG : ∀ x y, ‖G x y‖ ≤ 1) (R : Finset ℕ)
    (hR : ∀ r ∈ R, 0 < r) (b : ℕ → ℂ) :
    Summable (fun p : ℕ × ℕ => ‖rawPeriodicFourSignedDyadicBlock w A B p G R b‖) := by
  have hs (r : ℕ) (hr : r ∈ R) :
      Summable (fun p : ℕ × ℕ => ‖rawPeriodicFourSignedDyadicBlock w A B p G {r} b‖) := by
    letI : NeZero r := ⟨(hR r hr).ne'⟩
    exact rawPeriodicFourSignedDyadicBlock_singleton_norm_summable
      (r := r) w hA hB G hG b
  have hmajorant : Summable (fun p : ℕ × ℕ =>
      ∑ r ∈ R, ‖rawPeriodicFourSignedDyadicBlock w A B p G {r} b‖) :=
    summable_sum hs
  apply hmajorant.of_norm_bounded
  intro p
  rw [norm_norm, rawPeriodicFourSignedDyadicBlock_eq_sum_singletons w A B p G R b]
  exact norm_sum_le _ _

/-- The actual finite-r and infinite-scale sums commute because each
singleton-r scale series is absolutely convergent. -/
theorem rawPeriodicFourSignedDyadicBlock_tsum_eq_sum_singletons
    (w : 𝓢(ℝ × ℝ, ℂ)) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ)
    (hG : ∀ x y, ‖G x y‖ ≤ 1) (R : Finset ℕ)
    (hR : ∀ r ∈ R, 0 < r) (b : ℕ → ℂ) :
    (∑' p : ℕ × ℕ, rawPeriodicFourSignedDyadicBlock w A B p G R b) =
      ∑ r ∈ R, ∑' p : ℕ × ℕ, rawPeriodicFourSignedDyadicBlock w A B p G {r} b := by
  have hs (r : ℕ) (hr : r ∈ R) :
      Summable (fun p : ℕ × ℕ => rawPeriodicFourSignedDyadicBlock w A B p G {r} b) := by
    letI : NeZero r := ⟨(hR r hr).ne'⟩
    exact (rawPeriodicFourSignedDyadicBlock_singleton_norm_summable
      (r := r) w hA hB G hG b).of_norm
  calc
    _ = ∑' p : ℕ × ℕ, ∑ r ∈ R,
        rawPeriodicFourSignedDyadicBlock w A B p G {r} b :=
      tsum_congr (fun p => rawPeriodicFourSignedDyadicBlock_eq_sum_singletons w A B p G R b)
    _ = _ := Summable.tsum_finsetSum hs

/-- The finite coefficient sequence enters the actual Poisson formula
with its axis and full four-sign blocks. The model tsum stays inside
the finite r sum; the only analytic input is StandardPoissonTwo. -/
theorem raw_finite_periodic_poisson_axis_add_signed_blocks (poisson : StandardPoissonTwo)
    {c : ℕ} [NeZero c] (R : Finset ℕ)
    (hR : ∀ r ∈ R, 1 < r ∧ Squarefree r ∧ r.Coprime 6 ∧ c.Coprime r)
    (G : ZMod c → ZMod c → ℂ) (hG : ∀ x y, ‖G x y‖ ≤ 1)
    (w : 𝓢(ℝ × ℝ, ℂ)) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (b : ℕ → ℂ) :
    letI : ∀ r : R, NeZero (r : ℕ) :=
      fun r => ⟨(lt_trans Nat.zero_lt_one (hR r r.property).1).ne'⟩
    (∑ r : R, b r * ((∑' n : ℤ × ℤ,
      G (n.1 : ZMod c) (n.2 : ZMod c) *
        jacobiCubicCoefficient (r : ℕ) (n.1 : ZMod (r : ℕ)) (n.2 : ZMod (r : ℕ)) *
          w ((n.1 : ℝ) / A, (n.2 : ℝ) / B)) / ((A * B : ℝ) : ℂ) /
            (Real.sqrt (r : ℕ) : ℂ))) =
      (∑ r : R, (b r * ((ArithmeticFunction.moebius (r : ℕ) : ℂ) *
        gaussSum (jacobiChar (r : ℕ)) ZMod.stdAddChar / ((r : ℕ) : ℂ) ^ 2)) *
        (∑' k : ℤ, periodicCubicFourierTerm (r := (r : ℕ)) G w A B (0, k))) +
      ∑' p : ℕ × ℕ, rawPeriodicFourSignedDyadicBlock w A B p G R b := by
  letI : ∀ r : R, NeZero (r : ℕ) :=
    fun r => ⟨(lt_trans Nat.zero_lt_one (hR r r.property).1).ne'⟩
  have hpositive (r : ℕ) (hr : r ∈ R) : 0 < r :=
    lt_trans Nat.zero_lt_one (hR r hr).1
  have hswap :
      (∑ r : R, ∑' p : ℕ × ℕ, rawPeriodicFourSignedDyadicBlock w A B p G {(r : ℕ)} b) =
        ∑' p : ℕ × ℕ, rawPeriodicFourSignedDyadicBlock w A B p G R b := by
    rw [Finset.sum_coe_sort R (fun r : ℕ =>
      ∑' p : ℕ × ℕ, rawPeriodicFourSignedDyadicBlock w A B p G {r} b)]
    exact (rawPeriodicFourSignedDyadicBlock_tsum_eq_sum_singletons
      w hA hB G hG R hpositive b).symm
  calc
    _ = ∑ r : R,
        ((b r * ((ArithmeticFunction.moebius (r : ℕ) : ℂ) *
          gaussSum (jacobiChar (r : ℕ)) ZMod.stdAddChar / ((r : ℕ) : ℂ) ^ 2)) *
          (∑' k : ℤ, periodicCubicFourierTerm (r := (r : ℕ)) G w A B (0, k)) +
        ∑' p : ℕ × ℕ, rawPeriodicFourSignedDyadicBlock w A B p G {(r : ℕ)} b) := by
      apply Finset.sum_congr rfl
      intro r _
      exact raw_periodic_poisson_axis_add_signed_blocks poisson
        (hR r r.property).2.2.2 (hR r r.property).2.1
        (hR r r.property).2.2.1 (hR r r.property).1 G hG w A B hA hB b
    _ = (∑ r : R, (b r * ((ArithmeticFunction.moebius (r : ℕ) : ℂ) *
        gaussSum (jacobiChar (r : ℕ)) ZMod.stdAddChar / ((r : ℕ) : ℂ) ^ 2)) *
        (∑' k : ℤ, periodicCubicFourierTerm (r := (r : ℕ)) G w A B (0, k))) +
      ∑ r : R, ∑' p : ℕ × ℕ, rawPeriodicFourSignedDyadicBlock w A B p G {(r : ℕ)} b := by
      rw [Finset.sum_add_distrib]
    _ = _ := by rw [hswap]

#print axioms rawPeriodicOriginalDyadicBlock_eq_sum_singletons
#print axioms rawPeriodicFourSignedDyadicBlock_eq_sum_singletons
#print axioms rawPeriodicFourSignedDyadicBlock_norm_summable
#print axioms rawPeriodicFourSignedDyadicBlock_tsum_eq_sum_singletons
#print axioms raw_finite_periodic_poisson_axis_add_signed_blocks

end EllipticFirstMoment
