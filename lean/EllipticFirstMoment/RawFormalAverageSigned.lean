import EllipticFirstMoment.RawFinitePoissonSignedBlocks
import EllipticFirstMoment.RawPeriodicAverage
import EllipticFirstMoment.SquarefreeFormalCoefficients

set_option autoImplicit false

/-!
# The original formal-coefficient average and its signed Poisson blocks

Absolute summability of the actual weighted lattice series justifies
moving the finite coefficient sum outside the model sum. The squarefree
formal coefficient identity then connects the manuscript's average to
the proved axis and four-sign scale decomposition. Only the stated
classical Poisson input remains; no moment bound is assumed.

Development source awaiting root-controlled compilation and axiom audit.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem raw_periodic_average_eq_sum_normalized (poisson : StandardPoissonTwo)
    {ι : Type*} [Fintype ι] (c : ℕ) [NeZero c] (rs : ι → ℕ)
    [∀ i, NeZero (rs i)] (G : ZMod c → ZMod c → ℂ) (coeff : ι → ℂ)
    (w : 𝓢(ℝ × ℝ, ℂ)) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    (∑' n : ℤ × ℤ, G (n.1 : ZMod c) (n.2 : ZMod c) *
      w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
        ∑ i, coeff i * jacobiCubicCoefficient (rs i)
          (n.1 : ZMod (rs i)) (n.2 : ZMod (rs i)) / (Real.sqrt (rs i) : ℂ)) /
            ((A * B : ℝ) : ℂ) =
      ∑ i, coeff i * ((∑' n : ℤ × ℤ,
        G (n.1 : ZMod c) (n.2 : ZMod c) *
          jacobiCubicCoefficient (rs i) (n.1 : ZMod (rs i)) (n.2 : ZMod (rs i)) *
            w ((n.1 : ℝ) / A, (n.2 : ℝ) / B)) / ((A * B : ℝ) : ℂ) /
              (Real.sqrt (rs i) : ℂ)) := by
  have he (n : ℤ × ℤ) :
      G (n.1 : ZMod c) (n.2 : ZMod c) * w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
        (∑ i, coeff i * jacobiCubicCoefficient (rs i)
          (n.1 : ZMod (rs i)) (n.2 : ZMod (rs i)) / (Real.sqrt (rs i) : ℂ)) =
      ∑ i, (coeff i / (Real.sqrt (rs i) : ℂ)) *
        (G (n.1 : ZMod c) (n.2 : ZMod c) *
          jacobiCubicCoefficient (rs i) (n.1 : ZMod (rs i)) (n.2 : ZMod (rs i)) *
            w ((n.1 : ℝ) / A, (n.2 : ℝ) / B)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [he]
  rw [Summable.tsum_finsetSum (fun i _ =>
    (raw_cubic_weight_summable poisson c (rs i) G w A B hA hB).mul_left
      (coeff i / (Real.sqrt (rs i) : ℂ))), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [tsum_mul_left]
  ring

/-- Exact decomposition of the original model average, with its finite
formal Euler polynomial inside the model sum as in raw:periodic. -/
theorem raw_formal_average_eq_axis_add_signed_blocks (poisson : StandardPoissonTwo)
    {c : ℕ} [NeZero c] (R : Finset ℕ)
    (hR : ∀ r ∈ R, 1 < r ∧ Squarefree r ∧ r.Coprime 6 ∧ c.Coprime r)
    (G : ZMod c → ZMod c → ℂ) (hG : ∀ x y, ‖G x y‖ ≤ 1)
    (w : 𝓢(ℝ × ℝ, ℂ)) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (b : ℕ → ℂ) :
    letI : ∀ r : R, NeZero (r : ℕ) :=
      fun r => ⟨(lt_trans Nat.zero_lt_one (hR r r.property).1).ne'⟩
    (∑' n : ℤ × ℤ, G (n.1 : ZMod c) (n.2 : ZMod c) *
      w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
        ∑ r ∈ R, b r * (formalCoefficientModel n.1 n.2 r : ℂ) /
          (Real.sqrt r : ℂ)) / ((A * B : ℝ) : ℂ) =
      (∑ r : R, (b r * ((ArithmeticFunction.moebius (r : ℕ) : ℂ) *
        gaussSum (jacobiChar (r : ℕ)) ZMod.stdAddChar / ((r : ℕ) : ℂ) ^ 2)) *
        (∑' k : ℤ, periodicCubicFourierTerm (r := (r : ℕ)) G w A B (0, k))) +
      ∑' p : ℕ × ℕ, rawPeriodicFourSignedDyadicBlock w A B p G R b := by
  letI : ∀ r : R, NeZero (r : ℕ) :=
    fun r => ⟨(lt_trans Nat.zero_lt_one (hR r r.property).1).ne'⟩
  have hcoeff (n : ℤ × ℤ) :
      (∑ r ∈ R, b r * (formalCoefficientModel n.1 n.2 r : ℂ) / (Real.sqrt r : ℂ)) =
      ∑ r : R, b r * jacobiCubicCoefficient (r : ℕ)
        (n.1 : ZMod (r : ℕ)) (n.2 : ZMod (r : ℕ)) / (Real.sqrt (r : ℕ) : ℂ) := by
    rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro r _
    rw [formalCoefficientModel_squarefree_eq_jacobiCubic n.1 n.2 (r : ℕ)
      (hR r r.property).2.1 (hR r r.property).2.2.1]
  simp_rw [hcoeff]
  rw [raw_periodic_average_eq_sum_normalized poisson c (fun r : R => (r : ℕ))
    G (fun r : R => b r) w A B hA hB]
  exact raw_finite_periodic_poisson_axis_add_signed_blocks poisson R hR G hG w A B hA hB b

#print axioms raw_periodic_average_eq_sum_normalized
#print axioms raw_formal_average_eq_axis_add_signed_blocks

end EllipticFirstMoment
