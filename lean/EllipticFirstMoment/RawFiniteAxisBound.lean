import EllipticFirstMoment.RawFourierAxisBound
import EllipticFirstMoment.RawFinitePoissonSignedBlocks

set_option autoImplicit false

/-!
# The actual finite-r Poisson axis on its original subtype

The positive-integer dyadic axis bound is reindexed by an embedding of
the original subtype R into the positive naturals. The sum is exactly
the axis term in raw_finite_periodic_poisson_axis_add_signed_blocks,
with the same common coefficients and the same support hypotheses.

The constant and finite Schwartz seminorm family precede all data.
The coefficient constant may vanish; every positive P and B is allowed,
and A is arbitrary because the first Fourier frequency is zero.
No Poisson formula or other analytic theorem is an input.

Development source awaiting actual compilation and axiom audit.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem raw_finite_periodic_axis_dyadic_bound_with_constant
    (d : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ (c : ℕ) [NeZero c], ∀ R : Finset ℕ,
      ∀ hR : (∀ r ∈ R, 1 < r ∧ Squarefree r ∧ r.Coprime 6 ∧ c.Coprime r),
      ∀ G : ZMod c → ZMod c → ℂ, (∀ x y, ‖G x y‖ ≤ 1) →
      ∀ A B : ℝ, 0 < B → ∀ P : ℝ, 0 < P →
      (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P) →
      ∀ C_b : ℝ, 0 ≤ C_b → ∀ b : ℕ → ℂ,
      (∀ r ∈ R, ‖b r‖ ≤ C_b * (r.divisors.card : ℝ) ^ d) →
      letI : ∀ r : R, NeZero (r : ℕ) :=
        fun r => ⟨(lt_trans Nat.zero_lt_one (hR r r.property).1).ne'⟩
      ‖∑ r : R, (b r * ((ArithmeticFunction.moebius (r : ℕ) : ℂ) *
        gaussSum (jacobiChar (r : ℕ)) ZMod.stdAddChar / ((r : ℕ) : ℂ) ^ 2)) *
          (∑' k : ℤ, periodicCubicFourierTerm (r := (r : ℕ)) G w A B (0, k))‖ ≤
        C * C_b * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          (c : ℝ) * P ^ (1 / 2 + η) / B := by
  obtain ⟨S, C, hC, haxis⟩ := raw_periodic_axis_dyadic_bound_with_constant d hη
  refine ⟨S, C, hC, ?_⟩
  intro w c _ R hR G hG A B hB P hP hRP C_b hC_b b hb
  letI : ∀ r : R, NeZero (r : ℕ) :=
    fun r => ⟨(lt_trans Nat.zero_lt_one (hR r r.property).1).ne'⟩
  let ι : R ↪ ℕ+ :=
    { toFun := fun r => ⟨(r : ℕ), lt_trans Nat.zero_lt_one (hR r r.property).1⟩
      inj' := by
        intro r s hrs
        exact Subtype.ext (congrArg PNat.val hrs) }
  let s : Finset ℕ+ := Finset.univ.map ι
  have hmem (r : ℕ+) (hr : r ∈ s) : (r : ℕ) ∈ R := by
    obtain ⟨n, _hn, rfl⟩ := Finset.mem_map.mp hr
    exact n.property
  have hbound := haxis w c G hG A B hB P hP s
    (fun r hr => hRP (r : ℕ) (hmem r hr))
    (fun r hr => (hR (r : ℕ) (hmem r hr)).1)
    (fun r hr => (hR (r : ℕ) (hmem r hr)).2.1)
    (fun r hr => (hR (r : ℕ) (hmem r hr)).2.2.1)
    C_b hC_b (fun r => b (r : ℕ))
    (fun r hr => hb (r : ℕ) (hmem r hr))
  simpa only [s, Finset.sum_map, ι] using! hbound

#print axioms raw_finite_periodic_axis_dyadic_bound_with_constant

end EllipticFirstMoment
