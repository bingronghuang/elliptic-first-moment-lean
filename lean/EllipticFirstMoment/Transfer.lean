import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic

/-!
# Finite transfer with bounded fibers

These are unconditional finite-sum lemmas. Their intended application is the
combinatorial step in `bridge:primitive-transfer` of the frozen manuscript.
They do not prove any analytic estimate, central nonnegativity, the height
relation, or the fiber bound for the actual elliptic-curve twisting map.
Every hypothesis needed for that later application remains explicit here.
-/

namespace EllipticFirstMoment

open scoped BigOperators

section FiniteTransfer

variable {α β : Type*} [DecidableEq β]

/-- Exact grouping by the fibers of a map between two finite sets. -/
theorem sum_comp_eq_sum_fiber_card
    (s : Finset α) (t : Finset β) (f : α → β) (value : β → ℝ)
    (hmap : ∀ a ∈ s, f a ∈ t) :
    (∑ a ∈ s, value (f a)) =
      ∑ b ∈ t, ((s.filter (fun a => f a = b)).card : ℝ) * value b := by
  have hgroup := Finset.sum_fiberwise_of_maps_to' hmap value
  simpa only [Finset.sum_const, nsmul_eq_mul] using hgroup.symm

/-- A fiber-cardinality bound controls the repeated sum of nonnegative values.
The source need not map onto the target; empty fibers cause no difficulty. -/
theorem sum_comp_le_of_fiber_card_le
    (s : Finset α) (t : Finset β) (f : α → β) (value : β → ℝ)
    (multiplicity : ℝ)
    (hmap : ∀ a ∈ s, f a ∈ t)
    (hvalue : ∀ b ∈ t, 0 ≤ value b)
    (hfiber : ∀ b ∈ t,
      ((s.filter (fun a => f a = b)).card : ℝ) ≤ multiplicity) :
    (∑ a ∈ s, value (f a)) ≤ multiplicity * ∑ b ∈ t, value b := by
  rw [sum_comp_eq_sum_fiber_card s t f value hmap, Finset.mul_sum]
  exact Finset.sum_le_sum fun b hb =>
    mul_le_mul_of_nonneg_right (hfiber b hb) (hvalue b hb)

/-- A source weight with a nonnegative upper bound and a bounded fiber multiplicity
give an upper bound by the sum over distinct target objects. -/
theorem weighted_sum_le_of_fiber_card_le
    (s : Finset α) (t : Finset β) (f : α → β)
    (weight : α → ℝ) (value : β → ℝ) (weightBound multiplicity : ℝ)
    (hmap : ∀ a ∈ s, f a ∈ t)
    (hweightBound : 0 ≤ weightBound)
    (hweight : ∀ a ∈ s, weight a ≤ weightBound)
    (hvalue : ∀ b ∈ t, 0 ≤ value b)
    (hfiber : ∀ b ∈ t,
      ((s.filter (fun a => f a = b)).card : ℝ) ≤ multiplicity) :
    (∑ a ∈ s, weight a * value (f a)) ≤
      (weightBound * multiplicity) * ∑ b ∈ t, value b := by
  calc
    _ ≤ ∑ a ∈ s, weightBound * value (f a) :=
      Finset.sum_le_sum fun a ha =>
        mul_le_mul_of_nonneg_right (hweight a ha) (hvalue (f a) (hmap a ha))
    _ = weightBound * ∑ a ∈ s, value (f a) := (Finset.mul_sum _ _ _).symm
    _ ≤ weightBound * (multiplicity * ∑ b ∈ t, value b) :=
      mul_le_mul_of_nonneg_left
        (sum_comp_le_of_fiber_card_le s t f value multiplicity hmap hvalue hfiber)
        hweightBound
    _ = _ := (mul_assoc _ _ _).symm

/-- The nonnegative version used in the manuscript's transfer step. Both
inequalities are certified from explicit pointwise and finite-fiber bounds. -/
theorem nonnegative_weighted_fiber_transfer
    (s : Finset α) (t : Finset β) (f : α → β)
    (weight : α → ℝ) (value : β → ℝ) (weightBound multiplicity : ℝ)
    (hmap : ∀ a ∈ s, f a ∈ t)
    (hweightBound : 0 ≤ weightBound)
    (hweight : ∀ a ∈ s, 0 ≤ weight a ∧ weight a ≤ weightBound)
    (hvalue : ∀ b ∈ t, 0 ≤ value b)
    (hfiber : ∀ b ∈ t,
      ((s.filter (fun a => f a = b)).card : ℝ) ≤ multiplicity) :
    0 ≤ (∑ a ∈ s, weight a * value (f a)) ∧
      (∑ a ∈ s, weight a * value (f a)) ≤
        (weightBound * multiplicity) * ∑ b ∈ t, value b := by
  constructor
  · exact Finset.sum_nonneg fun a ha =>
      mul_nonneg (hweight a ha).1 (hvalue (f a) (hmap a ha))
  · exact weighted_sum_le_of_fiber_card_le s t f weight value weightBound multiplicity
      hmap hweightBound (fun a ha => (hweight a ha).2) hvalue hfiber

/-- A lower bound for the weighted repeated sum yields a lower bound over
distinct targets. Positivity of both denominators is explicit. The lower
bound on the source is an assumption, not an analytic conclusion of this file. -/
theorem lower_bound_of_weighted_fiber_transfer
    (s : Finset α) (t : Finset β) (f : α → β)
    (weight : α → ℝ) (value : β → ℝ) (weightBound multiplicity lower : ℝ)
    (hmap : ∀ a ∈ s, f a ∈ t)
    (hweightBound : 0 < weightBound)
    (hmultiplicity : 0 < multiplicity)
    (hweight : ∀ a ∈ s, 0 ≤ weight a ∧ weight a ≤ weightBound)
    (hvalue : ∀ b ∈ t, 0 ≤ value b)
    (hfiber : ∀ b ∈ t,
      ((s.filter (fun a => f a = b)).card : ℝ) ≤ multiplicity)
    (hlower : lower ≤ ∑ a ∈ s, weight a * value (f a)) :
    lower / (weightBound * multiplicity) ≤ ∑ b ∈ t, value b := by
  apply (div_le_iff₀ (mul_pos hweightBound hmultiplicity)).2
  have hupper := (nonnegative_weighted_fiber_transfer s t f weight value
    weightBound multiplicity hmap hweightBound.le hweight hvalue hfiber).2
  simpa only [mul_comm] using hlower.trans hupper

end FiniteTransfer

#print axioms sum_comp_eq_sum_fiber_card
#print axioms sum_comp_le_of_fiber_card_le
#print axioms weighted_sum_le_of_fiber_card_le
#print axioms nonnegative_weighted_fiber_transfer
#print axioms lower_bound_of_weighted_fiber_transfer

end EllipticFirstMoment
