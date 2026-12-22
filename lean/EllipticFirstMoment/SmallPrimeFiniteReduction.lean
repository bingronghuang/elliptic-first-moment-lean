import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Finite reduction data in characteristics two and three

The trace is p minus the number of affine solutions of the full
Weierstrass equation. The singular-case bound is checked for every one of
the 32 (respectively 243) coefficient tuples by kernel `decide`.
No external computation or assumed classification proves these lemmas.
The identification with a minimal model's actual local Euler factor is
a separate arithmetic interface.
-/

namespace EllipticFirstMoment.SmallPrime

def coefficientCurve {R : Type*} (c : Fin 5 → R) : WeierstrassCurve R :=
  ⟨c 0, c 1, c 2, c 3, c 4⟩

def affineSolutions (p : ℕ) [NeZero p] (c : Fin 5 → ZMod p) : Finset (ZMod p × ZMod p) :=
  Finset.univ.filter (fun xy =>
    xy.2 ^ 2 + c 0 * xy.1 * xy.2 + c 2 * xy.2 =
      xy.1 ^ 3 + c 1 * xy.1 ^ 2 + c 3 * xy.1 + c 4)

def finiteTrace (p : ℕ) [NeZero p] (c : Fin 5 → ZMod p) : ℤ :=
  (p : ℤ) - (affineSolutions p c).card

/-- The same quadratic expression used by mathlib's split-multiplicative
reduction predicate. Its leading coefficient is nonzero in the nodal case. -/
def nodeValue {R : Type*} [CommRing R] (c : Fin 5 → R) (z : R) : R :=
  let W := coefficientCurve c
  W.c₄ * z ^ 2 + W.a₁ * W.c₄ * z -
    (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem singular_trace_two :
    ∀ c : Fin 5 → ZMod 2, (coefficientCurve c).Δ = 0 → |finiteTrace 2 c| ≤ 1 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem singular_trace_three :
    ∀ c : Fin 5 → ZMod 3, (coefficientCurve c).Δ = 0 → |finiteTrace 3 c| ≤ 1 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem trace_two_bound : ∀ c : Fin 5 → ZMod 2, |finiteTrace 2 c| ≤ 2 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem trace_three_bound : ∀ c : Fin 5 → ZMod 3, |finiteTrace 3 c| ≤ 3 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem additive_trace_two :
    ∀ c : Fin 5 → ZMod 2, (coefficientCurve c).Δ = 0 →
      (coefficientCurve c).c₄ = 0 → finiteTrace 2 c = 0 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem additive_trace_three :
    ∀ c : Fin 5 → ZMod 3, (coefficientCurve c).Δ = 0 →
      (coefficientCurve c).c₄ = 0 → finiteTrace 3 c = 0 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem nodal_trace_two :
    ∀ c : Fin 5 → ZMod 2, (coefficientCurve c).Δ = 0 →
      (coefficientCurve c).c₄ ≠ 0 →
      finiteTrace 2 c = if (∃ z : ZMod 2, nodeValue c z = 0) then 1 else -1 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem nodal_trace_three :
    ∀ c : Fin 5 → ZMod 3, (coefficientCurve c).Δ = 0 →
      (coefficientCurve c).c₄ ≠ 0 →
      finiteTrace 3 c = if (∃ z : ZMod 3, nodeValue c z = 0) then 1 else -1 := by
  decide

#print axioms singular_trace_two
#print axioms singular_trace_three
#print axioms trace_two_bound
#print axioms trace_three_bound
#print axioms additive_trace_two
#print axioms additive_trace_three
#print axioms nodal_trace_two
#print axioms nodal_trace_three

end EllipticFirstMoment.SmallPrime
