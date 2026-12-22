import EllipticFirstMoment.PPVWCentralNormalization
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

/-!
# Conditional PPVW application with an explicit external Sha boundary

The rank is the cardinal-valued Z-module rank of the actual rational
point group. The supplied groups below are explicitly external objects:
this file does not identify them with the Tate-Shafarevich groups of
the curves. Mathlib's general Galois-module Sha definition does not yet
provide that elliptic-curve specialization.

BSD is a named external proposition, whose interpretation as the full
BSD conjecture for these curves and supplied groups is also required
when instantiating the PPVW input. No instance of the external objects,
BSD, or PPVW input is constructed here. In particular the final theorem
is a conditional application, not a verification of an actual Sha
corollary. The manuscript's first moment remains a separate hypothesis,
not a field of the upstream input. Source awaiting compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

universe u

/-- Cardinal rank avoids the zero junk value of finrank on modules of
infinite rank. These are the actual rational points, not external data. -/
noncomputable def actualMordellWeilRank (E : PPVWModel) : Cardinal :=
  Module.rank ℤ E.val.curve.toAffine.Point

/-- External groups indexed by the exact primitive nonsingular models.
No identification with elliptic Sha is asserted by this structure. -/
structure ExternalShaFamily where
  group : PPVWModel → Type u
  groupStructure : ∀ E, AddCommGroup (group E)

attribute [instance] ExternalShaFamily.groupStructure

/-- PPVW Section 6.4's rank-zero convention on the supplied groups.
A finiteness premise is separately retained under the external BSD
assumption, so a finite cardinal is not silently assigned to an infinite Sha. -/
noncomputable def externalShaZero (data : ExternalShaFamily.{u}) (E : PPVWModel) : ℝ :=
  if actualMordellWeilRank E = 0 then (Nat.card (data.group E) : ℝ) else 0

theorem externalShaZero_of_rank_zero (data : ExternalShaFamily.{u}) (E : PPVWModel)
    (hE : actualMordellWeilRank E = 0) :
    externalShaZero data E = (Nat.card (data.group E) : ℝ) := by
  simp only [externalShaZero, if_pos hE]

theorem externalShaZero_of_rank_ne_zero (data : ExternalShaFamily.{u}) (E : PPVWModel)
    (hE : actualMordellWeilRank E ≠ 0) : externalShaZero data E = 0 := by
  simp only [externalShaZero, if_neg hE]

theorem externalShaZero_nonneg (data : ExternalShaFamily.{u}) (E : PPVWModel) :
    0 ≤ externalShaZero data E := by
  unfold externalShaZero
  split_ifs <;> positivity

theorem externalShaZero_pos_of_finite_rank_zero (data : ExternalShaFamily.{u})
    (E : PPVWModel) (hfinite : Finite (data.group E))
    (hE : actualMordellWeilRank E = 0) : 0 < externalShaZero data E := by
  letI : Finite (data.group E) := hfinite
  rw [externalShaZero_of_rank_zero data E hE]
  exact_mod_cast (Nat.card_pos (α := data.group E))

noncomputable def externalShaAverage (data : ExternalShaFamily.{u}) (X : ℝ) : ℝ :=
  (∑ E ∈ ppvwHeightFamily X, externalShaZero data E) /
    ((ppvwHeightFamily X).card : ℝ)

def ExternalShaAverageEpsilonStatement (data : ExternalShaFamily.{u}) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c C X₀ : ℝ,
    0 < c ∧ 0 < C ∧ 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      c * X ^ (1 / 12 - ε : ℝ) ≤ externalShaAverage data X ∧
      externalShaAverage data X ≤ C * X ^ (1 / 12 + ε : ℝ)

/-- The finiteness consequence of BSD for the supplied groups, kept
separate from the average theorem. Interpreting BSD and these groups
arithmetically is an explicitly unresolved external-object boundary. -/
def ExternalBSDFinitenessInput (data : ExternalShaFamily.{u}) (BSD : Prop) : Prop :=
  BSD → ∀ E : PPVWModel, Finite (data.group E)

/-- PPVW, JEMS 21 (2019), Theorem 6.4.2(c), expressed on the supplied
groups and the exact model family. The additional continuation input
ensures the canonical functions used here have their genuine analytic
interpretation. There is no RH assumption and no paper first moment
inside this input. Its actual-Sha instantiation is not supplied here. -/
def PPVWTheorem642cExternalInput (data : ExternalShaFamily.{u}) (BSD : Prop) : Prop :=
  EllipticContinuationInput → BSD → PPVWConjecture632Statement →
    ExternalShaAverageEpsilonStatement data

/-- The paper's application step, conditional on its unfinished full
first moment and on identifying the external objects and PPVW theorem.
It also returns finiteness of every supplied group under BSD. -/
theorem externalShaAverage_of_firstMoment
    (data : ExternalShaFamily.{u}) (BSD : Prop)
    (hcontinuation : EllipticContinuationInput)
    (hcount : HeightFamilyCountInput) (hfirst : EllipticFirstMomentStatement)
    (hfinite : ExternalBSDFinitenessInput data BSD)
    (hPPVW : PPVWTheorem642cExternalInput data BSD) (hBSD : BSD) :
    (∀ E : PPVWModel, Finite (data.group E)) ∧
      ExternalShaAverageEpsilonStatement data := by
  exact ⟨hfinite hBSD,
    hPPVW hcontinuation hBSD (ppvwConjecture632_of_firstMoment hcount hfirst)⟩

#print axioms actualMordellWeilRank
#print axioms ExternalShaFamily
#print axioms externalShaZero
#print axioms externalShaZero_of_rank_zero
#print axioms externalShaZero_of_rank_ne_zero
#print axioms externalShaZero_nonneg
#print axioms externalShaZero_pos_of_finite_rank_zero
#print axioms externalShaAverage
#print axioms ExternalShaAverageEpsilonStatement
#print axioms ExternalBSDFinitenessInput
#print axioms PPVWTheorem642cExternalInput
#print axioms externalShaAverage_of_firstMoment

end EllipticFirstMoment

