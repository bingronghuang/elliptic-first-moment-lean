import EllipticFirstMoment.ActualCentralAverage
import Mathlib.Analysis.Analytic.Constructions

set_option autoImplicit false

/-!
# The arithmetic normalization and height family in PPVW

The arithmetic L-function is the translate of the canonical entire
continuation of the actual elliptic Euler series. Its defining series
is identified in a half-plane of convergence, and uniqueness prevents
an unrelated function from being used at the central point.

PPVW Section 5.1 uses primitive nonsingular integral short equations.
Their height cutoff is reindexed here exactly, including cardinalities
and sums. No theorem asserting the paper's first moment is supplied.
Development source awaiting root-controlled compilation.
-/

namespace EllipticFirstMoment

open Set Filter
open scoped BigOperators Classical Topology

def IsArithmeticEllipticContinuation (W : WeierstrassCurve ℚ) (L : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ L univ ∧ ∀ s : ℂ, 3 < s.re →
    LSeriesHasSum (fun n => (W.LFunction n : ℂ)) s (L s)

noncomputable def arithmeticEllipticL (W : WeierstrassCurve ℚ) (s : ℂ) : ℂ :=
  normalizedEllipticL W (s - (1 / 2 : ℂ))

theorem arithmeticEllipticL_spec (input : EllipticContinuationInput)
    (W : WeierstrassCurve ℚ) (hW : W.IsElliptic) :
    IsArithmeticEllipticContinuation W (arithmeticEllipticL W) := by
  have hn := normalizedEllipticL_spec (input W hW)
  constructor
  · intro s hs
    exact (hn.1 (s - (1 / 2 : ℂ)) (mem_univ _)).comp
      (f := fun z : ℂ => z - (1 / 2 : ℂ)) (x := s)
      (analyticAt_id.sub analyticAt_const)
  · intro s hs
    have hhalf : (1 / 2 : ℂ).re = (1 / 2 : ℝ) := by norm_num
    have hshift : 2 < (s - (1 / 2 : ℂ)).re := by
      rw [Complex.sub_re, hhalf]
      linarith
    have h := hn.2 (s - (1 / 2 : ℂ)) hshift
    simpa only [sub_add_cancel, arithmeticEllipticL] using h

theorem arithmeticEllipticContinuation_unique {W : WeierstrassCurve ℚ}
    {L₁ L₂ : ℂ → ℂ} (h₁ : IsArithmeticEllipticContinuation W L₁)
    (h₂ : IsArithmeticEllipticContinuation W L₂) : L₁ = L₂ := by
  apply h₁.1.eq_of_eventuallyEq h₂.1 (z₀ := (4 : ℂ))
  have hopen : IsOpen {s : ℂ | (3 : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [hopen.mem_nhds (by norm_num : (4 : ℂ) ∈ {s : ℂ | (3 : ℝ) < s.re})]
    with s hs
  exact (h₁.2 s hs).LSeries_eq.symm.trans (h₂.2 s hs).LSeries_eq

theorem arithmeticEllipticL_eq (input : EllipticContinuationInput)
    (W : WeierstrassCurve ℚ) (hW : W.IsElliptic) {L : ℂ → ℂ}
    (hL : IsArithmeticEllipticContinuation W L) : arithmeticEllipticL W = L :=
  arithmeticEllipticContinuation_unique (arithmeticEllipticL_spec input W hW) hL

theorem arithmeticEllipticL_central (W : WeierstrassCurve ℚ) :
    (arithmeticEllipticL W 1).re = ellipticCentralValue W := by
  unfold arithmeticEllipticL ellipticCentralValue
  norm_num

/-- The objects used in PPVW Section 5.1: canonical integral short
equations, prior to invoking the classical classification by Q-isomorphism. -/
def PPVWModel := {E : ShortModel // E.discriminant ≠ 0 ∧ E.Primitive}

theorem ppvwModel_curve_isElliptic (E : PPVWModel) : E.val.curve.IsElliptic :=
  E.val.curve_isElliptic E.property.1

theorem ppvwModel_height_eq (E : PPVWModel) :
    E.val.height = max |4 * E.val.a ^ 3| |27 * E.val.b ^ 2| := by
  norm_num [ShortModel.height, abs_mul, abs_pow, sq_abs]

noncomputable def heightFamilyToPPVW (X : ℝ) :
    {E : ShortModel // E ∈ heightFamily X} ↪ PPVWModel where
  toFun E := ⟨E.1, ⟨((mem_heightFamily X E.1).mp E.2).1,
    ((mem_heightFamily X E.1).mp E.2).2.1⟩⟩
  inj' := by
    intro E F h
    apply Subtype.ext
    exact congrArg (fun E : PPVWModel => E.val) h

noncomputable def ppvwHeightFamily (X : ℝ) : Finset PPVWModel :=
  (heightFamily X).attach.map (heightFamilyToPPVW X)

theorem mem_ppvwHeightFamily (X : ℝ) (E : PPVWModel) :
    E ∈ ppvwHeightFamily X ↔ (E.val.height : ℝ) ≤ X := by
  constructor
  · intro h
    obtain ⟨F, hF, rfl⟩ := Finset.mem_map.mp h
    exact ((mem_heightFamily X F.val).mp F.property).2.2
  · intro h
    have hE : E.val ∈ heightFamily X :=
      (mem_heightFamily X E.val).mpr ⟨E.property.1, E.property.2, h⟩
    apply Finset.mem_map.mpr
    refine ⟨⟨E.val, hE⟩, Finset.mem_attach _ _, ?_⟩
    apply Subtype.ext
    rfl

theorem ppvwHeightFamily_card (X : ℝ) :
    (ppvwHeightFamily X).card = (heightFamily X).card := by
  simp only [ppvwHeightFamily, Finset.card_map, Finset.card_attach]

theorem ppvwHeightFamily_sum (X : ℝ) (f : ShortModel → ℝ) :
    (∑ E ∈ ppvwHeightFamily X, f E.val) = ∑ E ∈ heightFamily X, f E := by
  simp only [ppvwHeightFamily, Finset.sum_map]
  change (∑ E ∈ (heightFamily X).attach, f E.val) = _
  exact Finset.sum_attach _ _

noncomputable def ppvwArithmeticCentralAverage (X : ℝ) : ℝ :=
  (∑ E ∈ ppvwHeightFamily X, (arithmeticEllipticL E.val.curve 1).re) /
    ((ppvwHeightFamily X).card : ℝ)

theorem ppvwArithmeticCentralAverage_eq (X : ℝ) :
    ppvwArithmeticCentralAverage X = actualCentralAverage X := by
  unfold ppvwArithmeticCentralAverage actualCentralAverage centralMoment
  simp_rw [arithmeticEllipticL_central]
  exact congrArg₂ (fun a b : ℝ => a / b)
    (ppvwHeightFamily_sum X (fun E : ShortModel => ellipticCentralValue E.curve))
    (congrArg (fun n : ℕ => (n : ℝ)) (ppvwHeightFamily_card X))

/-- The constants-and-threshold form of PPVW Conjecture 6.3.2,
for their arithmetic center and their primitive-model height family. -/
def PPVWConjecture632Statement : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c C X₀ : ℝ,
    0 < c ∧ 0 < C ∧ 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      c * X ^ (-ε) ≤ ppvwArithmeticCentralAverage X ∧
      ppvwArithmeticCentralAverage X ≤ C * X ^ ε

theorem ppvwConjecture632_of_firstMoment
    (hcount : HeightFamilyCountInput) (hfirst : EllipticFirstMomentStatement) :
    PPVWConjecture632Statement := by
  simpa only [PPVWConjecture632Statement, ActualCentralAverageEpsilonStatement,
    ppvwArithmeticCentralAverage_eq] using
    actualCentralAverage_of_firstMoment hcount hfirst

#print axioms IsArithmeticEllipticContinuation
#print axioms arithmeticEllipticL
#print axioms arithmeticEllipticL_spec
#print axioms arithmeticEllipticContinuation_unique
#print axioms arithmeticEllipticL_eq
#print axioms arithmeticEllipticL_central
#print axioms PPVWModel
#print axioms ppvwModel_curve_isElliptic
#print axioms ppvwModel_height_eq
#print axioms heightFamilyToPPVW
#print axioms ppvwHeightFamily
#print axioms mem_ppvwHeightFamily
#print axioms ppvwHeightFamily_card
#print axioms ppvwHeightFamily_sum
#print axioms ppvwArithmeticCentralAverage
#print axioms ppvwArithmeticCentralAverage_eq
#print axioms PPVWConjecture632Statement
#print axioms ppvwConjecture632_of_firstMoment

end EllipticFirstMoment

