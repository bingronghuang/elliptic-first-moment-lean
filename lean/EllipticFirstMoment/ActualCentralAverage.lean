import EllipticFirstMoment.AnalyticCentralValue

set_option autoImplicit false

/-!
# The actual central average required by the PPVW application

The classical count concerns exactly heightFamily, namely primitive
nonsingular integral short equations with max(4*|a|^3,27*b^2)<=X.
The two-sided order below is the weaker consequence of Brumer, Lemma 4.3,
and PPVW, Section 5.1, (5.1.1), whose normalization was checked in
UPSTREAM_PRIMES_FAMILY_ZH.md. It is a named upstream parameter.

The theorem in this file is explicitly conditional on the manuscript's
full first moment. That hypothesis is not an upstream input, and this
file is not a proof of the first moment or of the Sha conclusion. It
establishes the precise division by the actual family cardinality, which
is the manuscript's own step toward PPVW Conjecture 6.3.2.

Source awaiting compilation and printed-axiom review.
-/

namespace EllipticFirstMoment

/-- The classical height count, restricted to the two-sided order used
in the application. No first-moment statement is included. -/
def HeightFamilyCountInput : Prop :=
  ∃ c C X₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ X₀ ∧
    ∀ X : ℝ, X₀ ≤ X →
      c * X ^ (5 / 6 : ℝ) ≤ ((heightFamily X).card : ℝ) ∧
      ((heightFamily X).card : ℝ) ≤ C * X ^ (5 / 6 : ℝ)

noncomputable def actualCentralAverage (X : ℝ) : ℝ :=
  centralMoment ellipticCentralValue X / ((heightFamily X).card : ℝ)

/-- The constants-and-threshold formulation of the average X^(o(1)). -/
def ActualCentralAverageEpsilonStatement : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c C X₀ : ℝ,
    0 < c ∧ 0 < C ∧ 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      c * X ^ (-ε) ≤ actualCentralAverage X ∧
      actualCentralAverage X ≤ C * X ^ ε

/-- This is the deduction from thm:first-moment and the classical
height count in the proof of cor:sha-average. The actual analytic
central value is used on both sides; there is no arbitrary L-value input. -/
theorem actualCentralAverage_of_firstMoment
    (hcount : HeightFamilyCountInput) (hfirst : EllipticFirstMomentStatement) :
    ActualCentralAverageEpsilonStatement := by
  obtain ⟨cN, CN, XN, hcN, hCN, hXN, hN⟩ := hcount
  intro ε hε
  obtain ⟨cL, CL, XL, hcL, hCL, hXL, hL⟩ := hfirst ε hε
  refine ⟨cL / CN, CL / cN, max XN XL,
    div_pos hcL hCN, div_pos hCL hcN, hXN.trans (le_max_left _ _), ?_⟩
  intro X hX
  have hNX := hN X ((le_max_left XN XL).trans hX)
  have hLX := hL X ((le_max_right XN XL).trans hX)
  have hXone : 1 ≤ X := (hXN.trans (le_max_left _ _)).trans hX
  have hXpos : 0 < X := zero_lt_one.trans_le hXone
  have hB : 0 < X ^ (5 / 6 : ℝ) := Real.rpow_pos_of_pos hXpos _
  have hcard : 0 < ((heightFamily X).card : ℝ) := (mul_pos hcN hB).trans_le hNX.1
  have hlowerpow : X ^ (5 / 6 - ε : ℝ) = X ^ (5 / 6 : ℝ) * X ^ (-ε) := by
    rw [sub_eq_add_neg, Real.rpow_add hXpos]
  have hupperpow : X ^ (5 / 6 + ε : ℝ) = X ^ (5 / 6 : ℝ) * X ^ ε :=
    Real.rpow_add hXpos _ _
  constructor
  · apply (le_div_iff₀ hcard).mpr
    calc
      _ ≤ ((cL / CN) * X ^ (-ε)) * (CN * X ^ (5 / 6 : ℝ)) :=
        mul_le_mul_of_nonneg_left hNX.2 (by positivity)
      _ = cL * X ^ (5 / 6 - ε : ℝ) := by
        rw [hlowerpow]
        field_simp [hCN.ne']
        <;> ring
      _ ≤ _ := hLX.1
  · apply (div_le_iff₀ hcard).mpr
    calc
      _ ≤ CL * X ^ (5 / 6 + ε : ℝ) := hLX.2
      _ = ((CL / cN) * X ^ ε) * (cN * X ^ (5 / 6 : ℝ)) := by
        rw [hupperpow]
        field_simp [hcN.ne']
        <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hNX.1 (by positivity)

#print axioms HeightFamilyCountInput
#print axioms actualCentralAverage
#print axioms ActualCentralAverageEpsilonStatement
#print axioms actualCentralAverage_of_firstMoment

end EllipticFirstMoment
