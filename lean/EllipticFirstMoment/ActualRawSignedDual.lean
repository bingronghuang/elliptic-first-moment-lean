import EllipticFirstMoment.RawTwistedCanonicalSum
import EllipticFirstMoment.ActualSignedDualTotal

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-!
# The signed dual bound on the original raw support

The compact raw model set, prime interval, and every canonical model
fiber are constructed. The norm remains outside the entire signed sum.
Only the named classical Poisson, mean-square, Hasse, functional-equation,
quadratic-twist, and arithmetic-conductor inputs remain.

Development source awaiting compilation and independent review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

noncomputable def rawTwistDualTotal (w : ℝ × ℝ → ℂ) (hc : HasCompactSupport w)
    (H : ℝ) (hH : 0 < H) (D U : ℝ) : ℂ :=
  ∑ x ∈ RawTwistedCanonicalSum.inputs (rawTwistModels w hc H hH)
      (primesOneModTwentyFourDyadic D),
    ((scaledModelWeight w H x.1.val).re : ℂ) *
      actualTwistedDeletedDual x.representation.model x.2 x.representation.v U

/-- Both the source set and the natural prime cutoff are explicit.
The estimate covers all canonical scales, including heights below two. -/
theorem actual_rawTwist_dual_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hHasse : PrimeCubicHasseInput) (hFE : EllipticFunctionalEquationInput)
    (hTw : EllipticPrimeQuadraticTwistInput) (hcond : EllipticArithmeticConductorInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ))
    (hwa : ∀ z, w z ≠ 0 → 0 < z.1) {κ δ : ℝ}
    (hκ : 0 < κ) (hκ1 : κ < 1) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ (1 / 100000000 : ℝ)) :
    ∃ C H₀ : ℝ, 0 < C ∧ 4 ≤ H₀ ∧ ∀ (H : ℝ) (hH : 0 < H), H₀ ≤ H →
      ‖rawTwistDualTotal w hc H hH (H ^ δ) (H ^ (2 / 3 + 1 / 1000 : ℝ))‖ ≤
        C * H ^ (5 / 6 + 4 * κ + 3 * δ / 4 : ℝ) := by
  obtain ⟨C, H₀, hC, hH₀, hbound⟩ := actual_signed_deleted_dual_total_bound
    poisson hMS hHasse hFE hTw hcond w hw hw0 hc hwa hκ hκ1 hδ0 hδ
  refine ⟨C, H₀, hC, hH₀, ?_⟩
  intro H hH hHH₀
  have hH1 : 1 ≤ H := by linarith
  have hD1 : 1 ≤ H ^ δ := Real.one_le_rpow hH1 hδ0
  let Q : ℕ := ⌊2 * H ^ δ⌋₊
  let P := primesOneModTwentyFourDyadic (H ^ δ)
  let R := rawTwistModels w hc H hH
  have hQ : 0 < Q := Nat.floor_pos.mpr (by linarith)
  have hQD : (Q : ℝ) ≤ 2 * H ^ δ := Nat.floor_le (by positivity)
  have hP (d : ℕ) (hd : d ∈ P) :
      d.Prime ∧ d % 24 = 1 ∧ H ^ δ < (d : ℝ) ∧ (d : ℝ) ≤ 2 * H ^ δ :=
    (mem_primesOneModTwentyFourDyadic (by positivity) d).mp hd
  have hPQ : P ⊆ Finset.Icc 1 Q := by
    intro d hd
    exact Finset.mem_Icc.mpr ⟨(hP d hd).1.one_lt.le,
      (Nat.le_floor_iff (by positivity)).mpr (hP d hd).2.2.2⟩
  have hR (F : {E : ShortModel // E.discriminant ≠ 0}) (hF : F ∈ R) :
      scaledModelWeight w H F.val ≠ 0 ∧ F.val.PrimitiveAtTwoThree :=
    (mem_rawTwistModels w hc H hH F).mp hF
  rw [rawTwistDualTotal, RawTwistedCanonicalSum.actual_dual_sum_eq_canonical
    w hH R P (fun d hd => (hP d hd).1)]
  exact hbound H hHH₀ Q hQ hQD P hPQ (fun d hd => ⟨(hP d hd).1, (hP d hd).2.1⟩)
    (RawTwistedCanonicalSum.scaleSet R)
    (fun v hv => RawTwistedCanonicalSum.scaleSet_spec R (fun F hF => (hR F hF).2) hv)
    (RawTwistedCanonicalSum.modelFiber R)
    (fun v _ E hE => (RawTwistedCanonicalSum.modelFiber_spec R hE).1)
    (fun v _ E hE => RawTwistedCanonicalSum.modelFiber_weight_ne_zero w hH R
      (fun F hF => (hR F hF).1) hE)

/-- Choosing the freely available small loss gives a strict power saving
relative to the unsigned main scale H^(5/6+delta). -/
theorem actual_rawTwist_dual_power_saving
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hHasse : PrimeCubicHasseInput) (hFE : EllipticFunctionalEquationInput)
    (hTw : EllipticPrimeQuadraticTwistInput) (hcond : EllipticArithmeticConductorInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ))
    (hwa : ∀ z, w z ≠ 0 → 0 < z.1) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ (1 / 100000000 : ℝ)) :
    ∃ C H₀ : ℝ, 0 < C ∧ 4 ≤ H₀ ∧ ∀ (H : ℝ) (hH : 0 < H), H₀ ≤ H →
      ‖rawTwistDualTotal w hc H hH (H ^ δ) (H ^ (2 / 3 + 1 / 1000 : ℝ))‖ ≤
        C * H ^ (5 / 6 + 4 * δ / 5 : ℝ) := by
  obtain ⟨C, H₀, hC, hH₀, hbound⟩ := actual_rawTwist_dual_bound
    poisson hMS hHasse hFE hTw hcond w hw hw0 hc hwa
    (κ := δ / 100) (by positivity) (by linarith) hδ0.le hδ
  refine ⟨C, H₀, hC, hH₀, ?_⟩
  intro H hH hHH₀
  exact (hbound H hH hHH₀).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) hC.le)

#print axioms rawTwistDualTotal
#print axioms actual_rawTwist_dual_bound
#print axioms actual_rawTwist_dual_power_saving

end EllipticFirstMoment
