import EllipticFirstMoment.ActualSignedDualLengths
import EllipticFirstMoment.ConductorTail

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Weighted masses of actual conductor square classes

All counts are of the actual integer short models in the compact weight
support. The tail uses the proved tail:ratio theorem after the injective
coordinate map; the only classical input is its arithmetic conductor
parameter. The small-class Cauchy sum retains the actual weighted class
masses and then bounds their total by the original model mass.
Development source awaiting root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

/-- The full compact model mass at the manuscript's raw scaling. The
constant is uniform in the finite subset and does not require primitivity. -/
theorem compact_scaledModelWeight_mass_bound (w : ℝ × ℝ → ℂ)
    (hw : Continuous w) (hc : HasCompactSupport w) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ s : Finset ShortModel,
      (∀ E ∈ s, scaledModelWeight w Y E ≠ 0) →
      (∑ E ∈ s, (scaledModelWeight w Y E).re) ≤ C * Y ^ (5 / 6 : ℝ) := by
  obtain ⟨R, hR, hcoord⟩ := compact_scaledModelWeight_coordinate_bounds hc
  obtain ⟨W, hW, hweight⟩ := compact_scaledModelWeight_norm_bound hw hc
  refine ⟨W * (2 * R + 1) ^ 2, by positivity, ?_⟩
  intro Y hY s hs
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hcard := ActualWeightedSmoothedBound.model_card_le
    (by positivity : 0 ≤ R * Y ^ (1 / 3 : ℝ))
    (by positivity : 0 ≤ R * Y ^ (1 / 2 : ℝ)) s
    (fun E hE => hcoord Y hYpos E (hs E hE))
  have ha1 : 1 ≤ Y ^ (1 / 3 : ℝ) := Real.one_le_rpow hY (by norm_num)
  have hb1 : 1 ≤ Y ^ (1 / 2 : ℝ) := Real.one_le_rpow hY (by norm_num)
  have ha : 2 * (R * Y ^ (1 / 3 : ℝ)) + 1 ≤ (2 * R + 1) * Y ^ (1 / 3 : ℝ) := by
    nlinarith
  have hb : 2 * (R * Y ^ (1 / 2 : ℝ)) + 1 ≤ (2 * R + 1) * Y ^ (1 / 2 : ℝ) := by
    nlinarith
  have hcard' : (s.card : ℝ) ≤ (2 * R + 1) ^ 2 * Y ^ (5 / 6 : ℝ) := by
    calc
      _ ≤ (2 * (R * Y ^ (1 / 3 : ℝ)) + 1) *
          (2 * (R * Y ^ (1 / 2 : ℝ)) + 1) := hcard
      _ ≤ ((2 * R + 1) * Y ^ (1 / 3 : ℝ)) *
          ((2 * R + 1) * Y ^ (1 / 2 : ℝ)) :=
        mul_le_mul ha hb (by positivity) (by positivity)
      _ = (2 * R + 1) ^ 2 * (Y ^ (1 / 3 : ℝ) * Y ^ (1 / 2 : ℝ)) := by ring
      _ = _ := by rw [model_scales_product hYpos]
  calc
    _ ≤ ∑ _E ∈ s, W := Finset.sum_le_sum
      (fun E _hE => (Complex.re_le_norm _).trans (hweight Y E))
    _ = (s.card : ℝ) * W := by simp
    _ ≤ ((2 * R + 1) ^ 2 * Y ^ (5 / 6 : ℝ)) * W :=
      mul_le_mul_of_nonneg_right hcard' hW.le
    _ = _ := by ring

/-- The weighted actual conductor-squareclass tail on the original
compact support. No count or tail estimate is supplied by the caller. -/
theorem compact_scaledModelWeight_conductor_tail_mass
    (hcond : EllipticArithmeticConductorInput) (w : ℝ × ℝ → ℂ)
    (hw : Continuous w) (hc : HasCompactSupport w) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y T : ℝ, 1 ≤ Y → 1 ≤ T →
      ∀ s : Finset ShortModel,
      (∀ E ∈ s, E.discriminant ≠ 0) →
      (∀ E ∈ s, scaledModelWeight w Y E ≠ 0) →
      (∀ E ∈ s, T < (conductorSquarefreePart E : ℝ)) →
      (∑ E ∈ s, (scaledModelWeight w Y E).re) ≤
        C * Y ^ η * (Y ^ (5 / 6 : ℝ) / T + Y ^ (2 / 3 : ℝ)) := by
  obtain ⟨R, hR, hcoord⟩ := compact_scaledModelWeight_coordinate_bounds hc
  obtain ⟨W, hW, hweight⟩ := compact_scaledModelWeight_norm_bound hw hc
  obtain ⟨C, hC, htail⟩ := tail_conductor_squareclass_proportional_bound hcond hη R R
  refine ⟨W * C, mul_pos hW hC, ?_⟩
  intro Y T hY hT s hΔ hs hclass
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  let A := s.map ActualSmoothedMoment.modelEmbedding
  have hcard : (s.card : ℝ) ≤
      C * Y ^ η * (Y ^ (5 / 6 : ℝ) / T + Y ^ (2 / 3 : ℝ)) := by
    have ht := htail Y hY T hT A
      (by
        intro ab hab
        obtain ⟨E, hE, rfl⟩ := Finset.mem_map.mp hab
        intro hz
        change 4 * E.a ^ 3 + 27 * E.b ^ 2 = 0 at hz
        exact hΔ E hE (by simpa only [ShortModel.discriminant, hz, mul_zero]))
      (by
        intro ab hab
        obtain ⟨E, hE, rfl⟩ := Finset.mem_map.mp hab
        exact (hcoord Y hYpos E (hs E hE)).1)
      (by
        intro ab hab
        obtain ⟨E, hE, rfl⟩ := Finset.mem_map.mp hab
        change |(E.b : ℝ)| ≤ R * Real.sqrt Y
        simpa only [Real.sqrt_eq_rpow] using (hcoord Y hYpos E (hs E hE)).2)
      (by
        intro ab hab
        obtain ⟨E, hE, rfl⟩ := Finset.mem_map.mp hab
        exact hclass E hE)
    simpa only [A, Finset.card_map] using ht
  calc
    _ ≤ ∑ _E ∈ s, W := Finset.sum_le_sum
      (fun E _hE => (Complex.re_le_norm _).trans (hweight Y E))
    _ = (s.card : ℝ) * W := by simp
    _ ≤ (C * Y ^ η * (Y ^ (5 / 6 : ℝ) / T + Y ^ (2 / 3 : ℝ))) * W :=
      mul_le_mul_of_nonneg_right hcard hW.le
    _ = _ := by ring

noncomputable def conductorClassMass (s : Finset ShortModel)
    (W : ShortModel → ℝ) (r : ℕ) : ℝ :=
  ∑ E ∈ s.filter (fun E => conductorSquarefreePart E = r), W E

theorem conductorClassMass_nonneg (s : Finset ShortModel) (W : ShortModel → ℝ)
    (hW : ∀ E ∈ s, 0 ≤ W E) (r : ℕ) : 0 ≤ conductorClassMass s W r := by
  exact Finset.sum_nonneg (fun E hE => hW E (Finset.mem_filter.mp hE).1)

theorem sum_conductorClassMass_le (s : Finset ShortModel) (W : ShortModel → ℝ)
    (hW : ∀ E ∈ s, 0 ≤ W E) (R : Finset ℕ) :
    (∑ r ∈ R, conductorClassMass s W r) ≤ ∑ E ∈ s, W E := by
  simp only [conductorClassMass, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro E hE
  by_cases hr : conductorSquarefreePart E ∈ R
  · simp only [Finset.sum_ite_eq, if_pos hr, le_refl]
  · simpa only [Finset.sum_ite_eq, if_neg hr] using hW E hE

/-- The manuscript's sum of square roots over r<=T, with a real cutoff.
The first factor is sqrt(T), and the second is the actual total weight. -/
theorem sum_sqrt_conductorClassMass_le (s : Finset ShortModel) (W : ShortModel → ℝ)
    (hW : ∀ E ∈ s, 0 ≤ W E) {T : ℝ} (hT : 0 ≤ T) :
    (∑ r ∈ Finset.Icc 1 ⌊T⌋₊, Real.sqrt (conductorClassMass s W r)) ≤
      Real.sqrt T * Real.sqrt (∑ E ∈ s, W E) := by
  let R := Finset.Icc 1 ⌊T⌋₊
  have hsq : (∑ r ∈ R, Real.sqrt (conductorClassMass s W r) ^ 2) =
      ∑ r ∈ R, conductorClassMass s W r :=
    Finset.sum_congr rfl (fun r _hr => Real.sq_sqrt (conductorClassMass_nonneg s W hW r))
  have hC := Real.sum_mul_le_sqrt_mul_sqrt R (fun _r => (1 : ℝ))
    (fun r => Real.sqrt (conductorClassMass s W r))
  have hcard : (R.card : ℝ) ≤ T := by
    simpa only [R, Nat.card_Icc, Nat.add_sub_cancel] using Nat.floor_le hT
  calc
    _ ≤ Real.sqrt (R.card : ℝ) * Real.sqrt (∑ r ∈ R, conductorClassMass s W r) := by
      simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hsq] using hC
    _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt hcard)
      (Real.sqrt_le_sqrt (sum_conductorClassMass_le s W hW R))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

#print axioms compact_scaledModelWeight_mass_bound
#print axioms compact_scaledModelWeight_conductor_tail_mass
#print axioms conductorClassMass
#print axioms conductorClassMass_nonneg
#print axioms sum_conductorClassMass_le
#print axioms sum_sqrt_conductorClassMass_le

end EllipticFirstMoment
