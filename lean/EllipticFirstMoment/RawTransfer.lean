import EllipticFirstMoment.PrimitiveScaling
import EllipticFirstMoment.Transfer

/-!
The actual map from a nonsingular raw integer model and a prime twist to its
primitive output. The finite-fiber argument in `bridge:primitive-transfer`
is instantiated with this map. Central nonnegativity and analytic estimates
for the weights and the raw total are not asserted here.
-/

namespace EllipticFirstMoment

abbrev RawTwistInput := {E : ShortModel // E.discriminant ≠ 0} × ℕ

namespace RawTwistInput

noncomputable def representation (x : RawTwistInput) : TwistRepresentation :=
  ⟨x.2, ShortModel.primitiveScale x.1, ShortModel.primitiveModel x.1⟩

noncomputable def output (x : RawTwistInput) : ShortModel :=
  (representation x).output

/-- The scaling index is determined by the raw model, rather than being an
unrelated multiplicity label. -/
theorem raw_eq_scale (x : RawTwistInput) :
    x.1.val = (representation x).model.scale (representation x).v :=
  (ShortModel.primitiveModel_spec x.1).2.2

theorem representation_injective : Function.Injective representation := by
  intro x y h
  apply Prod.ext
  · apply Subtype.ext
    rw [raw_eq_scale x, raw_eq_scale y, h]
  · exact congrArg TwistRepresentation.d h

theorem output_height_relation (x : RawTwistInput) :
    ((representation x).v : ℤ) ^ 12 * (output x).height =
      (x.2 : ℤ) ^ 6 * x.1.val.height := by
  change ((representation x).v : ℤ) ^ 12 *
    ((representation x).model.twist x.2).height = _
  rw [ShortModel.height_twist, raw_eq_scale x, ShortModel.height_scale]
  ring

theorem primitiveModel_good (x : RawTwistInput)
    (hgood : ¬ (x.2 : ℤ) ∣ x.1.val.discriminant) :
    ¬ (x.2 : ℤ) ∣ (representation x).model.discriminant := by
  intro h
  apply hgood
  rw [raw_eq_scale x, ShortModel.discriminant_scale]
  exact h.mul_left _

theorem output_inFamily (x : RawTwistInput) {X : ℝ}
    (hd : x.2.Prime) (hgood : ¬ (x.2 : ℤ) ∣ x.1.val.discriminant)
    (hh : (x.2 : ℝ) ^ 6 * (x.1.val.height : ℝ) ≤
      ((representation x).v : ℝ) ^ 12 * X) : (output x).InFamily X := by
  have hspec := ShortModel.primitiveModel_spec x.1
  have hv : 0 < ((representation x).v : ℝ) ^ 12 := by
    have hpos : 0 < (representation x).v := ShortModel.primitiveScale_pos x.1
    positivity
  refine ⟨(representation x).model.discriminant_twist_ne_zero hspec.2.1 x.2
      (by exact_mod_cast hd.ne_zero),
    (representation x).model.primitive_twist_prime hspec.1 x.2 hd
      (primitiveModel_good x hgood), ?_⟩
  apply (mul_le_mul_iff_right₀ hv).mp
  have heq : ((representation x).v : ℝ) ^ 12 * ((output x).height : ℝ) =
      (x.2 : ℝ) ^ 6 * (x.1.val.height : ℝ) := by
    exact_mod_cast output_height_relation x
  simpa only [heq] using hh

theorem output_a_ne_zero (x : RawTwistInput) (hd : x.2.Prime)
    (ha : x.1.val.a ≠ 0) : (output x).a ≠ 0 := by
  have hprim : (representation x).model.a ≠ 0 := by
    intro hz
    apply ha
    rw [raw_eq_scale x]
    change ((representation x).v : ℤ) ^ 4 * (representation x).model.a = 0
    rw [hz, mul_zero]
  exact mul_ne_zero (pow_ne_zero 2 (by exact_mod_cast hd.ne_zero)) hprim

theorem fiber_card_le (s : Finset RawTwistInput) (F : ShortModel)
    (ha : F.a ≠ 0) (V : ℕ)
    (hd : ∀ x ∈ s, x.2.Prime)
    (hv : ∀ x ∈ s, (representation x).v ≤ V) :
    (s.filter (fun x => output x = F)).card ≤ F.a.natAbs.divisors.card * V := by
  classical
  have hinj : (s.filter (fun x => output x = F)).card ≤
      ((s.image representation).filter (fun r => r.output = F)).card := by
    apply Finset.card_le_card_of_injOn representation
    · intro x hx
      obtain ⟨hxs, hxo⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, hxs, rfl⟩, hxo⟩
    · exact representation_injective.injOn
  apply hinj.trans (TwistRepresentation.fiber_card_le _ F ha V ?_ ?_)
  · intro r hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    exact hd x hx
  · intro r hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨ShortModel.primitiveScale_pos x.1, hv x hx⟩

/-- Finite weighted transfer for the actual normalized raw-model map. The
divisor multiplicity is proved above; only pointwise value and weight bounds
remain hypotheses. This does not assume or prove the analytic raw lower bound. -/
theorem weighted_sum_le (s : Finset RawTwistInput) (t : Finset ShortModel)
    (V : ℕ) (weight : RawTwistInput → ℝ) (value : ShortModel → ℝ) (W : ℝ)
    (hmap : ∀ x ∈ s, output x ∈ t)
    (hd : ∀ x ∈ s, x.2.Prime)
    (hv : ∀ x ∈ s, (representation x).v ≤ V)
    (ha : ∀ F ∈ t, F.a ≠ 0)
    (hW : 0 ≤ W) (hweight : ∀ x ∈ s, weight x ≤ W)
    (hvalue : ∀ F ∈ t, 0 ≤ value F) :
    (∑ x ∈ s, weight x * value (output x)) ≤
      W * (V : ℝ) * ∑ F ∈ t, (F.a.natAbs.divisors.card : ℝ) * value F := by
  classical
  calc
    _ ≤ W * ∑ x ∈ s, value (output x) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun x hx =>
        mul_le_mul_of_nonneg_right (hweight x hx) (hvalue _ (hmap x hx))
    _ = W * ∑ F ∈ t, ((s.filter (fun x => output x = F)).card : ℝ) * value F := by
      rw [sum_comp_eq_sum_fiber_card s t output value hmap]
    _ ≤ W * ∑ F ∈ t, ((F.a.natAbs.divisors.card : ℝ) * V) * value F := by
      apply mul_le_mul_of_nonneg_left _ hW
      apply Finset.sum_le_sum
      intro F hF
      apply mul_le_mul_of_nonneg_right _ (hvalue F hF)
      exact_mod_cast fiber_card_le s F (ha F hF) V hd hv
    _ = _ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro F _
      ring

end RawTwistInput
end EllipticFirstMoment
