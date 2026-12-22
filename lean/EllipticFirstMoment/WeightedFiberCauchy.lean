import EllipticFirstMoment.CharacterMoment

set_option autoImplicit false

/-! # Weighted finite fibers and Cauchy's inequality

The fiber coefficient is the sum of the original nonnegative weights.
No unweighted fiber cardinality is substituted for it.
Draft pending compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

theorem weighted_sum_comp_le_fiber_bound {ι κ : Type*}
    (S : Finset ι) (output : ι → κ) (w : ι → ℝ)
    (F : κ → ℝ) (B : ℝ)
    (hF : ∀ y ∈ S.image output, 0 ≤ F y)
    (hfiber : ∀ y ∈ S.image output,
      (∑ x ∈ S.filter (fun x => output x = y), w x) ≤ B) :
    (∑ x ∈ S, w x * F (output x)) ≤
      B * ∑ y ∈ S.image output, F y := by
  calc
    _ = ∑ y ∈ S.image output,
        ∑ x ∈ S.filter (fun x => output x = y), w x * F (output x) :=
      (Finset.sum_fiberwise_of_maps_to
        (s := S) (t := S.image output) (g := output)
        (fun x hx => Finset.mem_image_of_mem output hx)
        (fun x => w x * F (output x))).symm
    _ = ∑ y ∈ S.image output,
        (∑ x ∈ S.filter (fun x => output x = y), w x) * F y := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    _ ≤ ∑ y ∈ S.image output, B * F y := by
      apply Finset.sum_le_sum
      intro y hy
      exact mul_le_mul_of_nonneg_right (hfiber y hy) (hF y hy)
    _ = _ := by rw [Finset.mul_sum]

theorem weighted_sum_sq_le_weight_sum_mul_sq_sum {ι : Type*}
    (S : Finset ι) (w F : ι → ℝ) (hw : ∀ x ∈ S, 0 ≤ w x) :
    (∑ x ∈ S, w x * F x) ^ 2 ≤
      (∑ x ∈ S, w x) * ∑ x ∈ S, w x * F x ^ 2 := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S hw
    (fun x hx => mul_nonneg (hw x hx) (sq_nonneg _))
  intro x _
  exact le_of_eq (by ring)

/-- Complex phases and bounded extra coefficients are retained in the
summand. Their absolute values are dominated by the actual weight. -/
theorem norm_sum_sq_le_weight_sum_mul_sq_sum {ι : Type*}
    (S : Finset ι) (w : ι → ℝ) (b F : ι → ℂ)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hb : ∀ x ∈ S, ‖b x‖ ≤ w x) :
    ‖∑ x ∈ S, b x * F x‖ ^ 2 ≤
      (∑ x ∈ S, w x) * ∑ x ∈ S, w x * ‖F x‖ ^ 2 := by
  have hnorm : ‖∑ x ∈ S, b x * F x‖ ≤ ∑ x ∈ S, w x * ‖F x‖ := by
    calc
      _ ≤ ∑ x ∈ S, ‖b x * F x‖ := norm_sum_le _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro x hx
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _)
  calc
    _ ≤ (∑ x ∈ S, w x * ‖F x‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _)
        (Finset.sum_nonneg fun x hx => mul_nonneg (hw x hx) (norm_nonneg _))).mpr hnorm
    _ ≤ _ := weighted_sum_sq_le_weight_sum_mul_sq_sum S w (fun x => ‖F x‖) hw

#print axioms weighted_sum_comp_le_fiber_bound
#print axioms weighted_sum_sq_le_weight_sum_mul_sq_sum
#print axioms norm_sum_sq_le_weight_sum_mul_sq_sum

end EllipticFirstMoment
