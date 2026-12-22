import EllipticFirstMoment.LogDeletionAverage

set_option autoImplicit false

namespace EllipticFirstMoment

open scoped BigOperators Classical

/-- Every exponent strictly larger than one is summable. The existing
subpolynomial bound suffices for convergence; exact tails still use the
separately stated mean and Abel inputs. -/
theorem deletionWeightProduct_rpow_sum_bound {s : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset ℕ, (∀ v ∈ S, 0 < v) →
      (∑ v ∈ S, deletionWeightProduct v * (v : ℝ) ^ (-s)) ≤ C := by
  let η := (s - 1) / 2
  have hη : 0 < η := by dsimp only [η]; linarith
  obtain ⟨C₀, hC₀, hb⟩ := EulerDeletion.primeDeletion_product_subpolynomial hη
  have hexp : η - s < -1 := by dsimp only [η]; linarith
  have hsum : Summable (fun v : ℕ => (v : ℝ) ^ (η - s)) :=
    Real.summable_nat_rpow.mpr hexp
  let Z : ℝ := 1 + ∑' v : ℕ, (v : ℝ) ^ (η - s)
  have hZ : 0 < Z := by
    have ht : 0 ≤ ∑' v : ℕ, (v : ℝ) ^ (η - s) :=
      tsum_nonneg (fun v : ℕ => Real.rpow_nonneg (Nat.cast_nonneg v) (η - s))
    dsimp only [Z]
    linarith
  refine ⟨C₀ * Z, mul_pos hC₀ hZ, ?_⟩
  intro S hS
  calc
    _ ≤ ∑ v ∈ S, C₀ * (v : ℝ) ^ (η - s) := by
      apply Finset.sum_le_sum
      intro v hv
      have hv0 : (0 : ℝ) < v := Nat.cast_pos.mpr (hS v hv)
      have hprod : deletionWeightProduct v ≤ C₀ * (v : ℝ) ^ η := by
        rw [deletionWeightProduct_eq]
        exact hb v (hS v hv)
      calc
        _ ≤ (C₀ * (v : ℝ) ^ η) * (v : ℝ) ^ (-s) :=
          mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg hv0.le _)
        _ = _ := by rw [mul_assoc, ← Real.rpow_add hv0]; rfl
    _ = C₀ * ∑ v ∈ S, (v : ℝ) ^ (η - s) := (Finset.mul_sum _ _ _).symm
    _ ≤ C₀ * Z := by
      apply mul_le_mul_of_nonneg_left _ hC₀.le
      have hh := hsum.sum_le_tsum S (fun v _ => Real.rpow_nonneg (Nat.cast_nonneg v) _)
      dsimp only [Z]
      linarith

theorem deletionWeightProduct_div_sum_bound {s : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset ℕ, (∀ v ∈ S, 0 < v) →
      (∑ v ∈ S, deletionWeightProduct v / (v : ℝ) ^ s) ≤ C := by
  obtain ⟨C, hC, hb⟩ := deletionWeightProduct_rpow_sum_bound hs
  refine ⟨C, hC, ?_⟩
  intro S hS
  calc
    _ = ∑ v ∈ S, deletionWeightProduct v * (v : ℝ) ^ (-s) := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [Real.rpow_neg (Nat.cast_nonneg v), div_eq_mul_inv]
    _ ≤ C := hb S hS

#print axioms deletionWeightProduct_rpow_sum_bound
#print axioms deletionWeightProduct_div_sum_bound

end EllipticFirstMoment
