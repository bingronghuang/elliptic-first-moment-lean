import EllipticFirstMoment.FormalCoefficientPairWeight

set_option autoImplicit false

/-! Exact regrouping of the weighted polynomial square. Both original
cutoffs and the complex coefficient/conjugate coefficient are retained.
The squarefree coefficient sequence is independent of the integer model.
Development draft awaiting compilation. -/

namespace EllipticFirstMoment

open Complex
open scoped BigOperators ComplexConjugate

/-- Regroup a finite square by its actual product index. This identity
does not enlarge the signed or complex sum to a hyperbolic region. -/
theorem sum_pair_box_by_product {R : Type*} [AddCommMonoid R]
    (N : ℕ) (F : ℕ × ℕ → R) :
    (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, F (m, n)) =
      ∑ k ∈ Finset.Icc 1 (N ^ 2), ∑ z ∈ k.divisorsAntidiagonal,
        if z.1 ≤ N ∧ z.2 ≤ N then F z else 0 := by
  classical
  let box := (Finset.Icc 1 N).product (Finset.Icc 1 N)
  have hmap : ∀ z ∈ box, z.1 * z.2 ∈ Finset.Icc 1 (N ^ 2) := by
    intro z hz
    obtain ⟨hm, hn⟩ := Finset.mem_product.mp hz
    obtain ⟨hm0, hmN⟩ := Finset.mem_Icc.mp hm
    obtain ⟨hn0, hnN⟩ := Finset.mem_Icc.mp hn
    apply Finset.mem_Icc.mpr
    constructor
    · have := Nat.mul_pos (by omega : 0 < z.1) (by omega : 0 < z.2)
      omega
    · simpa only [pow_two] using Nat.mul_le_mul hmN hnN
  have hfiber (k : ℕ) (hk : k ∈ Finset.Icc 1 (N ^ 2)) :
      box.filter (fun z => z.1 * z.2 = k) =
        k.divisorsAntidiagonal.filter (fun z => z.1 ≤ N ∧ z.2 ≤ N) := by
    ext z
    have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    simp only [box, Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Nat.mem_divisorsAntidiagonal]
    constructor
    · rintro ⟨⟨⟨hm0, hmN⟩, ⟨hn0, hnN⟩⟩, he⟩
      exact ⟨⟨he, hk0⟩, hmN, hnN⟩
    · rintro ⟨⟨he, hnz⟩, hmN, hnN⟩
      have hprod : z.1 * z.2 ≠ 0 := he.symm ▸ hnz
      obtain ⟨hm0, hn0⟩ := mul_ne_zero_iff.mp hprod
      exact ⟨⟨⟨by omega, hmN⟩, ⟨by omega, hnN⟩⟩, he⟩
  calc
    _ = ∑ z ∈ box, F z := by
      simp only [box, Finset.product_eq_sprod, Finset.sum_product]
    _ = ∑ k ∈ Finset.Icc 1 (N ^ 2), ∑ z ∈ box with z.1 * z.2 = k, F z :=
      (Finset.sum_fiberwise_of_maps_to hmap F).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hfiber k hk, Finset.sum_filter]

noncomputable def formalWeightedPolynomial (a b : ℤ) (N : ℕ) (α : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, α n * (formalCoefficient0 a b n : ℂ) / (Real.sqrt n : ℂ)

theorem formalWeightedPolynomial_norm_sq_eq_pair_sum (a b : ℤ) (N : ℕ) (α : ℕ → ℂ) :
    ((‖formalWeightedPolynomial a b N α‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        α m * conj (α n) *
          ((formalCoefficient0 a b m * formalCoefficient0 a b n : ℝ) : ℂ) /
            (Real.sqrt (m * n : ℕ) : ℂ) := by
  calc
    _ = formalWeightedPolynomial a b N α * conj (formalWeightedPolynomial a b N α) := by
      simpa only [Complex.ofReal_pow] using
        (Complex.mul_conj' (formalWeightedPolynomial a b N α)).symm
    _ = _ := by
      simp only [formalWeightedPolynomial, map_sum, map_div₀, map_mul, Complex.conj_ofReal]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      simp only [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m), Complex.ofReal_mul,
        div_eq_mul_inv, mul_inv_rev]
      ring

theorem formalWeightedPolynomial_norm_sq_eq_product_sum (a b : ℤ) (N : ℕ) (α : ℕ → ℂ) :
    ((‖formalWeightedPolynomial a b N α‖ ^ 2 : ℝ) : ℂ) =
      ∑ k ∈ Finset.Icc 1 (N ^ 2), ∑ z ∈ k.divisorsAntidiagonal,
        if z.1 ≤ N ∧ z.2 ≤ N then
          α z.1 * conj (α z.2) *
            ((formalCoefficient0 a b z.1 * formalCoefficient0 a b z.2 : ℝ) : ℂ) /
              (Real.sqrt k : ℂ) else 0 := by
  rw [formalWeightedPolynomial_norm_sq_eq_pair_sum,
    sum_pair_box_by_product N (fun z => α z.1 * conj (α z.2) *
      ((formalCoefficient0 a b z.1 * formalCoefficient0 a b z.2 : ℝ) : ℂ) /
        (Real.sqrt (z.1 * z.2 : ℕ) : ℂ))]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro z hz
  rw [(Nat.mem_divisorsAntidiagonal.mp hz).1]

/-- Both cutoffs and the complex phase occur in the squarefree sequence.
The coprimality condition is automatic for squarefree r but is retained
in the definition to match the manuscript's displayed sum. -/
noncomputable def allocatedSquarefreeCoefficient (N : ℕ) (α : ℕ → ℂ)
    (z : ℕ × ℕ) (r : ℕ) : ℂ :=
  ∑ t ∈ r.divisorsAntidiagonal,
    if t.1.Coprime t.2 ∧ z.1 * t.1 ≤ N ∧ z.2 * t.2 ≤ N
      then α (z.1 * t.1) * conj (α (z.2 * t.2)) else 0

theorem allocatedSquarefreeCoefficient_norm_le (N : ℕ) (α : ℕ → ℂ)
    (hα : ∀ n, ‖α n‖ ≤ 1) (z : ℕ × ℕ) (r : ℕ) :
    ‖allocatedSquarefreeCoefficient N α z r‖ ≤ (r.divisors.card : ℝ) := by
  unfold allocatedSquarefreeCoefficient
  calc
    _ ≤ ∑ t ∈ r.divisorsAntidiagonal,
        ‖if t.1.Coprime t.2 ∧ z.1 * t.1 ≤ N ∧ z.2 * t.2 ≤ N
          then α (z.1 * t.1) * conj (α (z.2 * t.2)) else 0‖ := norm_sum_le _ _
    _ ≤ ∑ _t ∈ r.divisorsAntidiagonal, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro t ht
      split_ifs
      · rw [norm_mul, Complex.norm_conj]
        exact (mul_le_mul (hα _) (hα _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      · simp
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one,
        divisor_pair_allocation_card]

theorem allocatedSquarefreeCoefficient_zero_of_cutoff (N : ℕ) (α : ℕ → ℂ)
    {h r : ℕ} {z : ℕ × ℕ} (hz : z ∈ h.divisorsAntidiagonal)
    (hcut : N ^ 2 < h * r) : allocatedSquarefreeCoefficient N α z r = 0 := by
  unfold allocatedSquarefreeCoefficient
  apply Finset.sum_eq_zero
  intro t ht
  have hnot : ¬ (t.1.Coprime t.2 ∧ z.1 * t.1 ≤ N ∧ z.2 * t.2 ≤ N) := by
    rintro ⟨hc, hm, hn⟩
    have hbound : (z.1 * t.1) * (z.2 * t.2) ≤ N ^ 2 := by
      simpa only [pow_two] using Nat.mul_le_mul hm hn
    have he : (z.1 * t.1) * (z.2 * t.2) = h * r := by
      rw [← (Nat.mem_divisorsAntidiagonal.mp hz).1,
        ← (Nat.mem_divisorsAntidiagonal.mp ht).1]
      ring
    omega
  exact ite_eq_right hnot

theorem polynomial_product_index_allocation (a b : ℤ) (N : ℕ) (α : ℕ → ℂ)
    {h r : ℕ} [NeZero r] (hc : h.Coprime r) (hr : Squarefree r) (hr6 : r.Coprime 6) :
    (∑ v ∈ (h * r).divisorsAntidiagonal,
      if v.1 ≤ N ∧ v.2 ≤ N then
        α v.1 * conj (α v.2) *
          ((formalCoefficient0 a b v.1 * formalCoefficient0 a b v.2 : ℝ) : ℂ) /
            (Real.sqrt (h * r : ℕ) : ℂ) else 0) =
      ∑ z ∈ h.divisorsAntidiagonal,
        ((((h.divisors.card : ℝ) ^ 2) : ℂ) / (Real.sqrt h : ℂ)) *
          formalPairResidueWeight h z (a : ZMod (formalCoefficientPeriodNat h))
            (b : ZMod (formalCoefficientPeriodNat h)) *
              (allocatedSquarefreeCoefficient N α z r *
                jacobiCubicCoefficient r (a : ZMod r) (b : ZMod r) / (Real.sqrt r : ℂ)) := by
  rw [sum_divisor_pair_allocation hc]
  apply Finset.sum_congr rfl
  intro z hz
  let H : ℂ := ((((h.divisors.card : ℝ) ^ 2) : ℂ) / (Real.sqrt h : ℂ)) *
    formalPairResidueWeight h z (a : ZMod (formalCoefficientPeriodNat h))
      (b : ZMod (formalCoefficientPeriodNat h))
  let L : ℂ := jacobiCubicCoefficient r (a : ZMod r) (b : ZMod r) / (Real.sqrt r : ℂ)
  have he (t : ℕ × ℕ) (ht : t ∈ r.divisorsAntidiagonal) :
      (if z.1 * t.1 ≤ N ∧ z.2 * t.2 ≤ N then
        α (z.1 * t.1) * conj (α (z.2 * t.2)) *
          ((formalCoefficient0 a b (z.1 * t.1) * formalCoefficient0 a b (z.2 * t.2) : ℝ) : ℂ) /
            (Real.sqrt (h * r : ℕ) : ℂ) else 0) =
      (if t.1.Coprime t.2 ∧ z.1 * t.1 ≤ N ∧ z.2 * t.2 ≤ N
        then α (z.1 * t.1) * conj (α (z.2 * t.2)) else 0) * (H * L) := by
    have hct : t.1.Coprime t.2 := Nat.coprime_of_squarefree_mul
      ((Nat.mem_divisorsAntidiagonal.mp ht).1.symm ▸ hr)
    by_cases hcut : z.1 * t.1 ≤ N ∧ z.2 * t.2 ≤ N
    · rw [ite_eq_left hcut, ite_eq_left ⟨hct, hcut⟩]
      rw [mul_div_assoc, formalPairCentralCoefficient_eq a b hc hr hr6 hz ht]
    · have hnot : ¬ (t.1.Coprime t.2 ∧ z.1 * t.1 ≤ N ∧ z.2 * t.2 ≤ N) :=
        fun h => hcut h.2
      simp only [ite_eq_right hcut, ite_eq_right hnot, zero_mul]
  calc
    _ = ∑ t ∈ r.divisorsAntidiagonal,
        (if t.1.Coprime t.2 ∧ z.1 * t.1 ≤ N ∧ z.2 * t.2 ≤ N
          then α (z.1 * t.1) * conj (α (z.2 * t.2)) else 0) * (H * L) :=
      Finset.sum_congr rfl he
    _ = allocatedSquarefreeCoefficient N α z r * (H * L) := by
      rw [← Finset.sum_mul]
      rfl
    _ = _ := by dsimp [H, L]; ring

/-- The complete polynomial square now uses the actual head allocations,
the actual periodic weights and the model-independent squarefree sequences. -/
theorem formalWeightedPolynomial_norm_sq_eq_allocations (a b : ℤ) (N : ℕ) (α : ℕ → ℂ) :
    ((‖formalWeightedPolynomial a b N α‖ ^ 2 : ℝ) : ℂ) =
      ∑ k ∈ Finset.Icc 1 (N ^ 2),
        ∑ z ∈ (smallPrimePart k * powerfulPart k).divisorsAntidiagonal,
          (((((smallPrimePart k * powerfulPart k).divisors.card : ℝ) ^ 2) : ℂ) /
              (Real.sqrt (smallPrimePart k * powerfulPart k : ℕ) : ℂ)) *
            formalPairResidueWeight (smallPrimePart k * powerfulPart k) z
              (a : ZMod (formalCoefficientPeriodNat (smallPrimePart k * powerfulPart k)))
              (b : ZMod (formalCoefficientPeriodNat (smallPrimePart k * powerfulPart k))) *
                (allocatedSquarefreeCoefficient N α z (squarefreePart k) *
                  jacobiCubicCoefficient (squarefreePart k)
                    (a : ZMod (squarefreePart k)) (b : ZMod (squarefreePart k)) /
                      (Real.sqrt (squarefreePart k) : ℂ)) := by
  rw [formalWeightedPolynomial_norm_sq_eq_product_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk0 : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
  have he := polynomial_product_index_allocation a b N α
    (coefficient_head_coprime_squarefreePart hk0)
    (squarefreePart_squarefree k) (squarefreePart_coprime_six hk0)
  simpa only [powerful_index_decomposition hk0] using he

#print axioms sum_pair_box_by_product
#print axioms formalWeightedPolynomial
#print axioms formalWeightedPolynomial_norm_sq_eq_pair_sum
#print axioms formalWeightedPolynomial_norm_sq_eq_product_sum
#print axioms allocatedSquarefreeCoefficient
#print axioms allocatedSquarefreeCoefficient_norm_le
#print axioms allocatedSquarefreeCoefficient_zero_of_cutoff
#print axioms polynomial_product_index_allocation
#print axioms formalWeightedPolynomial_norm_sq_eq_allocations

end EllipticFirstMoment
