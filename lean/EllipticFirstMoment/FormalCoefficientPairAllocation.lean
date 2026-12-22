import EllipticFirstMoment.FormalCoefficientDecomposition

set_option autoImplicit false

/-! Exact allocation of a divisor pair between the coprime head and
squarefree tail of its product. The inverse is constructed using gcd;
allocation identities are proved, not fields of an assumed structure.
Development draft awaiting compilation. -/

namespace EllipticFirstMoment

open scoped BigOperators

def coefficientPairProduct (z : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ × ℕ :=
  (z.1.1 * z.2.1, z.1.2 * z.2.2)

def coefficientPairRecover (h r : ℕ) (z : ℕ × ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  ((z.1.gcd h, z.2.gcd h), (z.1.gcd r, z.2.gcd r))

theorem coefficientPairProduct_mem {h r : ℕ}
    {z : (ℕ × ℕ) × (ℕ × ℕ)}
    (hz : z ∈ h.divisorsAntidiagonal.product r.divisorsAntidiagonal) :
    coefficientPairProduct z ∈ (h * r).divisorsAntidiagonal := by
  obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hz
  obtain ⟨h1, hh⟩ := Nat.mem_divisorsAntidiagonal.mp hz1
  obtain ⟨h2, hr⟩ := Nat.mem_divisorsAntidiagonal.mp hz2
  apply Nat.mem_divisorsAntidiagonal.mpr
  refine ⟨?_, mul_ne_zero hh hr⟩
  dsimp [coefficientPairProduct]
  rw [← h1, ← h2]
  ring

theorem coefficientPairRecover_product {h r : ℕ} (hc : h.Coprime r)
    {z : (ℕ × ℕ) × (ℕ × ℕ)}
    (hz : z ∈ h.divisorsAntidiagonal.product r.divisorsAntidiagonal) :
    coefficientPairRecover h r (coefficientPairProduct z) = z := by
  rcases z with ⟨⟨a, b⟩, ⟨u, v⟩⟩
  obtain ⟨hab, huv⟩ := Finset.mem_product.mp hz
  have ha := (Nat.mem_divisors.mp (Nat.fst_mem_divisors_of_mem_antidiagonal hab)).1
  have hb := (Nat.mem_divisors.mp (Nat.snd_mem_divisors_of_mem_antidiagonal hab)).1
  have hu := (Nat.mem_divisors.mp (Nat.fst_mem_divisors_of_mem_antidiagonal huv)).1
  have hv := (Nat.mem_divisors.mp (Nat.snd_mem_divisors_of_mem_antidiagonal huv)).1
  have hbu : b.Coprime u := (hc.of_dvd_left hb).of_dvd_right hu
  have hav : a.Coprime v := (hc.of_dvd_left ha).of_dvd_right hv
  have hhead := (Nat.mem_divisorsAntidiagonal.mp hab).1
  have htail := (Nat.mem_divisorsAntidiagonal.mp huv).1
  dsimp [coefficientPairRecover, coefficientPairProduct]
  apply Prod.ext
  · apply Prod.ext
    · rw [← hhead, Nat.gcd_mul_left, hbu.symm.gcd_eq_one, mul_one]
    · rw [← hhead, mul_comm a b, Nat.gcd_mul_left, hav.symm.gcd_eq_one, mul_one]
  · apply Prod.ext
    · rw [← htail, mul_comm a u, Nat.gcd_mul_left, hav.gcd_eq_one, mul_one]
    · rw [← htail, mul_comm b v, mul_comm u v, Nat.gcd_mul_left,
        hbu.gcd_eq_one, mul_one]

theorem coefficientPairRecover_mem {h r : ℕ} (hc : h.Coprime r) {z : ℕ × ℕ}
    (hz : z ∈ (h * r).divisorsAntidiagonal) :
    coefficientPairRecover h r z ∈ h.divisorsAntidiagonal.product r.divisorsAntidiagonal := by
  obtain ⟨hzmul, hnz⟩ := Nat.mem_divisorsAntidiagonal.mp hz
  obtain ⟨hh, hr⟩ := mul_ne_zero_iff.mp hnz
  apply Finset.mem_product.mpr
  constructor
  · exact Nat.mem_divisorsAntidiagonal.mpr
      ⟨Nat.gcd_mul_gcd_of_coprime_of_mul_eq_mul hc hzmul, hh⟩
  · exact Nat.mem_divisorsAntidiagonal.mpr
      ⟨Nat.gcd_mul_gcd_of_coprime_of_mul_eq_mul hc.symm
        (hzmul.trans (mul_comm h r)), hr⟩

theorem coefficientPairProduct_recover {h r : ℕ} (hc : h.Coprime r) {z : ℕ × ℕ}
    (hz : z ∈ (h * r).divisorsAntidiagonal) :
    coefficientPairProduct (coefficientPairRecover h r z) = z := by
  have hzmul := (Nat.mem_divisorsAntidiagonal.mp hz).1
  apply Prod.ext
  · exact (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hc).mpr ⟨z.2, hzmul.symm⟩
  · apply (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hc).mpr
    exact ⟨z.1, hzmul.symm.trans (mul_comm z.1 z.2)⟩

/-- An exact finite-sum bijection; no inequality relaxes either index. -/
theorem sum_divisor_pair_allocation {R : Type*} [AddCommMonoid R]
    {h r : ℕ} (hc : h.Coprime r) (F : ℕ × ℕ → R) :
    (∑ z ∈ (h * r).divisorsAntidiagonal, F z) =
      ∑ z ∈ h.divisorsAntidiagonal, ∑ t ∈ r.divisorsAntidiagonal,
        F (z.1 * t.1, z.2 * t.2) := by
  calc
    _ = ∑ z ∈ h.divisorsAntidiagonal.product r.divisorsAntidiagonal,
        F (coefficientPairProduct z) := by
      symm
      apply Finset.sum_nbij coefficientPairProduct
      · exact fun z hz => coefficientPairProduct_mem hz
      · intro z hz w hw he
        calc
          z = coefficientPairRecover h r (coefficientPairProduct z) :=
            (coefficientPairRecover_product hc hz).symm
          _ = coefficientPairRecover h r (coefficientPairProduct w) := congrArg _ he
          _ = w := coefficientPairRecover_product hc hw
      · intro z hz
        exact ⟨coefficientPairRecover h r z, coefficientPairRecover_mem hc hz,
          coefficientPairProduct_recover hc hz⟩
      · intro z hz
        rfl
    _ = _ := by
      simp only [Finset.product_eq_sprod, Finset.sum_product, coefficientPairProduct]

theorem divisor_pair_allocation_card (h : ℕ) :
    h.divisorsAntidiagonal.card = h.divisors.card := by
  rw [← Nat.map_div_right_divisors, Finset.card_map]

/-- The canonical allocation for the actual two indices in the square. -/
noncomputable def actualCoefficientPairAllocation (m n : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  coefficientPairRecover (smallPrimePart (m * n) * powerfulPart (m * n))
    (squarefreePart (m * n)) (m, n)

theorem actualCoefficientPairAllocation_mem {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    actualCoefficientPairAllocation m n ∈
      (smallPrimePart (m * n) * powerfulPart (m * n)).divisorsAntidiagonal.product
        (squarefreePart (m * n)).divisorsAntidiagonal := by
  apply coefficientPairRecover_mem (coefficient_head_coprime_squarefreePart (mul_pos hm hn))
  rw [powerful_index_decomposition (mul_pos hm hn)]
  exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, (mul_pos hm hn).ne'⟩

theorem actualCoefficientPairAllocation_product {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    coefficientPairProduct (actualCoefficientPairAllocation m n) = (m, n) := by
  apply coefficientPairProduct_recover (coefficient_head_coprime_squarefreePart (mul_pos hm hn))
  rw [powerful_index_decomposition (mul_pos hm hn)]
  exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, (mul_pos hm hn).ne'⟩

theorem smallKappa_sq (a b : ℤ) : (SmallPrime.smallKappa a b : ℝ) ^ 2 =
    (SmallPrime.smallKappa a b : ℝ) := by
  unfold SmallPrime.smallKappa
  split_ifs <;> norm_num

noncomputable def formalPairHeadCoefficient (a b : ℤ) (m₀ n₀ : ℕ) : ℝ :=
  (SmallPrime.smallKappa a b : ℝ) *
    formalCoefficientModel a b m₀ * formalCoefficientModel a b n₀

/-- Common prime powers remain two separate coefficients in the head.
The squarefree tail has coprime factors, so only there may they be merged. -/
theorem formalCoefficient0_pair_allocation (a b : ℤ) {h r : ℕ}
    (hc : h.Coprime r) (hr : Squarefree r) {z t : ℕ × ℕ}
    (hz : z ∈ h.divisorsAntidiagonal) (ht : t ∈ r.divisorsAntidiagonal) :
    formalCoefficient0 a b (z.1 * t.1) * formalCoefficient0 a b (z.2 * t.2) =
      formalPairHeadCoefficient a b z.1 z.2 * formalCoefficientModel a b r := by
  have hz1 := (Nat.mem_divisors.mp (Nat.fst_mem_divisors_of_mem_antidiagonal hz)).1
  have hz2 := (Nat.mem_divisors.mp (Nat.snd_mem_divisors_of_mem_antidiagonal hz)).1
  have ht1 := (Nat.mem_divisors.mp (Nat.fst_mem_divisors_of_mem_antidiagonal ht)).1
  have ht2 := (Nat.mem_divisors.mp (Nat.snd_mem_divisors_of_mem_antidiagonal ht)).1
  have hc1 : z.1.Coprime t.1 := (hc.of_dvd_left hz1).of_dvd_right ht1
  have hc2 : z.2.Coprime t.2 := (hc.of_dvd_left hz2).of_dvd_right ht2
  have htprod := (Nat.mem_divisorsAntidiagonal.mp ht).1
  have hct : t.1.Coprime t.2 := Nat.coprime_of_squarefree_mul (htprod.symm ▸ hr)
  calc
    _ = (SmallPrime.smallKappa a b : ℝ) ^ 2 *
        (formalCoefficientModel a b z.1 * formalCoefficientModel a b z.2) *
          (formalCoefficientModel a b t.1 * formalCoefficientModel a b t.2) := by
      rw [formalCoefficient0, formalCoefficient0,
        (formalCoefficientModel_isMultiplicative a b).map_mul_of_coprime hc1,
        (formalCoefficientModel_isMultiplicative a b).map_mul_of_coprime hc2]
      ring
    _ = _ := by
      rw [smallKappa_sq, ← (formalCoefficientModel_isMultiplicative a b).map_mul_of_coprime hct,
        htprod]
      simp only [formalPairHeadCoefficient]
      ring

#print axioms coefficientPairProduct
#print axioms coefficientPairRecover
#print axioms coefficientPairProduct_mem
#print axioms coefficientPairRecover_product
#print axioms coefficientPairRecover_mem
#print axioms coefficientPairProduct_recover
#print axioms sum_divisor_pair_allocation
#print axioms divisor_pair_allocation_card
#print axioms actualCoefficientPairAllocation
#print axioms actualCoefficientPairAllocation_mem
#print axioms actualCoefficientPairAllocation_product
#print axioms smallKappa_sq
#print axioms formalPairHeadCoefficient
#print axioms formalCoefficient0_pair_allocation

end EllipticFirstMoment
