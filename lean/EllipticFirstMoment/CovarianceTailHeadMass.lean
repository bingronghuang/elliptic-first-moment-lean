import EllipticFirstMoment.CovariancePowerfulMass

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# The four head masses in the covariance squarefree-tail estimate

Only the radical of the powerful part occurs in the period. The moved
squarefree part divides ell and is excluded from that radical. Removing
it increases the negative power of the head, so its entire finite sum
costs only a divisor count of ell. All divisor powers and that count are
then bounded using proved small-power estimates. No family estimate or
head-mass bound is an input. Development source awaiting compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

noncomputable def covarianceTailHeadWeight (u v : ℝ) (h : ℕ) : ℝ :=
  (((∏ p ∈ (powerfulPart h).primeFactors, p : ℕ) : ℝ)) ^ u * (h : ℝ) ^ (-v)

theorem covarianceTailHeadWeight_nonneg (u v : ℝ) (h : ℕ) :
    0 ≤ covarianceTailHeadWeight u v h := by unfold covarianceTailHeadWeight; positivity

theorem covarianceTailHeadWeight_le_head {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    {h : ℕ} (hh : 0 < h) :
    covarianceTailHeadWeight u v h ≤
      powerfulWeight u v (smallPrimePart h * powerfulPart h) := by
  let a := smallPrimePart h * powerfulPart h
  have ha : 0 < a := mul_pos (smallPrimePart_pos h) (powerfulPart_pos h)
  have hadiv : a ∣ h := ⟨squarefreePart h, (powerful_index_decomposition hh).symm⟩
  have hah : a ≤ h := Nat.le_of_dvd hh hadiv
  have hrad : (∏ p ∈ (powerfulPart h).primeFactors, p) ≤ ∏ p ∈ a.primeFactors, p := by
    apply Nat.le_of_dvd
    · exact Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
    · exact Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p)
        (Nat.primeFactors_mono (dvd_mul_left (powerfulPart h) (smallPrimePart h)) ha.ne')
  have hradR : (((∏ p ∈ (powerfulPart h).primeFactors, p : ℕ) : ℝ)) ≤
      (((∏ p ∈ a.primeFactors, p : ℕ) : ℝ)) := by exact_mod_cast hrad
  have hpower : (h : ℝ) ^ (-v) ≤ (a : ℝ) ^ (-v) :=
    Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr ha) (by exact_mod_cast hah) (neg_nonpos.mpr hv)
  unfold covarianceTailHeadWeight powerfulWeight
  exact mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) hradR hu) hpower
    (Real.rpow_nonneg (Nat.cast_nonneg h) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- All four raw weights have u+1 <= 2v. The arbitrary positive loss
handles the two boundary cases, with constants uniform over the actual
finite head support and over ell and its moved divisors. -/
theorem covariance_tail_head_mass_bound (k : ℕ) {u v η : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + 1 ≤ 2 * v) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ ell : ℕ, 0 < ell → ∀ K : ℝ, 0 < K →
      ∀ H : Finset ℕ,
      (∀ h ∈ H, 0 < h ∧ squarefreePart h ∣ ell ∧ (h : ℝ) ≤ K) →
      (∑ h ∈ H, (h.divisors.card : ℝ) ^ k * covarianceTailHeadWeight u v h) ≤
        C * (ell : ℝ) ^ η * K ^ η := by
  have hη2 : 0 < η / 2 := half_pos hη
  obtain ⟨C₀, hC₀, hτ⟩ := card_divisors_pow_subpolynomial k hη2
  obtain ⟨C₁, hC₁, hheads⟩ := headWeight_divisor_head_bound 0
    (u := u) (v := v) (δ := η / 2) hu hη2.le (by linarith)
  obtain ⟨C₂, hC₂, hdiv⟩ := card_divisors_subpolynomial hη
  refine ⟨C₀ * C₁ * C₂, mul_pos (mul_pos hC₀ hC₁) hC₂, ?_⟩
  intro ell hell K hK H hH
  let head : ℕ → ℕ := fun h => smallPrimePart h * powerfulPart h
  let f : ℕ → ℕ × ℕ := fun h => (squarefreePart h, head h)
  let T : Finset ℕ := H.image head
  have hhead (h : ℕ) (hh : h ∈ H) :
      0 < head h ∧ squarefreePart (head h) = 1 ∧ (head h : ℝ) ≤ K := by
    have hh0 := (hH h hh).1
    have hp := mul_pos (smallPrimePart_pos h) (powerfulPart_pos h)
    have hadiv : head h ∣ h := ⟨squarefreePart h, (powerful_index_decomposition hh0).symm⟩
    have hcast : (head h : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.le_of_dvd hh0 hadiv
    exact ⟨hp, squarefreePart_head_eq_one h,
      hcast.trans (hH h hh).2.2⟩
  have hT (a : ℕ) (ha : a ∈ T) :
      0 < a ∧ squarefreePart a = 1 ∧ (a : ℝ) ≤ K := by
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp ha
    exact hhead h hh
  have hsub : H.image f ⊆ ell.divisors.product T := by
    intro z hz
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨(hH h hh).2.1, hell.ne'⟩, Finset.mem_image.mpr ⟨h, hh, rfl⟩⟩
  have hheadsum : (∑ h ∈ H, covarianceTailHeadWeight u v h) ≤
      (ell.divisors.card : ℝ) * (C₁ * K ^ (η / 2)) := by
    calc
      _ ≤ ∑ h ∈ H, powerfulWeight u v (f h).2 :=
        Finset.sum_le_sum (fun h hh => covarianceTailHeadWeight_le_head hu hv (hH h hh).1)
      _ = ∑ z ∈ H.image f, powerfulWeight u v z.2 := by
        rw [Finset.sum_image]
        intro a ha b hb he
        exact covariance_head_coordinates_injective (hH a ha).1 (hH b hb).1 he
      _ ≤ ∑ z ∈ ell.divisors.product T, powerfulWeight u v z.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => powerfulWeight_nonneg u v z.2)
      _ = (ell.divisors.card : ℝ) * ∑ a ∈ T, powerfulWeight u v a := by
        simp only [Finset.product_eq_sprod, Finset.sum_product, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by simpa only [pow_zero, one_mul] using hheads K hK T hT) (Nat.cast_nonneg _)
  have hτK (h : ℕ) (hh : h ∈ H) : (h.divisors.card : ℝ) ^ k ≤ C₀ * K ^ (η / 2) :=
    (hτ h (hH h hh).1).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg h) (hH h hh).2.2 hη2.le) hC₀.le)
  have hpow : K ^ (η / 2) * K ^ (η / 2) = K ^ η := by
    rw [← Real.rpow_add hK]
    congr 1
    ring
  calc
    _ ≤ ∑ h ∈ H, (C₀ * K ^ (η / 2)) * covarianceTailHeadWeight u v h :=
      Finset.sum_le_sum (fun h hh => mul_le_mul_of_nonneg_right (hτK h hh)
        (covarianceTailHeadWeight_nonneg u v h))
    _ = (C₀ * K ^ (η / 2)) * ∑ h ∈ H, covarianceTailHeadWeight u v h :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (C₀ * K ^ (η / 2)) * ((ell.divisors.card : ℝ) * (C₁ * K ^ (η / 2))) :=
      mul_le_mul_of_nonneg_left hheadsum (by positivity)
    _ ≤ (C₀ * K ^ (η / 2)) * ((C₂ * (ell : ℝ) ^ η) * (C₁ * K ^ (η / 2))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hdiv ell hell) (by positivity)) (by positivity)
    _ = (C₀ * C₁ * C₂) * (ell : ℝ) ^ η * (K ^ (η / 2) * K ^ (η / 2)) := by ring
    _ = _ := by rw [hpow]

#print axioms covarianceTailHeadWeight
#print axioms covarianceTailHeadWeight_nonneg
#print axioms covarianceTailHeadWeight_le_head
#print axioms covariance_tail_head_mass_bound

end EllipticFirstMoment
