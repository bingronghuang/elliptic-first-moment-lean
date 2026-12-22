import EllipticFirstMoment.GcdBox
import EllipticFirstMoment.DivisorGrowth

/-! The signed frequency sum after the periodic Fourier L1 bound.
Static draft: not yet compiled or included in the root target. -/

namespace EllipticFirstMoment

theorem sum_sqrt_gcd_integer_box_le {A : ℝ} (hA : 0 ≤ A)
    (c : ℕ) (hc : c ≠ 0) (s : Finset ℤ)
    (hzero : ∀ k ∈ s, k ≠ 0) (hbox : ∀ k ∈ s, |(k : ℝ)| ≤ A) :
    (∑ k ∈ s, Real.sqrt (k.natAbs.gcd c)) ≤ 2 * A * c.divisors.card := by
  apply le_trans _ (sum_gcd_integer_box_le hA c hc s hzero hbox)
  apply Finset.sum_le_sum
  intro k _
  apply (Real.sqrt_le_left (Nat.cast_nonneg _)).mpr
  have hg : 0 < k.natAbs.gcd c := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hc)
  have hg₁ : (1 : ℝ) ≤ (k.natAbs.gcd c : ℝ) := by
    exact_mod_cast (show 1 ≤ k.natAbs.gcd c from hg)
  nlinarith

theorem periodic_fourier_gcd_frequency_sum {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℕ, 0 < c → ∀ K : ℝ, 0 ≤ K →
      ∀ s : Finset ℤ, (∀ k ∈ s, k ≠ 0) →
      (∀ k ∈ s, |(k : ℝ)| ≤ 2 * K) →
      (∑ k ∈ s, Real.sqrt (k.natAbs.gcd c)) ≤ C * K * (c : ℝ) ^ η := by
  obtain ⟨C₀, hC₀, hdiv⟩ := card_divisors_subpolynomial hη
  refine ⟨4 * C₀, by positivity, ?_⟩
  intro c hc K hK s hzero hbox
  calc
    _ ≤ 2 * (2 * K) * c.divisors.card :=
      sum_sqrt_gcd_integer_box_le (by positivity) c hc.ne' s hzero hbox
    _ ≤ 2 * (2 * K) * (C₀ * (c : ℝ) ^ η) :=
      mul_le_mul_of_nonneg_left (hdiv c hc) (by positivity)
    _ = _ := by ring

#print axioms sum_sqrt_gcd_integer_box_le
#print axioms periodic_fourier_gcd_frequency_sum

end EllipticFirstMoment
