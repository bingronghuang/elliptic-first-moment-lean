import EllipticFirstMoment.IntegerBox
import Mathlib.NumberTheory.Divisors

namespace EllipticFirstMoment

/-- Nonzero integer multiples in a real interval, without an additive error. -/
theorem integer_multiple_box_card_le {A : ℝ} (hA : 0 ≤ A) (g : ℕ) (hg : 0 < g)
    (s : Finset ℤ) (hzero : ∀ a ∈ s, a ≠ 0)
    (hbox : ∀ a ∈ s, |(a : ℝ)| ≤ A) (hdvd : ∀ a ∈ s, (g : ℤ) ∣ a) :
    (s.card : ℝ) ≤ 2 * A / g := by
  classical
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hmul (a : ℤ) (ha : a ∈ s) : a / (g : ℤ) * g = a := Int.ediv_mul_cancel (hdvd a ha)
  have hinj : Set.InjOn (fun a : ℤ => a / (g : ℤ)) (↑s : Set ℤ) := by
    intro a ha b hb h
    have hm := congrArg (fun z : ℤ => z * (g : ℤ)) h
    simpa only [hmul a ha, hmul b hb] using hm
  have hcard := integer_box_card_nonzero_le (div_nonneg hA hgR.le)
    (s.image (fun a : ℤ => a / (g : ℤ)))
    (by
      intro q hq
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
      intro hz
      have hm := hmul a ha
      rw [hz, zero_mul] at hm
      exact hzero a ha hm.symm)
    (by
      intro q hq
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
      apply (le_div_iff₀ hgR).mpr
      have hm := congrArg (fun z : ℤ => |(z : ℝ)|) (hmul a ha)
      simp only [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg hgR.le] at hm
      rw [hm]
      exact hbox a ha)
  rw [Finset.card_image_of_injOn hinj] at hcard
  simpa only [mul_div_assoc] using hcard

/-- The gcd sum required by the small square-divisor estimate. -/
theorem sum_gcd_integer_box_le {A : ℝ} (hA : 0 ≤ A) (r : ℕ) (hr : r ≠ 0)
    (s : Finset ℤ) (hzero : ∀ a ∈ s, a ≠ 0) (hbox : ∀ a ∈ s, |(a : ℝ)| ≤ A) :
    (∑ a ∈ s, (a.natAbs.gcd r : ℝ)) ≤ 2 * A * r.divisors.card := by
  classical
  have hterm (a : ℤ) : (a.natAbs.gcd r : ℝ) ≤
      ∑ g ∈ r.divisors, if (g : ℤ) ∣ a then (g : ℝ) else 0 := by
    have hgr : a.natAbs.gcd r ∈ r.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hr⟩
    have hga : (a.natAbs.gcd r : ℤ) ∣ a := by
      apply Int.natAbs_dvd_natAbs.mp
      simpa only [Int.natAbs_natCast] using Nat.gcd_dvd_left a.natAbs r
    have h := Finset.single_le_sum (s := r.divisors)
      (f := fun g : ℕ => if (g : ℤ) ∣ a then (g : ℝ) else 0)
      (fun g _ => by split_ifs <;> positivity) hgr
    simpa [hga] using h
  have hgterm (g : ℕ) (hg : g ∈ r.divisors) :
      (∑ a ∈ s, if (g : ℤ) ∣ a then (g : ℝ) else 0) ≤ 2 * A := by
    have hgpos : 0 < g := Nat.pos_of_mem_divisors hg
    have hgR : (0 : ℝ) < g := by exact_mod_cast hgpos
    have hc := integer_multiple_box_card_le hA g hgpos
      (s.filter (fun a => (g : ℤ) ∣ a))
      (fun a ha => hzero a (Finset.mem_filter.mp ha).1)
      (fun a ha => hbox a (Finset.mem_filter.mp ha).1)
      (fun _ ha => (Finset.mem_filter.mp ha).2)
    have hm := mul_le_mul_of_nonneg_right hc hgR.le
    rw [div_mul_cancel₀ _ hgR.ne'] at hm
    simpa only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] using hm
  calc
    (∑ a ∈ s, (a.natAbs.gcd r : ℝ)) ≤
        ∑ a ∈ s, ∑ g ∈ r.divisors, if (g : ℤ) ∣ a then (g : ℝ) else 0 :=
      Finset.sum_le_sum (fun a _ => hterm a)
    _ = ∑ g ∈ r.divisors, ∑ a ∈ s, if (g : ℤ) ∣ a then (g : ℝ) else 0 :=
      Finset.sum_comm
    _ ≤ ∑ _ ∈ r.divisors, 2 * A := Finset.sum_le_sum hgterm
    _ = 2 * A * r.divisors.card := by simp [mul_comm]

end EllipticFirstMoment
