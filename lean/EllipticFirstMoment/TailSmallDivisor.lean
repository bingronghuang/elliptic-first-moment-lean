import EllipticFirstMoment.IntegerResidueBox
import EllipticFirstMoment.GcdBox
import EllipticFirstMoment.ReciprocalSquareTail
import EllipticFirstMoment.DivisorGrowth

namespace EllipticFirstMoment

/-- The fixed-square-divisor box estimate, with the actual polynomial
congruence and both coefficient fibers counted. -/
theorem tail_fixed_square_divisor_box_le {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (r : ℕ) (hrs : Squarefree r) (hr6 : r.Coprime 6) (s : Finset (ℤ × ℤ))
    (ha0 : ∀ ab ∈ s, ab.1 ≠ 0)
    (haA : ∀ ab ∈ s, |(ab.1 : ℝ)| ≤ A)
    (hbB : ∀ ab ∈ s, |(ab.2 : ℝ)| ≤ B)
    (hdiv : ∀ ab ∈ s, (r : ℤ) ^ 2 ∣ 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2) :
    (s.card : ℝ) ≤ 2 * A * (r.divisors.card : ℝ) ^ 2 * (2 * B / (r : ℝ) ^ 2 + 1) := by
  classical
  let k : ℝ := 2 * B / (r : ℝ) ^ 2 + 1
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hrpos : 0 < r ^ 2 := pow_pos (Nat.pos_of_ne_zero hrs.ne_zero) _
  have hfiber (a : ℤ) (_ : a ∈ s.image Prod.fst) :
      ((s.filter (fun ab => ab.1 = a)).card : ℝ) ≤
        (r.divisors.card : ℝ) * (a.natAbs.gcd r : ℝ) * k := by
    let t := s.filter (fun ab => ab.1 = a)
    have hat (ab : ℤ × ℤ) (hab : ab ∈ t) : ab.1 = a := (Finset.mem_filter.mp hab).2
    have hinj : Set.InjOn Prod.snd (↑t : Set (ℤ × ℤ)) := by
      intro ab hab cd hcd h
      exact Prod.ext ((hat ab hab).trans (hat cd hcd).symm) h
    have hc := tail_fixed_a_residue_box_le hB (r ^ 2) hrpos a (t.image Prod.snd)
      (by
        intro b hb
        obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hb
        exact hbB ab (Finset.mem_filter.mp hab).1)
      (by
        intro b hb
        obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hb
        simpa only [Nat.cast_pow, ← hat ab hab] using hdiv ab (Finset.mem_filter.mp hab).1)
    rw [Finset.card_image_of_injOn hinj] at hc
    have hrho : (tailResidueRootCount (r ^ 2) a : ℝ) ≤
        (r.divisors.card : ℝ) * (a.natAbs.gcd r : ℝ) := by
      exact_mod_cast tailResidueRootCount_squarefree_le r a hrs hr6
    have hc' : (t.card : ℝ) ≤ (tailResidueRootCount (r ^ 2) a : ℝ) * k := by
      simpa only [Nat.cast_pow] using hc
    exact hc'.trans (mul_le_mul_of_nonneg_right hrho hk)
  have hgcd := sum_gcd_integer_box_le hA r hrs.ne_zero (s.image Prod.fst)
    (by
      intro a ha
      obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp ha
      exact ha0 ab hab)
    (by
      intro a ha
      obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp ha
      exact haA ab hab)
  calc
    (s.card : ℝ) = ∑ a ∈ s.image Prod.fst, ((s.filter (fun ab => ab.1 = a)).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_image Prod.fst s
    _ ≤ ∑ a ∈ s.image Prod.fst, (r.divisors.card : ℝ) * (a.natAbs.gcd r : ℝ) * k :=
      Finset.sum_le_sum hfiber
    _ = ((r.divisors.card : ℝ) * k) * (∑ a ∈ s.image Prod.fst, (a.natAbs.gcd r : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ ≤ ((r.divisors.card : ℝ) * k) * (2 * A * r.divisors.card) :=
      mul_le_mul_of_nonneg_left hgcd (mul_nonneg (Nat.cast_nonneg _) hk)
    _ = 2 * A * (r.divisors.card : ℝ) ^ 2 * (2 * B / (r : ℝ) ^ 2 + 1) := by dsimp [k]; ring

/-- The full sum over the small square divisors, with a constant uniform in all box parameters. -/
theorem tail_small_divisor_sum_le {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ A B T Z : ℝ,
      0 ≤ A → 0 ≤ B → 1 ≤ T → 0 ≤ Z → Z ≤ Y →
      ∀ R : Finset ℕ,
      (∀ r ∈ R, T < (r : ℝ) ∧ (r : ℝ) ≤ Z ∧ Squarefree r ∧ r.Coprime 6) →
      ∀ s : Finset (ℤ × ℤ),
      (∀ ab ∈ s, ab.1 ≠ 0) →
      (∀ ab ∈ s, |(ab.1 : ℝ)| ≤ A) →
      (∀ ab ∈ s, |(ab.2 : ℝ)| ≤ B) →
      (∑ r ∈ R, ((s.filter (fun ab => (r : ℤ) ^ 2 ∣ 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2)).card : ℝ)) ≤
        C * Y ^ η * (A * B / T + A * Z) := by
  classical
  obtain ⟨C₀, hC₀, hgrowth⟩ := card_divisors_pow_subpolynomial 2 hη
  refine ⟨8 * C₀, by positivity, ?_⟩
  intro Y hY A B T Z hA hB hT hZ hZY R hR s ha0 haA hbB
  have hRpos (r : ℕ) (hr : r ∈ R) : 0 < r := by
    have hrR := (hR r hr).1
    have : (0 : ℝ) < r := by linarith
    exact_mod_cast this
  have htau (r : ℕ) (hr : r ∈ R) : (r.divisors.card : ℝ) ^ 2 ≤ C₀ * Y ^ η := by
    exact (hgrowth r (hRpos r hr)).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) ((hR r hr).2.1.trans hZY) hη.le) hC₀.le)
  have hfixed (r : ℕ) (hr : r ∈ R) :
      ((s.filter (fun ab => (r : ℤ) ^ 2 ∣ 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2)).card : ℝ) ≤
        2 * A * (C₀ * Y ^ η) * (2 * B / (r : ℝ) ^ 2 + 1) := by
    have hc := tail_fixed_square_divisor_box_le hA hB r (hR r hr).2.2.1 (hR r hr).2.2.2
      (s.filter (fun ab => (r : ℤ) ^ 2 ∣ 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2))
      (fun ab hab => ha0 ab (Finset.mem_filter.mp hab).1)
      (fun ab hab => haA ab (Finset.mem_filter.mp hab).1)
      (fun ab hab => hbB ab (Finset.mem_filter.mp hab).1)
      (fun _ hab => (Finset.mem_filter.mp hab).2)
    exact hc.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (htau r hr) (by positivity)) (by positivity))
  have hsum := sum_reciprocal_square_tail_le R hT (fun r hr => (hR r hr).1)
  have hcard := nat_positive_interval_card_le R hZ hRpos (fun r hr => (hR r hr).2.1)
  have hC : 0 ≤ 2 * A * (C₀ * Y ^ η) := by positivity
  calc
    (∑ r ∈ R, ((s.filter (fun ab => (r : ℤ) ^ 2 ∣ 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2)).card : ℝ)) ≤
        ∑ r ∈ R, 2 * A * (C₀ * Y ^ η) * (2 * B / (r : ℝ) ^ 2 + 1) :=
      Finset.sum_le_sum hfixed
    _ = (2 * A * (C₀ * Y ^ η)) *
        (2 * B * (∑ r ∈ R, ((r : ℝ) ^ 2)⁻¹) + R.card) := by
      simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, div_eq_mul_inv,
        mul_assoc, mul_one, Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ (2 * A * (C₀ * Y ^ η)) * (2 * B * (2 / T) + Z) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hsum (by positivity)) hcard) hC
    _ ≤ (2 * A * (C₀ * Y ^ η)) * (4 * (B / T + Z)) := by
      apply mul_le_mul_of_nonneg_left _ hC
      have heq : 2 * B * (2 / T) = 4 * (B / T) := by ring
      rw [heq]
      nlinarith
    _ = (8 * C₀) * Y ^ η * (A * B / T + A * Z) := by ring

end EllipticFirstMoment
