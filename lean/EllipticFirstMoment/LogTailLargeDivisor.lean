import EllipticFirstMoment.LogTailNormEquation
import EllipticFirstMoment.LogDivisorMeanInput
import EllipticFirstMoment.TailLargeDivisor

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace EllipticFirstMoment

open scoped BigOperators

/-- The actual large-square-divisor count, retaining logarithms.
The arithmetic norm-equation count is proved, not an input. -/
theorem log_tail_large_square_divisor_bound (hdivisor : LogDivisorMeanInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ A : ℝ, 1 ≤ A →
      ∀ Z : ℝ, 0 < Z → ∀ s : Finset (ℤ × ℤ),
      (∀ ab ∈ s, ab.1 ≠ 0) →
      (∀ ab ∈ s, 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0) →
      (∀ ab ∈ s, |(ab.1 : ℝ)| ≤ A) →
      (∀ ab ∈ s, |(ab.1 : ℝ)| ^ 3 ≤ Y) →
      (∀ ab ∈ s, |(ab.2 : ℝ)| ≤ Real.sqrt Y) →
      (∀ ab ∈ s, ∃ r : ℤ, Z < (r : ℝ) ∧
        r ^ 2 ∣ 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2) →
      (s.card : ℝ) ≤ C * A * (Y / Z ^ 2) *
        (1 + Real.log A) ^ 3 * (1 + Real.log Y) := by
  classical
  obtain ⟨C₀, hC₀, hnorm⟩ := log_tail_norm_equation_bound
  obtain ⟨Cτ, hCτ, htau⟩ := hdivisor.cube_sum 108 (by norm_num)
  refine ⟨62 * C₀ * Cτ, by positivity, ?_⟩
  intro Y hY A hA Z hZ s ha0 hF0 haA haY hb hdiv
  have hY0 : 0 ≤ Y := by linarith
  have hlogY : 0 ≤ Real.log Y := Real.log_nonneg hY
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
  have hsqrt : Real.sqrt Y ≤ Y := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨hY0, by nlinarith⟩
  let f : ℤ × ℤ → ℤ × ℤ := fun ab =>
    (ab.1, integerSquarefreePart (4 * ab.1 ^ 3 + 27 * ab.2 ^ 2))
  let g : ℤ × ℤ → ℤ × ℤ := fun ab =>
    (ab.2, integerSquareRootPart (4 * ab.1 ^ 3 + 27 * ab.2 ^ 2))
  let S := s.image Prod.fst
  let L := s.image (fun ab => (f ab).2)
  let weight : ℤ × ℤ → ℝ := fun al =>
    C₀ * (108 * al.1.natAbs ^ 3).divisors.card * (1 + Real.log Y)
  have hw0 (al : ℤ × ℤ) : 0 ≤ weight al := by dsimp [weight]; positivity
  have hfiber (al : ℤ × ℤ) (hal : al ∈ s.image f) :
      ((s.filter (fun ab => f ab = al)).card : ℝ) ≤ weight al := by
    obtain ⟨ab₀, hab₀, hal₀⟩ := Finset.mem_image.mp hal
    have ha₀ : al.1 ≠ 0 := by rw [← hal₀]; exact ha0 ab₀ hab₀
    have hs₀ : Squarefree al.2 := by
      rw [← hal₀]
      exact integerSquarefreePart_squarefree _
    have hY₀ : |(al.1 : ℝ)| ^ 3 ≤ Y ^ 2 := by
      rw [← hal₀]
      exact (haY ab₀ hab₀).trans (by nlinarith)
    let t := s.filter (fun ab => f ab = al)
    have hat (ab : ℤ × ℤ) (hab : ab ∈ t) : ab.1 = al.1 := by
      simpa only [f] using congrArg Prod.fst (Finset.mem_filter.mp hab).2
    have helt (ab : ℤ × ℤ) (hab : ab ∈ t) :
        integerSquarefreePart (4 * ab.1 ^ 3 + 27 * ab.2 ^ 2) = al.2 := by
      simpa only [f] using congrArg Prod.snd (Finset.mem_filter.mp hab).2
    have hginj : Set.InjOn g (↑t : Set (ℤ × ℤ)) := by
      intro ab hab cd hcd heq
      exact Prod.ext ((hat ab hab).trans (hat cd hcd).symm) (congrArg Prod.fst heq)
    have hcount := hnorm Y hY al.1 al.2 ha₀ hs₀ hY₀ (t.image g)
      (by
        intro bq hbq
        obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hbq
        change 4 * al.1 ^ 3 + 27 * ab.2 ^ 2 =
          al.2 * integerSquareRootPart (4 * ab.1 ^ 3 + 27 * ab.2 ^ 2) ^ 2
        rw [← hat ab hab, ← helt ab hab]
        exact (integerSquarefreePart_mul_sq _).symm)
      (by
        intro bq hbq
        obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hbq
        exact (hb ab (Finset.mem_filter.mp hab).1).trans hsqrt)
    rwa [Finset.card_image_of_injOn hginj] at hcount
  have hellCard : (L.card : ℝ) ≤ 2 * (31 * Y / Z ^ 2) := by
    apply integer_box_card_nonzero_le (by positivity)
    · intro ell hell
      obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hell
      exact (integerSquarefreePart_squarefree _).ne_zero
    · intro ell hell
      obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hell
      obtain ⟨r, hrZ, hrdvd⟩ := hdiv ab hab
      exact integerSquarefreePart_abs_le_of_large_square_divisor
        (hF0 ab hab) hrdvd hZ hrZ
        (cubic_discriminant_abs_le (haY ab hab) (hb ab hab) hY0)
  have hsub : s.image f ⊆ S ×ˢ L := by
    intro al hal
    obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hal
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨ab, hab, rfl⟩,
      Finset.mem_image.mpr ⟨ab, hab, rfl⟩⟩
  have hsumτ := htau A hA S (by
    intro a ha
    obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨ha0 ab hab, haA ab hab⟩)
  have hsumweight : (∑ al ∈ S ×ˢ L, weight al) =
      (L.card : ℝ) * C₀ * (1 + Real.log Y) *
        (∑ a ∈ S, ((108 * a.natAbs ^ 3).divisors.card : ℝ)) := by
    rw [Finset.sum_product]
    simp only [weight, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  calc
    (s.card : ℝ) = ∑ al ∈ s.image f,
        ((s.filter (fun ab => f ab = al)).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_image f s
    _ ≤ ∑ al ∈ s.image f, weight al := Finset.sum_le_sum hfiber
    _ ≤ ∑ al ∈ S ×ˢ L, weight al :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun al _ _ => hw0 al)
    _ = (L.card : ℝ) * C₀ * (1 + Real.log Y) *
        (∑ a ∈ S, ((108 * a.natAbs ^ 3).divisors.card : ℝ)) := hsumweight
    _ ≤ (2 * (31 * Y / Z ^ 2)) * C₀ * (1 + Real.log Y) *
        (Cτ * A * (1 + Real.log A) ^ 3) := by
      apply mul_le_mul _ hsumτ (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
        (by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hellCard hC₀.le) (by positivity)
    _ = (62 * C₀ * Cτ) * A * (Y / Z ^ 2) *
        (1 + Real.log A) ^ 3 * (1 + Real.log Y) := by ring

#print axioms log_tail_large_square_divisor_bound

end EllipticFirstMoment
