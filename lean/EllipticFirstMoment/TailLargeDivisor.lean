import EllipticFirstMoment.SignedSquarefreeDecomposition
import EllipticFirstMoment.IntegerBox

namespace EllipticFirstMoment

/-- The large square-divisor estimate used in the conductor tail.  The
nonsingularity condition is explicit. The divisor need not be squarefree. -/
theorem tail_large_square_divisor_bound {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ A : ℝ, 0 ≤ A → ∀ Z : ℝ, 0 < Z →
      ∀ s : Finset (ℤ × ℤ),
      (∀ ab ∈ s, ab.1 ≠ 0) →
      (∀ ab ∈ s, 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0) →
      (∀ ab ∈ s, |(ab.1 : ℝ)| ≤ A) →
      (∀ ab ∈ s, |(ab.1 : ℝ)| ^ 3 ≤ Y) →
      (∀ ab ∈ s, |(ab.2 : ℝ)| ≤ Real.sqrt Y) →
      (∀ ab ∈ s, ∃ r : ℤ, Z < (r : ℝ) ∧
        r ^ 2 ∣ 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2) →
      (s.card : ℝ) ≤ C * A * (Y / Z ^ 2) * Y ^ η := by
  classical
  obtain ⟨C₀, hC₀, hnorm⟩ := tail_norm_equation_height hη
  refine ⟨124 * C₀, by positivity, ?_⟩
  intro Y hY A hA Z hZ s ha0 hF0 haA haY hb hdiv
  let f : ℤ × ℤ → ℤ × ℤ := fun ab =>
    (ab.1, integerSquarefreePart (4 * ab.1 ^ 3 + 27 * ab.2 ^ 2))
  let g : ℤ × ℤ → ℤ × ℤ := fun ab =>
    (ab.2, integerSquareRootPart (4 * ab.1 ^ 3 + 27 * ab.2 ^ 2))
  have hfiber (al : ℤ × ℤ) (hal : al ∈ s.image f) :
      ((s.filter (fun ab => f ab = al)).card : ℝ) ≤ C₀ * Y ^ η := by
    obtain ⟨ab₀, hab₀, hal₀⟩ := Finset.mem_image.mp hal
    have ha₀ : al.1 ≠ 0 := by
      rw [← hal₀]
      exact ha0 ab₀ hab₀
    have hs₀ : Squarefree al.2 := by
      rw [← hal₀]
      exact integerSquarefreePart_squarefree _
    have hY₀ : |(al.1 : ℝ)| ^ 3 ≤ Y := by
      rw [← hal₀]
      exact haY ab₀ hab₀
    let t := s.filter (fun ab => f ab = al)
    have hat (ab : ℤ × ℤ) (hab : ab ∈ t) : ab.1 = al.1 := by
      simpa only [f] using congrArg Prod.fst (Finset.mem_filter.mp hab).2
    have helt (ab : ℤ × ℤ) (hab : ab ∈ t) :
        integerSquarefreePart (4 * ab.1 ^ 3 + 27 * ab.2 ^ 2) = al.2 := by
      simpa only [f] using congrArg Prod.snd (Finset.mem_filter.mp hab).2
    have hginj : Set.InjOn g (↑t : Set (ℤ × ℤ)) := by
      intro ab hab cd hcd heq
      apply Prod.ext
      · exact (hat ab hab).trans (hat cd hcd).symm
      · exact congrArg Prod.fst heq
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
        exact hb ab (Finset.mem_filter.mp hab).1)
    rwa [Finset.card_image_of_injOn hginj] at hcount
  have haCard : ((s.image Prod.fst).card : ℝ) ≤ 2 * A := by
    apply integer_box_card_nonzero_le hA
    · intro a ha
      obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp ha
      exact ha0 ab hab
    · intro a ha
      obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp ha
      exact haA ab hab
  have hellCard : ((s.image (fun ab => (f ab).2)).card : ℝ) ≤ 2 * (31 * Y / Z ^ 2) := by
    apply integer_box_card_nonzero_le (by positivity)
    · intro ell hell
      obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hell
      exact (integerSquarefreePart_squarefree _).ne_zero
    · intro ell hell
      obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hell
      obtain ⟨r, hrZ, hrdvd⟩ := hdiv ab hab
      exact integerSquarefreePart_abs_le_of_large_square_divisor
        (hF0 ab hab) hrdvd hZ hrZ
        (cubic_discriminant_abs_le (haY ab hab) (hb ab hab) (by linarith))
  have himage : ((s.image f).card : ℝ) ≤ 2 * A * (2 * (31 * Y / Z ^ 2)) := by
    have hsub : s.image f ⊆ (s.image Prod.fst) ×ˢ (s.image (fun ab => (f ab).2)) := by
      intro al hal
      obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hal
      exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨ab, hab, rfl⟩,
        Finset.mem_image.mpr ⟨ab, hab, rfl⟩⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_product] at hc
    have hcr : ((s.image f).card : ℝ) ≤
        ((s.image Prod.fst).card : ℝ) * ((s.image (fun ab => (f ab).2)).card : ℝ) := by
      exact_mod_cast hc
    exact hcr.trans (mul_le_mul haCard hellCard (by positivity) (by positivity))
  calc
    (s.card : ℝ) = ∑ al ∈ s.image f, ((s.filter (fun ab => f ab = al)).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_image f s
    _ ≤ ∑ _ ∈ s.image f, C₀ * Y ^ η := Finset.sum_le_sum hfiber
    _ = ((s.image f).card : ℝ) * (C₀ * Y ^ η) := by simp
    _ ≤ (2 * A * (2 * (31 * Y / Z ^ 2))) * (C₀ * Y ^ η) := by
      exact mul_le_mul_of_nonneg_right himage (by positivity)
    _ = (124 * C₀) * A * (Y / Z ^ 2) * Y ^ η := by ring

end EllipticFirstMoment
