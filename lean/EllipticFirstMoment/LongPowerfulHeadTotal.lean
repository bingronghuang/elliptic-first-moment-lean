import EllipticFirstMoment.PowerfulLargeHeadBound

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# The complete r=1 branch and its actual small-head main term

The original finite set of complete heads is split at a real S. The
small part is exactly the complete heads through floor(S), assuming
only floor(S)<=N. Small-head completion and the actual large-head bound
give all seven errors, with one finite family of input seminorms.
Source awaiting independent review and root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem primeTwistedHeadAverage_eq_small_add_large (hH : PrimeCubicHasseInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {d : ℕ} (hd : d.Prime) (β : ℕ → ℂ) (H : Finset ℕ) (S : ℝ) :
    primeTwistedHeadAverage w A B d β H =
      primeTwistedHeadAverage w A B d β (H.filter (fun h => (h : ℝ) ≤ S)) +
      primeTwistedHeadAverage w A B d β (H.filter (fun h => ¬ (h : ℝ) ≤ S)) := by
  rw [primeTwistedHeadAverage_eq_sum hH w hA hB hd β H,
    primeTwistedHeadAverage_eq_sum hH w hA hB hd β (H.filter (fun h => (h : ℝ) ≤ S)),
    primeTwistedHeadAverage_eq_sum hH w hA hB hd β (H.filter (fun h => ¬ (h : ℝ) ≤ S))]
  exact (Finset.sum_filter_add_sum_filter_not H (fun h => (h : ℝ) ≤ S) _).symm

theorem completeHead_small_filter_eq {S : ℝ} (hS : 0 ≤ S) {N : ℕ}
    (hSN : ⌊S⌋₊ ≤ N) :
    ((Finset.Icc 1 N).filter (fun h => squarefreePart h = 1)).filter
        (fun h : ℕ => (h : ℝ) ≤ S) =
      (Finset.Icc 1 ⌊S⌋₊).filter (fun h => squarefreePart h = 1) := by
  ext h
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hh1, hhN⟩, hr⟩, hhS⟩
    exact ⟨⟨hh1, (Nat.le_floor_iff hS).mpr hhS⟩, hr⟩
  · rintro ⟨⟨hh1, hhS⟩, hr⟩
    exact ⟨⟨⟨hh1, hhS.trans hSN⟩, hr⟩, (Nat.le_floor_iff hS).mp hhS⟩

noncomputable def longPowerfulHeadError (d A B N S δ η : ℝ) : ℝ :=
  d * S ^ (1 / 2 + η) / A + d * S ^ (1 / 2 + η) / B +
    d ^ 2 * S ^ (1 + η) / (A * B) +
    (S ^ (-δ) + (1 / A) * N ^ η +
      (d * N ^ (1 / 2 + η) / B + d ^ 2 * N ^ (1 + η) / (A * B)))

theorem primeTwistedHeadAverage_small_mean_bound
    (poisson : StandardPoissonTwo) (hH : PrimeCubicHasseInput) {δ η : ℝ}
    (hδ : 0 ≤ δ) (hδmax : δ < 1 / 6) (hη : 0 < η) :
    ∃ U : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ K A B S : ℝ,
      0 ≤ K → 1 ≤ A → 1 ≤ B → 0 < S →
      (∀ z, w z ≠ 0 → |z.1| ≤ K ∧ |z.2| ≤ K) →
      ∀ d : ℕ, ∀ hd : d.Prime, 3 < d → ∀ N : ℕ, 0 < N → ⌊S⌋₊ ≤ N →
      ∀ β : ℕ → ℂ, (∀ h, ‖β h‖ ≤ 1) →
      ‖primeTwistedHeadAverage w A B d β
          ((Finset.Icc 1 N).filter (fun h => squarefreePart h = 1)) -
        fourierTwo w 0 0 *
          (∑ h ∈ (Finset.Icc 1 ⌊S⌋₊).filter (fun h => squarefreePart h = 1),
            β h * (primeTwistedFirstMeanActualAverage d hd h : ℂ) / (Real.sqrt h : ℂ))‖ ≤
        C * (2 * K + 1) ^ 2 * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          longPowerfulHeadError d A B N S δ η := by
  obtain ⟨U₁, C₁, hC₁, hsmall⟩ := primeTwistedSmallHead_completion_bound poisson hH hη
  obtain ⟨U₂, C₂, hC₂, hlarge⟩ := primeTwistedHeadAverage_large_bound poisson hH hδ hδmax hη
  let U := insert (0, 0) (U₁ ∪ U₂)
  let C := C₁ + 2 * C₂
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨U, C, hC, ?_⟩
  intro w K A B S hK hA hB hS hsupport d hd hd3 N hN hSN β hβ
  let H := (Finset.Icc 1 N).filter (fun h => squarefreePart h = 1)
  let H₁ := (Finset.Icc 1 ⌊S⌋₊).filter (fun h => squarefreePart h = 1)
  let H₂ : Finset ℕ := H.filter (fun h : ℕ => ¬ (h : ℝ) ≤ S)
  let main : ℂ := fourierTwo w 0 0 *
    (∑ h ∈ H₁, β h * (primeTwistedFirstMeanActualAverage d hd h : ℂ) / (Real.sqrt h : ℂ))
  let F : ℝ := (2 * K + 1) ^ 2
  let W : ℝ := (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  let E₁ : ℝ := (d : ℝ) * S ^ (1 / 2 + η) / A + (d : ℝ) * S ^ (1 / 2 + η) / B +
    (d : ℝ) ^ 2 * S ^ (1 + η) / (A * B)
  let E₂ : ℝ := S ^ (-δ) + (1 / A) * (N : ℝ) ^ η +
    ((d : ℝ) * (N : ℝ) ^ (1 / 2 + η) / B + (d : ℝ) ^ 2 * (N : ℝ) ^ (1 + η) / (A * B))
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hF : 1 ≤ F := by dsimp only [F]; nlinarith [sq_nonneg K]
  have hW : 0 ≤ W := apply_nonneg _ _
  have hE₁ : 0 ≤ E₁ := by dsimp only [E₁]; positivity
  have hE₂ : 0 ≤ E₂ := by dsimp only [E₂]; positivity
  have hW₁ : (U₁.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w ≤ W :=
    Seminorm.le_def.mp (Finset.sup_mono (f := schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)
      (show U₁ ⊆ U from fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))) w
  have hW₂ : (U₂.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w ≤ W :=
    Seminorm.le_def.mp (Finset.sup_mono (f := schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)
      (show U₂ ⊆ U from fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_right _ hx))) w
  have hW₀ : (SchwartzMap.seminorm ℂ 0 0) w ≤ W :=
    Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)
      (show (0, 0) ∈ U from Finset.mem_insert_self _ _)) w
  have hWle : W ≤ F * W := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hF hW
  have hheads₁ (h : ℕ) (hh : h ∈ H₁) :
      0 < h ∧ squarefreePart h = 1 ∧ (h : ℝ) ≤ S := by
    obtain ⟨hI, hr⟩ := Finset.mem_filter.mp hh
    obtain ⟨hh1, hhS⟩ := Finset.mem_Icc.mp hI
    exact ⟨by omega, hr, (Nat.le_floor_iff hS.le).mp hhS⟩
  have hheads₂ (h : ℕ) (hh : h ∈ H₂) :
      0 < h ∧ squarefreePart h = 1 ∧ S ≤ (h : ℝ) ∧ (h : ℝ) ≤ N := by
    obtain ⟨hHmem, hnot⟩ := Finset.mem_filter.mp hh
    obtain ⟨hI, hr⟩ := Finset.mem_filter.mp hHmem
    obtain ⟨hh1, hhN⟩ := Finset.mem_Icc.mp hI
    exact ⟨by omega, hr, (lt_of_not_ge hnot).le, by exact_mod_cast hhN⟩
  have hs : ‖primeTwistedHeadAverage w A B d β H₁ - main‖ ≤ C * (F * W) * E₁ := by
    have hb := hsmall w d hd hd3 A B S hA0 hB0 hS β H₁ (fun h _ => hβ h) hheads₁
    calc
      _ ≤ C₁ * (U₁.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w * E₁ := hb
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul (by dsimp only [C]; linarith) (hW₁.trans hWle)
          (apply_nonneg _ _) hC.le) hE₁
  have hl : ‖primeTwistedHeadAverage w A B d β H₂‖ ≤ C * (F * W) * E₂ := by
    have hb := hlarge w K A B S N hK hA hB hS hNR hsupport d hd hd3 β hβ H₂ hheads₂
    have hweights : F * (SchwartzMap.seminorm ℂ 0 0) w +
        (U₂.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w ≤ 2 * (F * W) := by
      calc
        _ ≤ F * W + F * W := add_le_add
          (mul_le_mul_of_nonneg_left hW₀ (zero_le_one.trans hF)) (hW₂.trans hWle)
        _ = _ := by ring
    calc
      _ ≤ C₂ * (F * (SchwartzMap.seminorm ℂ 0 0) w +
          (U₂.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w) * E₂ := hb
      _ ≤ C₂ * (2 * (F * W)) * E₂ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hweights hC₂.le) hE₂
      _ = (2 * C₂) * (F * W) * E₂ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith)
          (mul_nonneg (zero_le_one.trans hF) hW)) hE₂
  have he : primeTwistedHeadAverage w A B d β H =
      primeTwistedHeadAverage w A B d β H₁ + primeTwistedHeadAverage w A B d β H₂ := by
    rw [primeTwistedHeadAverage_eq_small_add_large hH w hA0 hB0 hd β H S]
    congr 1
    exact congrArg (primeTwistedHeadAverage w A B d β) (completeHead_small_filter_eq hS.le hSN)
  change ‖primeTwistedHeadAverage w A B d β H - main‖ ≤ _
  rw [he]
  calc
    _ = ‖(primeTwistedHeadAverage w A B d β H₁ - main) +
        primeTwistedHeadAverage w A B d β H₂‖ := by congr 1; ring
    _ ≤ ‖primeTwistedHeadAverage w A B d β H₁ - main‖ +
        ‖primeTwistedHeadAverage w A B d β H₂‖ := norm_add_le _ _
    _ ≤ C * (F * W) * E₁ + C * (F * W) * E₂ := add_le_add hs hl
    _ = _ := by dsimp only [F, W, E₁, E₂, longPowerfulHeadError]; ring

#print axioms primeTwistedHeadAverage_eq_small_add_large
#print axioms completeHead_small_filter_eq
#print axioms longPowerfulHeadError
#print axioms primeTwistedHeadAverage_small_mean_bound

end EllipticFirstMoment
