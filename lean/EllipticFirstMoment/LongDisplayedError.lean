import EllipticFirstMoment.LongSmallHeadAverage
import EllipticFirstMoment.LongFallbackHeadSum
import EllipticFirstMoment.PolynomialHeadTailAverage

set_option autoImplicit false
set_option maxHeartbeats 2600000

/-!
# The ten displayed errors for the original untwisted polynomial

The ten monomials retain their order in lf:total-error. The range
Y,U >= 1, 1 <= J <= Y, and 1 <= S <= U includes the manuscript's
parameter choice. The cutoff is the actual floor of the real length U.
The untwisted head averages are used directly; setting a good-twist
indicator to d=1 would not give these averages.
Development source: no compilation or certification is claimed here.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

namespace LongDisplayedError

/-- The ten monomials of lf:total-error, in their original order. -/
noncomputable def term (Y U J S : ℝ) : Fin 10 → ℝ := ![
  (Real.sqrt J / Y ^ (17 / 12 : ℝ)) * U ^ (2 : ℝ) * S ^ (3 / 2 : ℝ),
  (Real.sqrt J / Y ^ (5 / 12 : ℝ)) * U ^ (1 / 2 : ℝ) * S,
  (1 / (Y ^ (2 / 3 : ℝ) * Real.sqrt J)) * U,
  (1 / (Y ^ (7 / 6 : ℝ) * Real.sqrt J)) * U ^ (3 / 2 : ℝ),
  (1 / Y ^ (13 / 48 : ℝ)) * U ^ (3 / 8 : ℝ) * S ^ (17 / 16 : ℝ),
  (1 / Y ^ (37 / 48 : ℝ)) * U ^ (7 / 8 : ℝ) * S ^ (25 / 16 : ℝ),
  (1 / Y ^ (2 / 3 : ℝ)) * U * S ^ (-(1 / 4 : ℝ)),
  (1 / Y ^ (1 / 3 : ℝ)) * U ^ (1 / 2 : ℝ) * S ^ (-(1 / 4 : ℝ)),
  (1 / Y ^ (7 / 6 : ℝ)) * U ^ (3 / 2 : ℝ),
  (1 / Real.sqrt Y) * U ^ (1 / 2 : ℝ)]

noncomputable def terms (Y U J S : ℝ) : ℝ := ∑ i : Fin 10, term Y U J S i

theorem term_nonneg {Y U J S : ℝ} (hY : 0 ≤ Y) (hU : 0 ≤ U)
    (hJ : 0 ≤ J) (hS : 0 ≤ S) (i : Fin 10) : 0 ≤ term Y U J S i := by
  fin_cases i <;> dsimp [term] <;> positivity

theorem terms_nonneg {Y U J S : ℝ} (hY : 0 ≤ Y) (hU : 0 ≤ U)
    (hJ : 0 ≤ J) (hS : 0 ≤ S) : 0 ≤ terms Y U J S :=
  Finset.sum_nonneg (fun i _ => term_nonneg hY hU hJ hS i)

theorem term_le_terms {Y U J S : ℝ} (hY : 0 ≤ Y) (hU : 0 ≤ U)
    (hJ : 0 ≤ J) (hS : 0 ≤ S) (i : Fin 10) :
    term Y U J S i ≤ terms Y U J S :=
  Finset.single_le_sum (fun j _ => term_nonneg hY hU hJ hS j) (Finset.mem_univ i)

/-- The seven small-head terms are exactly terms 1--6 and the axis. -/
theorem terms_decompose (Y U J S : ℝ) :
    terms Y U J S = LongHead.terms Y U J S +
      term Y U J S 6 + term Y U J S 7 + term Y U J S 8 := by
  simp [terms, term, LongHead.terms, LongHead.baseCoefficient,
    LongHead.lengthExponent, LongHead.headExponent, Fin.sum_univ_succ,
    Real.rpow_zero, Real.rpow_one]
  <;> ring

theorem head_terms_le {Y N U J S : ℝ} (hY : 0 ≤ Y) (hN : 0 ≤ N)
    (hNU : N ≤ U) (hJ : 0 ≤ J) (hS : 0 ≤ S) :
    LongHead.terms Y N J S ≤ terms Y U J S := by
  have hU : 0 ≤ U := hN.trans hNU
  have hm : LongHead.terms Y N J S ≤ LongHead.terms Y U J S := by
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hN hNU (LongHead.lengthExponent_pos i).le)
        (LongHead.baseCoefficient_nonneg hY hJ i)) (Real.rpow_nonneg hS _)
  rw [terms_decompose]
  have h6 := term_nonneg hY hU hJ hS (6 : Fin 10)
  have h7 := term_nonneg hY hU hJ hS (7 : Fin 10)
  have h8 := term_nonneg hY hU hJ hS (8 : Fin 10)
  linarith

/-- The fallback has repeated equal height monomials, with coefficients two. -/
theorem fallback_eq {Y U J S e : ℝ} (hY : 0 < Y) (hS : 0 < S) :
    LongFallbackHead.fallbackTerms (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y)
      U S (1 / 4 - e) =
      (2 * term Y U J S 6 + term Y U J S 7) * S ^ e +
        term Y U J S 9 + 2 * term Y U J S 8 := by
  have hexp : -(1 / 4 - e) = -(1 / 4 : ℝ) + e := by ring
  dsimp only [LongFallbackHead.fallbackTerms, term]
  rw [hexp, Real.rpow_add hS]
  simp only [Real.sqrt_eq_rpow,
    ← Real.rpow_mul_natCast hY.le, ← Real.rpow_mul hY.le, one_div,
    ← Real.rpow_add hY, ← Real.rpow_sub hY, ← Real.rpow_neg hY.le]
  norm_num
  simp only [div_eq_mul_inv, ← Real.rpow_neg hY.le]
  ring

theorem fallback_le {Y N U J S e : ℝ} (hY : 1 ≤ Y) (hN : 0 ≤ N)
    (hNU : N ≤ U) (hJ : 0 ≤ J) (hS : 1 ≤ S) (he : 0 ≤ e) :
    LongFallbackHead.fallbackTerms (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y)
      N S (1 / 4 - e) ≤ 6 * S ^ e * terms Y U J S := by
  have hY0 := zero_lt_one.trans_le hY
  have hS0 := zero_lt_one.trans_le hS
  have hU : 0 ≤ U := hN.trans hNU
  have hmono : LongFallbackHead.fallbackTerms (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y)
      N S (1 / 4 - e) ≤
      LongFallbackHead.fallbackTerms (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y)
        U S (1 / 4 - e) := by
    unfold LongFallbackHead.fallbackTerms
    gcongr
  rw [fallback_eq (U := U) (J := J) hY0 hS0] at hmono
  have h6 := term_le_terms hY0.le hU hJ hS0.le (6 : Fin 10)
  have h7 := term_le_terms hY0.le hU hJ hS0.le (7 : Fin 10)
  have h8 := term_le_terms hY0.le hU hJ hS0.le (8 : Fin 10)
  have h9 := term_le_terms hY0.le hU hJ hS0.le (9 : Fin 10)
  have hp : 1 ≤ S ^ e := Real.one_le_rpow hS he
  have hT := terms_nonneg hY0.le hU hJ hS0.le
  have ht : terms Y U J S ≤ S ^ e * terms Y U J S :=
    le_mul_of_one_le_left hT hp
  have h67 : (2 * term Y U J S 6 + term Y U J S 7) * S ^ e ≤
      3 * terms Y U J S * S ^ e :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hS0.le e)
  nlinarith

/-- Common elementary loss budget, with the real cutoff U kept explicit. -/
theorem loss_bounds {Y N U S e η : ℝ}
    (hY : 1 ≤ Y) (hU : 1 ≤ U) (hN : 0 ≤ N) (hNU : N ≤ U)
    (hS : 0 ≤ S) (hSU : S ≤ U) (he : 0 ≤ e) (heη : 3 * e ≤ η) :
    (Y * N) ^ e * S ^ e ≤ (Y * U) ^ η ∧
      (N * Y ^ (1 / 3 : ℝ) * Real.sqrt Y) ^ e * N ^ e * S ^ e ≤
        (Y * U) ^ η := by
  have hY0 := zero_lt_one.trans_le hY
  have hU0 := zero_lt_one.trans_le hU
  have hQ : 1 ≤ Y * U := hU.trans (le_mul_of_one_le_left hU0.le hY)
  have hQ0 := zero_lt_one.trans_le hQ
  have hUQ : U ≤ Y * U := le_mul_of_one_le_left hU0.le hY
  have hNQ : N ≤ Y * U := hNU.trans hUQ
  have hSQ : S ≤ Y * U := hSU.trans hUQ
  have hYN : Y * N ≤ Y * U := mul_le_mul_of_nonneg_left hNU hY0.le
  have hAB : Y ^ (1 / 3 : ℝ) * Real.sqrt Y ≤ Y := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY0]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hY
      (by norm_num : (1 / 3 : ℝ) + 1 / 2 ≤ 1)
  have hNAB : N * Y ^ (1 / 3 : ℝ) * Real.sqrt Y ≤ Y * U := by
    calc
      _ = N * (Y ^ (1 / 3 : ℝ) * Real.sqrt Y) := by ring
      _ ≤ N * Y := mul_le_mul_of_nonneg_left hAB hN
      _ ≤ Y * U := by nlinarith
  have hpowS := Real.rpow_le_rpow hS hSQ he
  constructor
  · calc
      _ ≤ (Y * U) ^ e * (Y * U) ^ e :=
        mul_le_mul (Real.rpow_le_rpow (mul_nonneg hY0.le hN) hYN he)
          hpowS (by positivity) (by positivity)
      _ = (Y * U) ^ (e + e) := (Real.rpow_add hQ0 e e).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hQ (by linarith)
  · calc
      _ ≤ (Y * U) ^ e * (Y * U) ^ e * (Y * U) ^ e :=
        mul_le_mul (mul_le_mul (Real.rpow_le_rpow (by positivity) hNAB he)
          (Real.rpow_le_rpow hN hNQ he) (by positivity) (by positivity))
          hpowS (by positivity) (by positivity)
      _ = (Y * U) ^ (3 * e) := by
        rw [← Real.rpow_add hQ0, ← Real.rpow_add hQ0]
        congr 1
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hQ heη

end LongDisplayedError

/-- The original untwisted r>1 contribution satisfies the ten-term display.
Every estimate is supplied by the existing small/large head theorems. -/
theorem formalPolynomialNontrivialAverage_ten_term_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hLS : GallagherHybridLargeSieveInput) (hOLS : GallagherOrdinaryLargeSieveInput)
    (hH : PrimeCubicHasseInput) {η : ℝ} (hη : 0 < η) :
    ∃ K : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ Y U J S : ℝ,
        1 ≤ Y → 1 ≤ U → 1 ≤ J → J ≤ Y → 1 ≤ S → S ≤ U →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      ‖∑ h ∈ (Finset.Icc 1 ⌊U⌋₊).filter (fun h => squarefreePart h = 1),
        formalHeadPolynomialAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y)
          ⌊U⌋₊ α h (polynomialNontrivialTails ⌊U⌋₊ h)‖ ≤
        C * (K.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          (Y * U) ^ η * LongDisplayedError.terms Y U J S := by
  let e : ℝ := min (η / 4) (1 / 8)
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  have hemax : e ≤ 1 / 8 := min_le_right _ _
  have heη : 3 * e ≤ η := by
    have he' : e ≤ η / 4 := min_le_left _ _
    linarith
  have hδ : 0 ≤ (1 / 4 : ℝ) - e := by linarith
  have hδmax : (1 / 4 : ℝ) - e < 1 / 4 := by linarith
  obtain ⟨K₁, C₁, hC₁, hsmall⟩ :=
    formalHeadPolynomialAverage_long_small_heads_bound poisson hMS hLS hOLS hH he he
  obtain ⟨K₂, C₂, hC₂, hlarge⟩ :=
    formalPolynomialLargeHeadFallback_bound poisson hMS hH he he hδ hδmax
  let K := K₁ ∪ K₂
  refine ⟨K, C₁ + 6 * C₂, by positivity, ?_⟩
  intro w Y U J S hY hU hJ hJY hS hSU α hα
  have hY0 := zero_lt_one.trans_le hY
  have hU0 := zero_lt_one.trans_le hU
  have hJ0 := zero_lt_one.trans_le hJ
  have hS0 := zero_lt_one.trans_le hS
  let N := ⌊U⌋₊
  have hN1 : 1 ≤ N := (Nat.le_floor_iff hU0.le).mpr (by simpa using hU)
  have hN : 0 < N := hN1
  have hNU : (N : ℝ) ≤ U := Nat.floor_le hU0.le
  have hA : 1 ≤ Y ^ (1 / 3 : ℝ) := Real.one_le_rpow hY (by norm_num)
  have hB : 1 ≤ Real.sqrt Y := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hY
  let H := (Finset.Icc 1 N).filter (fun h => squarefreePart h = 1)
  let H₁ : Finset ℕ := H.filter (fun h : ℕ => (h : ℝ) ≤ S)
  let H₂ : Finset ℕ := H.filter (fun h : ℕ => ¬ (h : ℝ) ≤ S)
  let f := fun h => formalHeadPolynomialAverage w (Y ^ (1 / 3 : ℝ))
    (Real.sqrt Y) N α h (polynomialNontrivialTails N h)
  let W := (K.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  let T := LongDisplayedError.terms Y U J S
  have hW : 0 ≤ W := apply_nonneg _ _
  have hW₁ : (K₁.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w ≤ W :=
    Seminorm.le_def.mp (Finset.sup_mono (f := schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)
      (show K₁ ⊆ K from Finset.subset_union_left)) w
  have hW₂ : (K₂.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w ≤ W :=
    Seminorm.le_def.mp (Finset.sup_mono (f := schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)
      (show K₂ ⊆ K from Finset.subset_union_right)) w
  have hT : 0 ≤ T := LongDisplayedError.terms_nonneg hY0.le hU0.le hJ0.le hS0.le
  have hloss := LongDisplayedError.loss_bounds hY hU (Nat.cast_nonneg N) hNU hS0.le hSU he.le heη
  have hheads (h : ℕ) (hh : h ∈ H) :
      0 < h ∧ squarefreePart h = 1 ∧ (h : ℝ) ≤ N := by
    obtain ⟨hI, heq⟩ := Finset.mem_filter.mp hh
    obtain ⟨hh1, hhN⟩ := Finset.mem_Icc.mp hI
    exact ⟨by omega, heq, by exact_mod_cast hhN⟩
  have hs : ‖∑ h ∈ H₁, f h‖ ≤ C₁ * W * ((Y * U) ^ η * T) := by
    have hb := hsmall w Y J S hY hJ hJY hS0 N hN α hα H₁
      (fun h hh => ⟨(hheads h (Finset.mem_filter.mp hh).1).1,
        (hheads h (Finset.mem_filter.mp hh).1).2.1, (Finset.mem_filter.mp hh).2⟩)
    have herr : (Y * (N : ℝ)) ^ e * S ^ e * LongHead.terms Y N J S ≤
        (Y * U) ^ η * T := mul_le_mul hloss.1
      (LongDisplayedError.head_terms_le hY0.le (Nat.cast_nonneg N) hNU hJ0.le hS0.le)
      (LongHead.terms_nonneg hY0.le (Nat.cast_nonneg N) hJ0.le hS0.le) (by positivity)
    calc
      _ ≤ (C₁ * (K₁.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w) *
          ((Y * (N : ℝ)) ^ e * S ^ e * LongHead.terms Y N J S) := by
        convert hb using 1 <;> ring
      _ ≤ (C₁ * W) * ((Y * U) ^ η * T) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hW₁ hC₁.le) herr
          (mul_nonneg (by positivity)
            (LongHead.terms_nonneg hY0.le (Nat.cast_nonneg N) hJ0.le hS0.le))
          (mul_nonneg hC₁.le hW)
  have hl : ‖∑ h ∈ H₂, f h‖ ≤ 6 * C₂ * W * ((Y * U) ^ η * T) := by
    have hb := hlarge w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) hA hB N hN α hα S hS0 H₂
      (fun h hh => ⟨(hheads h (Finset.mem_filter.mp hh).1).1,
        (hheads h (Finset.mem_filter.mp hh).1).2.1,
        (lt_of_not_ge (Finset.mem_filter.mp hh).2).le,
        (hheads h (Finset.mem_filter.mp hh).1).2.2⟩)
    have hfall := LongDisplayedError.fallback_le hY (Nat.cast_nonneg N) hNU hJ0.le hS he.le
    have herr : ((N : ℝ) * Y ^ (1 / 3 : ℝ) * Real.sqrt Y) ^ e * (N : ℝ) ^ e *
        LongFallbackHead.fallbackTerms (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) N S (1 / 4 - e) ≤
          6 * ((Y * U) ^ η * T) := by
      calc
        _ ≤ ((N : ℝ) * Y ^ (1 / 3 : ℝ) * Real.sqrt Y) ^ e * (N : ℝ) ^ e *
            (6 * S ^ e * T) := mul_le_mul_of_nonneg_left hfall (by positivity)
        _ = 6 * (((N : ℝ) * Y ^ (1 / 3 : ℝ) * Real.sqrt Y) ^ e * (N : ℝ) ^ e * S ^ e) * T := by ring
        _ ≤ 6 * (Y * U) ^ η * T := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hloss.2 (by norm_num)) hT
        _ = _ := by ring
    calc
      _ ≤ (C₂ * (K₂.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w) *
          (((N : ℝ) * Y ^ (1 / 3 : ℝ) * Real.sqrt Y) ^ e * (N : ℝ) ^ e *
            LongFallbackHead.fallbackTerms (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) N S (1 / 4 - e)) := by
        convert hb using 1 <;> ring
      _ ≤ (C₂ * W) * (6 * ((Y * U) ^ η * T)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hW₂ hC₂.le) herr
          (mul_nonneg (by positivity) (LongFallbackHead.fallbackTerms_nonneg
            (by positivity) (by positivity) (Nat.cast_nonneg N) hS0.le))
          (mul_nonneg hC₂.le hW)
      _ = _ := by ring
  have hsplit : (∑ h ∈ H, f h) = (∑ h ∈ H₁, f h) + ∑ h ∈ H₂, f h :=
    (Finset.sum_filter_add_sum_filter_not H (fun h => (h : ℝ) ≤ S) f).symm
  change ‖∑ h ∈ H, f h‖ ≤ _
  rw [hsplit]
  calc
    _ ≤ ‖∑ h ∈ H₁, f h‖ + ‖∑ h ∈ H₂, f h‖ := norm_add_le _ _
    _ ≤ C₁ * W * ((Y * U) ^ η * T) + 6 * C₂ * W * ((Y * U) ^ η * T) := add_le_add hs hl
    _ = _ := by dsimp only [W, T]; ring

/-- The same ten-term estimate for the full original polynomial minus
its actual r=1 contribution, using the proved exact decomposition. -/
theorem formalPolynomialAverage_sub_head_ten_term_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hLS : GallagherHybridLargeSieveInput) (hOLS : GallagherOrdinaryLargeSieveInput)
    (hH : PrimeCubicHasseInput) {η : ℝ} (hη : 0 < η) :
    ∃ K : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ Y U J S : ℝ,
        1 ≤ Y → 1 ≤ U → 1 ≤ J → J ≤ Y → 1 ≤ S → S ≤ U →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      ‖formalPolynomialAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) ⌊U⌋₊ α -
        (∑' n : ℤ × ℤ, w ((n.1 : ℝ) / Y ^ (1 / 3 : ℝ), (n.2 : ℝ) / Real.sqrt Y) *
          formalPolynomialHeadContribution n.1 n.2 ⌊U⌋₊ α) /
            ((Y ^ (1 / 3 : ℝ) * Real.sqrt Y : ℝ) : ℂ)‖ ≤
        C * (K.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          (Y * U) ^ η * LongDisplayedError.terms Y U J S := by
  obtain ⟨K, C, hC, hb⟩ :=
    formalPolynomialNontrivialAverage_ten_term_bound poisson hMS hLS hOLS hH hη
  refine ⟨K, C, hC, ?_⟩
  intro w Y U J S hY hU hJ hJY hS hSU α hα
  have hY0 := zero_lt_one.trans_le hY
  rw [formalPolynomialAverage_eq_head_add_nontrivial_averages hH w _ _
    (Real.rpow_pos_of_pos hY0 _) (Real.sqrt_pos.mpr hY0), add_sub_cancel_left]
  exact hb w Y U J S hY hU hJ hJY hS hSU α hα

#print axioms LongDisplayedError.term
#print axioms LongDisplayedError.terms
#print axioms LongDisplayedError.term_nonneg
#print axioms LongDisplayedError.terms_nonneg
#print axioms LongDisplayedError.term_le_terms
#print axioms LongDisplayedError.terms_decompose
#print axioms LongDisplayedError.head_terms_le
#print axioms LongDisplayedError.fallback_eq
#print axioms LongDisplayedError.fallback_le
#print axioms LongDisplayedError.loss_bounds
#print axioms formalPolynomialNontrivialAverage_ten_term_bound
#print axioms formalPolynomialAverage_sub_head_ten_term_bound

end EllipticFirstMoment
