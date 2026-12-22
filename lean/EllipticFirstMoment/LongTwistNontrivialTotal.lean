import EllipticFirstMoment.LongTwistSmallHeadAverage
import EllipticFirstMoment.LongTwistLargeHeadAverage
import EllipticFirstMoment.LongTwistPolynomialReindex

set_option autoImplicit false
set_option maxHeartbeats 2600000

/-!
# Every actual nontrivial tail in the twisted long polynomial

The original head set is split at h=S by an exact finite-sum identity.
The small and large head estimates use one common input seminorm and
one constant independent of the height, twist, length and splitting
parameters. Subtracting the actual r=1 contribution gives the same
bound for the original full integer polynomial average.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

noncomputable def longTwistedNontrivialError
    (d Y N J S ε η δ : ℝ) : ℝ :=
  d ^ (7 + ε) * (Y * N) ^ ε * S ^ η * LongHead.terms Y N J S +
    d ^ (3 + ε) * (N * Y ^ (1 / 3 : ℝ) * Real.sqrt Y) ^ ε * N ^ η *
      LongFallbackHead.fallbackTerms (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) N S δ

theorem twistGoodPolynomialNontrivialTail_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hLS : GallagherHybridLargeSieveInput) (hOLS : GallagherOrdinaryLargeSieveInput)
    (hH : PrimeCubicHasseInput) {ε η δ : ℝ}
    (hε : 0 < ε) (hη : 0 < η) (hδ : 0 ≤ δ) (hδmax : δ < 1 / 4) :
    ∃ U : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ Y J S : ℝ, 1 ≤ Y → 1 ≤ J → J ≤ Y → 0 < S →
      ∀ d : ℕ, Squarefree d → d.Coprime 6 →
      ∀ N : ℕ, 0 < N → ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ 1) →
      ‖∑ h ∈ (Finset.Icc 1 N).filter (fun h => squarefreePart h = 1),
        twistGoodHeadAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y)
          d N (twistCoefficientPhase d β) h (polynomialNontrivialTails N h)‖ ≤
        C * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          longTwistedNontrivialError d Y N J S ε η δ := by
  obtain ⟨U₁, C₁, hC₁, hsmall⟩ :=
    twistGoodHeadAverage_long_small_heads_bound poisson hMS hLS hOLS hH hε hη
  obtain ⟨U₂, C₂, hC₂, hlarge⟩ :=
    twistGoodHeadAverage_large_heads_fallback_bound poisson hMS hH hε hη hδ hδmax
  let U := U₁ ∪ U₂
  refine ⟨U, C₁ + C₂, add_pos hC₁ hC₂, ?_⟩
  intro w Y J S hY hJ hJY hS d hd hd6 N hN β hβ
  let H : Finset ℕ := (Finset.Icc 1 N).filter (fun h => squarefreePart h = 1)
  let H₁ : Finset ℕ := H.filter (fun h : ℕ => (h : ℝ) ≤ S)
  let H₂ : Finset ℕ := H.filter (fun h : ℕ => ¬ (h : ℝ) ≤ S)
  let f := fun h => twistGoodHeadAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y)
    d N (twistCoefficientPhase d β) h (polynomialNontrivialTails N h)
  let W := (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  let E₁ := (d : ℝ) ^ (7 + ε) * (Y * (N : ℝ)) ^ ε * S ^ η * LongHead.terms Y N J S
  let E₂ := (d : ℝ) ^ (3 + ε) * ((N : ℝ) * Y ^ (1 / 3 : ℝ) * Real.sqrt Y) ^ ε * (N : ℝ) ^ η *
    LongFallbackHead.fallbackTerms (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) N S δ
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  have hA : 1 ≤ Y ^ (1 / 3 : ℝ) := Real.one_le_rpow hY (by norm_num)
  have hB : 1 ≤ Real.sqrt Y := by simpa using Real.sqrt_le_sqrt hY
  have hW : 0 ≤ W := apply_nonneg _ _
  have hW₁ : (U₁.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w ≤ W :=
    Seminorm.le_def.mp (Finset.sup_mono (f := schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)
      (show U₁ ⊆ U from Finset.subset_union_left)) w
  have hW₂ : (U₂.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w ≤ W :=
    Seminorm.le_def.mp (Finset.sup_mono (f := schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)
      (show U₂ ⊆ U from Finset.subset_union_right)) w
  have hE₁ : 0 ≤ E₁ := by
    dsimp only [E₁]
    exact mul_nonneg (by positivity) (LongHead.terms_nonneg hY0.le (Nat.cast_nonneg N) hJ0.le hS.le)
  have hE₂ : 0 ≤ E₂ := by
    dsimp only [E₂]
    exact mul_nonneg (by positivity) (LongFallbackHead.fallbackTerms_nonneg
      (by positivity) (by positivity) (Nat.cast_nonneg N) hS.le)
  have hheads (h : ℕ) (hh : h ∈ H) :
      0 < h ∧ squarefreePart h = 1 ∧ (h : ℝ) ≤ N := by
    obtain ⟨hI, hhead⟩ := Finset.mem_filter.mp hh
    obtain ⟨hh1, hhN⟩ := Finset.mem_Icc.mp hI
    exact ⟨by omega, hhead, by exact_mod_cast hhN⟩
  have hs : ‖∑ h ∈ H₁, f h‖ ≤ (C₁ + C₂) * W * E₁ := by
    have hb := hsmall w Y J S hY hJ hJY hS d hd hd6 N hN β hβ H₁
      (fun h hh => ⟨(hheads h (Finset.mem_filter.mp hh).1).1,
        (hheads h (Finset.mem_filter.mp hh).1).2.1, (Finset.mem_filter.mp hh).2⟩)
    have hm : C₁ * (U₁.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w ≤ (C₁ + C₂) * W := by
      exact (mul_le_mul_of_nonneg_left hW₁ hC₁.le).trans
        (mul_le_mul_of_nonneg_right (by linarith) hW)
    calc
      _ ≤ C₁ * (U₁.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w * E₁ := by
        convert hb using 1 <;> dsimp only [f, E₁] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hm hE₁
  have hl : ‖∑ h ∈ H₂, f h‖ ≤ (C₁ + C₂) * W * E₂ := by
    have hb := hlarge w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) hA hB d hd hd6 N hN β hβ S hS H₂
      (fun h hh => ⟨(hheads h (Finset.mem_filter.mp hh).1).1,
        (hheads h (Finset.mem_filter.mp hh).1).2.1,
        (lt_of_not_ge (Finset.mem_filter.mp hh).2).le,
        (hheads h (Finset.mem_filter.mp hh).1).2.2⟩)
    have hm : C₂ * (U₂.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w ≤ (C₁ + C₂) * W := by
      exact (mul_le_mul_of_nonneg_left hW₂ hC₂.le).trans
        (mul_le_mul_of_nonneg_right (by linarith) hW)
    calc
      _ ≤ C₂ * (U₂.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w * E₂ := by
        convert hb using 1 <;> dsimp only [f, E₂] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hm hE₂
  have hsplit : (∑ h ∈ H, f h) = (∑ h ∈ H₁, f h) + ∑ h ∈ H₂, f h :=
    (Finset.sum_filter_add_sum_filter_not H (fun h => (h : ℝ) ≤ S) f).symm
  change ‖∑ h ∈ H, f h‖ ≤ _
  rw [hsplit]
  calc
    _ ≤ ‖∑ h ∈ H₁, f h‖ + ‖∑ h ∈ H₂, f h‖ := norm_add_le _ _
    _ ≤ (C₁ + C₂) * W * E₁ + (C₁ + C₂) * W * E₂ := add_le_add hs hl
    _ = _ := by dsimp only [W, E₁, E₂, longTwistedNontrivialError]; ring

theorem primeTwistedPolynomialAverage_sub_head_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hLS : GallagherHybridLargeSieveInput) (hOLS : GallagherOrdinaryLargeSieveInput)
    (hH : PrimeCubicHasseInput) {ε η δ : ℝ}
    (hε : 0 < ε) (hη : 0 < η) (hδ : 0 ≤ δ) (hδmax : δ < 1 / 4) :
    ∃ U : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ Y J S : ℝ, 1 ≤ Y → 1 ≤ J → J ≤ Y → 0 < S →
      ∀ d : ℕ, Squarefree d → d.Coprime 6 →
      ∀ N : ℕ, 0 < N → ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ 1) →
      ‖primeTwistedPolynomialAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) d N β -
          primeTwistedHeadAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) d β
            ((Finset.Icc 1 N).filter (fun h => squarefreePart h = 1))‖ ≤
        C * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          longTwistedNontrivialError d Y N J S ε η δ := by
  obtain ⟨U, C, hC, hbound⟩ :=
    twistGoodPolynomialNontrivialTail_bound poisson hMS hLS hOLS hH hε hη hδ hδmax
  refine ⟨U, C, hC, ?_⟩
  intro w Y J S hY hJ hJY hS d hd hd6 N hN β hβ
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  rw [primeTwistedPolynomialAverage_eq_head_add_nontrivial hH w
    (Real.rpow_pos_of_pos hY0 _) (Real.sqrt_pos.mpr hY0) d N β, add_sub_cancel_left]
  exact hbound w Y J S hY hJ hJY hS d hd hd6 N hN β hβ

#print axioms longTwistedNontrivialError
#print axioms twistGoodPolynomialNontrivialTail_bound
#print axioms primeTwistedPolynomialAverage_sub_head_bound

end EllipticFirstMoment
