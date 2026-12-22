import EllipticFirstMoment.SquareSubsequencePoleWeight

/-! # Uniform series on square subsequences of the actual residue weight

The series starts at `l = 1`, represented by `n + 1`. Its constant is
chosen before the squarefree integer `t`. The proof uses the preceding
actual injection, three proved gcd-weighted p-series, and the proved
small-power bound for the cube of the divisor count.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

theorem square_subsequence_poleWeight_summable {δ : ℝ} (hδ : 0 < δ)
    {t : ℕ} (ht : Squarefree t) :
    Summable (fun n : ℕ => poleDenominatorWeight (t * (n + 1) ^ 2) *
      ((n + 1 : ℕ) : ℝ) ^ (1 / 2 - δ)) := by
  have htpos : 0 < t := Nat.pos_of_ne_zero ht.ne_zero
  have h1 := gcdPowerWeight_summable htpos (by linarith : (1 : ℝ) < 1 + 2 * δ)
  have h2 := gcdPowerWeight_summable htpos (by linarith : (1 : ℝ) < 3 / 2 + 3 * δ)
  have h3 := gcdPowerWeight_summable htpos (by linarith : (1 : ℝ) < 1 + δ)
  have h12 := h1.mul_of_nonneg h2 (gcdPowerWeight_nonneg t (1 + 2 * δ))
    (gcdPowerWeight_nonneg t (3 / 2 + 3 * δ))
  have h123 := h12.mul_of_nonneg h3
    (fun ab => mul_nonneg (gcdPowerWeight_nonneg _ _ ab.1)
      (gcdPowerWeight_nonneg _ _ ab.2)) (gcdPowerWeight_nonneg t (1 + δ))
  have hcomp := (h123.mul_left ((t : ℝ) ^ (-1 : ℝ))).comp_injective
    poleSquareSeriesParameters_injective
  exact Summable.of_nonneg_of_le
    (fun n => mul_nonneg (poleDenominatorWeight_pos _).le
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (square_subsequence_poleWeight_le_parameters ht δ) hcomp

theorem square_subsequence_poleWeight_tsum_le_divisors {δ : ℝ} (hδ : 0 < δ)
    {t : ℕ} (ht : Squarefree t) :
    (∑' n : ℕ, poleDenominatorWeight (t * (n + 1) ^ 2) *
      ((n + 1 : ℕ) : ℝ) ^ (1 / 2 - δ)) ≤
      (t : ℝ) ^ (-1 : ℝ) * (t.divisors.card : ℝ) ^ 3 *
        ((∑' a : ℕ, (a : ℝ) ^ (-(1 + 2 * δ))) *
          (∑' b : ℕ, (b : ℝ) ^ (-(3 / 2 + 3 * δ))) *
          ∑' r : ℕ, (r : ℝ) ^ (-(1 + δ))) := by
  have htpos : 0 < t := Nat.pos_of_ne_zero ht.ne_zero
  have hu1 : (1 : ℝ) < 1 + 2 * δ := by linarith
  have hu2 : (1 : ℝ) < 3 / 2 + 3 * δ := by linarith
  have hu3 : (1 : ℝ) < 1 + δ := by linarith
  have h1 := gcdPowerWeight_summable htpos hu1
  have h2 := gcdPowerWeight_summable htpos hu2
  have h3 := gcdPowerWeight_summable htpos hu3
  have h12 := h1.mul_of_nonneg h2 (gcdPowerWeight_nonneg t (1 + 2 * δ))
    (gcdPowerWeight_nonneg t (3 / 2 + 3 * δ))
  have h123 := h12.mul_of_nonneg h3
    (fun ab => mul_nonneg (gcdPowerWeight_nonneg _ _ ab.1)
      (gcdPowerWeight_nonneg _ _ ab.2)) (gcdPowerWeight_nonneg t (1 + δ))
  let f : (ℕ × ℕ) × ℕ → ℝ := fun abr =>
    (gcdPowerWeight t (1 + 2 * δ) abr.1.1 *
      gcdPowerWeight t (3 / 2 + 3 * δ) abr.1.2) * gcdPowerWeight t (1 + δ) abr.2
  have hf : Summable f := h123
  have hfn (abr : (ℕ × ℕ) × ℕ) : 0 ≤ f abr :=
    mul_nonneg (mul_nonneg (gcdPowerWeight_nonneg _ _ _) (gcdPowerWeight_nonneg _ _ _))
      (gcdPowerWeight_nonneg _ _ _)
  have hcomp := (hf.mul_left ((t : ℝ) ^ (-1 : ℝ))).comp_injective
    poleSquareSeriesParameters_injective
  have hz (u : ℝ) : 0 ≤ ∑' n : ℕ, (n : ℝ) ^ (-u) :=
    tsum_nonneg (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hb12 := mul_le_mul (gcdPowerWeight_tsum_le htpos hu1)
    (gcdPowerWeight_tsum_le htpos hu2)
    (tsum_nonneg (gcdPowerWeight_nonneg t (3 / 2 + 3 * δ)))
    (mul_nonneg (Nat.cast_nonneg _) (hz (1 + 2 * δ)))
  have hb123 := mul_le_mul hb12 (gcdPowerWeight_tsum_le htpos hu3)
    (tsum_nonneg (gcdPowerWeight_nonneg t (1 + δ)))
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hz (1 + 2 * δ)))
      (mul_nonneg (Nat.cast_nonneg _) (hz (3 / 2 + 3 * δ))))
  calc
    _ ≤ ∑' n : ℕ, (t : ℝ) ^ (-1 : ℝ) * f (poleSquareSeriesParameters n) :=
      (square_subsequence_poleWeight_summable hδ ht).tsum_le_tsum
        (square_subsequence_poleWeight_le_parameters ht δ) hcomp
    _ ≤ ∑' abr : (ℕ × ℕ) × ℕ, (t : ℝ) ^ (-1 : ℝ) * f abr :=
      tsum_comp_le_tsum_of_inj (hf.mul_left _) (fun abr =>
        mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg t) _) (hfn abr))
        poleSquareSeriesParameters_injective
    _ = (t : ℝ) ^ (-1 : ℝ) *
        (((∑' a : ℕ, gcdPowerWeight t (1 + 2 * δ) a) *
          ∑' b : ℕ, gcdPowerWeight t (3 / 2 + 3 * δ) b) *
          ∑' r : ℕ, gcdPowerWeight t (1 + δ) r) := by
      rw [tsum_mul_left]
      congr 1
      dsimp only [f]
      rw [← h12.tsum_mul_tsum h3 h123, ← h1.tsum_mul_tsum h2 h12]
    _ ≤ (t : ℝ) ^ (-1 : ℝ) *
        (((t.divisors.card : ℝ) * ∑' a : ℕ, (a : ℝ) ^ (-(1 + 2 * δ))) *
          ((t.divisors.card : ℝ) * ∑' b : ℕ, (b : ℝ) ^ (-(3 / 2 + 3 * δ))) *
          ((t.divisors.card : ℝ) * ∑' r : ℕ, (r : ℝ) ^ (-(1 + δ)))) :=
      mul_le_mul_of_nonneg_left hb123 (Real.rpow_nonneg (Nat.cast_nonneg t) _)
    _ = _ := by ring

/-- The actual second series of `lf:denominator-weight`, with a constant
depending only on the displayed positive exponent. -/
theorem square_subsequence_poleWeight_uniform_tsum {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, Squarefree t →
      (∑' n : ℕ, poleDenominatorWeight (t * (n + 1) ^ 2) *
        ((n + 1 : ℕ) : ℝ) ^ (1 / 2 - δ)) ≤ C * (t : ℝ) ^ (-1 + δ) := by
  let B : ℝ := (∑' a : ℕ, (a : ℝ) ^ (-(1 + 2 * δ))) *
    (∑' b : ℕ, (b : ℝ) ^ (-(3 / 2 + 3 * δ))) *
    ∑' r : ℕ, (r : ℝ) ^ (-(1 + δ))
  have hz (u : ℝ) : 0 ≤ ∑' n : ℕ, (n : ℝ) ^ (-u) :=
    tsum_nonneg (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (hz _) (hz _)) (hz _)
  obtain ⟨D, hD, hdiv⟩ := card_divisors_pow_subpolynomial 3 hδ
  refine ⟨D * (1 + B), mul_pos hD (by linarith), ?_⟩
  intro t ht
  have htpos : 0 < t := Nat.pos_of_ne_zero ht.ne_zero
  have htR : (0 : ℝ) < t := by exact_mod_cast htpos
  calc
    _ ≤ (t : ℝ) ^ (-1 : ℝ) * (t.divisors.card : ℝ) ^ 3 * B :=
      square_subsequence_poleWeight_tsum_le_divisors hδ ht
    _ ≤ (t : ℝ) ^ (-1 : ℝ) * (D * (t : ℝ) ^ δ) * B :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hdiv t htpos) (Real.rpow_nonneg htR.le _)) hB
    _ = D * B * (t : ℝ) ^ (-1 + δ) := by
      rw [Real.rpow_add htR]
      ring
    _ ≤ D * (1 + B) * (t : ℝ) ^ (-1 + δ) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg htR.le _)
      exact mul_le_mul_of_nonneg_left (by linarith) hD.le

theorem square_subsequence_poleWeight_uniform_sum {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, Squarefree t → ∀ s : Finset ℕ,
      (∀ l ∈ s, 0 < l) →
      (∑ l ∈ s, poleDenominatorWeight (t * l ^ 2) * (l : ℝ) ^ (1 / 2 - δ)) ≤
        C * (t : ℝ) ^ (-1 + δ) := by
  obtain ⟨C, hC, hbound⟩ := square_subsequence_poleWeight_uniform_tsum hδ
  refine ⟨C, hC, ?_⟩
  intro t ht s hs
  have he : (∑ l ∈ s, poleDenominatorWeight (t * l ^ 2) * (l : ℝ) ^ (1 / 2 - δ)) =
      ∑ n ∈ s.image (fun l => l - 1), poleDenominatorWeight (t * (n + 1) ^ 2) *
        ((n + 1 : ℕ) : ℝ) ^ (1 / 2 - δ) := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro l hl
      rw [Nat.sub_add_cancel (hs l hl)]
    · intro a ha b hb hab
      change a - 1 = b - 1 at hab
      have := hs a ha
      have := hs b hb
      omega
  rw [he]
  exact ((square_subsequence_poleWeight_summable hδ ht).sum_le_tsum _
    (fun n _ => mul_nonneg (poleDenominatorWeight_pos _).le
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))).trans (hbound t ht)

#print axioms square_subsequence_poleWeight_summable
#print axioms square_subsequence_poleWeight_tsum_le_divisors
#print axioms square_subsequence_poleWeight_uniform_tsum
#print axioms square_subsequence_poleWeight_uniform_sum

end EllipticFirstMoment
