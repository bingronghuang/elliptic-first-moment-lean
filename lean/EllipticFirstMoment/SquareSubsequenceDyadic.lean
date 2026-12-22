import EllipticFirstMoment.SquareSubsequencePoleSeries

/-! # Dyadic sums of the actual residue weight on square subsequences

The lower endpoint `K < t l²` supplies the saving. The constant in the
final finite-sum estimate is chosen before `K`, `t`, and the finite set.
The proof uses the actual square-subsequence series, with no assumed
dyadic or fiber bound. Draft pending compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

theorem square_subsequence_poleWeight_le_dyadic_weight
    {δ K : ℝ} (hδ : δ ≤ 1 / 2) (hK : 0 < K)
    {t l : ℕ} (ht : 0 < t) (hl : 0 < l)
    (hKl : K < ((t * l ^ 2 : ℕ) : ℝ)) :
    poleDenominatorWeight (t * l ^ 2) ≤
      K ^ (-1 / 4 + δ / 2) * (t : ℝ) ^ (1 / 4 - δ / 2) *
        (poleDenominatorWeight (t * l ^ 2) * (l : ℝ) ^ (1 / 2 - δ)) := by
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  have hbase : K ≤ (t : ℝ) * (l : ℝ) ^ 2 := by
    exact_mod_cast hKl.le
  have hpow := Real.rpow_le_rpow_of_nonpos hK hbase
    (by linarith : (-1 / 4 : ℝ) + δ / 2 ≤ 0)
  have hid : ((t : ℝ) * (l : ℝ) ^ 2) ^ (-1 / 4 + δ / 2) *
      (t : ℝ) ^ (1 / 4 - δ / 2) * (l : ℝ) ^ (1 / 2 - δ) = 1 := by
    rw [Real.mul_rpow htR.le (sq_nonneg _), ← Real.rpow_natCast_mul hlR.le]
    calc
      _ = ((t : ℝ) ^ (-1 / 4 + δ / 2) * (t : ℝ) ^ (1 / 4 - δ / 2)) *
          ((l : ℝ) ^ (2 * (-1 / 4 + δ / 2)) * (l : ℝ) ^ (1 / 2 - δ)) := by
        ring
      _ = 1 := by
        rw [← Real.rpow_add htR, ← Real.rpow_add hlR,
          show (-1 / 4 + δ / 2) + (1 / 4 - δ / 2) = (0 : ℝ) by ring,
          show 2 * (-1 / 4 + δ / 2) + (1 / 2 - δ) = (0 : ℝ) by ring,
          Real.rpow_zero, Real.rpow_zero, one_mul]
  have hone : 1 ≤ K ^ (-1 / 4 + δ / 2) * (t : ℝ) ^ (1 / 4 - δ / 2) *
      (l : ℝ) ^ (1 / 2 - δ) := by
    calc
      1 = ((t : ℝ) * (l : ℝ) ^ 2) ^ (-1 / 4 + δ / 2) *
          (t : ℝ) ^ (1 / 4 - δ / 2) * (l : ℝ) ^ (1 / 2 - δ) := hid.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg htR.le _))
        (Real.rpow_nonneg hlR.le _)
  calc
    _ = poleDenominatorWeight (t * l ^ 2) * 1 := (mul_one _).symm
    _ ≤ poleDenominatorWeight (t * l ^ 2) *
        (K ^ (-1 / 4 + δ / 2) * (t : ℝ) ^ (1 / 4 - δ / 2) *
          (l : ℝ) ^ (1 / 2 - δ)) :=
      mul_le_mul_of_nonneg_left hone (poleDenominatorWeight_pos _).le
    _ = _ := by ring

/-- The stronger lower-tail form makes explicit which endpoint yields
the negative power of `K`. Positivity of every `l` follows from this
endpoint, so the zero term of the series is never introduced. -/
theorem square_subsequence_poleWeight_uniform_tail_sum
    {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℝ), 0 < K → ∀ t : ℕ, Squarefree t →
      ∀ s : Finset ℕ, (∀ l ∈ s, K < ((t * l ^ 2 : ℕ) : ℝ)) →
      (∑ l ∈ s, poleDenominatorWeight (t * l ^ 2)) ≤
        C * K ^ (-1 / 4 + δ / 2) * (t : ℝ) ^ (-3 / 4 + δ / 2) := by
  obtain ⟨C, hC, hseries⟩ := square_subsequence_poleWeight_uniform_sum hδ
  refine ⟨C, hC, ?_⟩
  intro K hK t ht s hs
  have htpos : 0 < t := Nat.pos_of_ne_zero ht.ne_zero
  have htR : (0 : ℝ) < t := by exact_mod_cast htpos
  have hlpos (l : ℕ) (hl : l ∈ s) : 0 < l := by
    apply Nat.pos_of_ne_zero
    intro hzero
    have hlt := hK.trans (hs l hl)
    simpa [hzero] using hlt
  have hfactor : 0 ≤ K ^ (-1 / 4 + δ / 2) * (t : ℝ) ^ (1 / 4 - δ / 2) :=
    mul_nonneg (Real.rpow_nonneg hK.le _) (Real.rpow_nonneg htR.le _)
  calc
    _ ≤ ∑ l ∈ s, K ^ (-1 / 4 + δ / 2) * (t : ℝ) ^ (1 / 4 - δ / 2) *
        (poleDenominatorWeight (t * l ^ 2) * (l : ℝ) ^ (1 / 2 - δ)) := by
      apply Finset.sum_le_sum
      intro l hl
      exact square_subsequence_poleWeight_le_dyadic_weight hδhalf hK htpos
        (hlpos l hl) (hs l hl)
    _ = (K ^ (-1 / 4 + δ / 2) * (t : ℝ) ^ (1 / 4 - δ / 2)) *
        ∑ l ∈ s, poleDenominatorWeight (t * l ^ 2) * (l : ℝ) ^ (1 / 2 - δ) := by
      rw [Finset.mul_sum]
    _ ≤ (K ^ (-1 / 4 + δ / 2) * (t : ℝ) ^ (1 / 4 - δ / 2)) *
        (C * (t : ℝ) ^ (-1 + δ)) :=
      mul_le_mul_of_nonneg_left (hseries t ht s hlpos) hfactor
    _ = C * K ^ (-1 / 4 + δ / 2) * (t : ℝ) ^ (-3 / 4 + δ / 2) := by
      calc
        _ = (C * K ^ (-1 / 4 + δ / 2)) *
            ((t : ℝ) ^ (1 / 4 - δ / 2) * (t : ℝ) ^ (-1 + δ)) := by ring
        _ = (C * K ^ (-1 / 4 + δ / 2)) *
            (t : ℝ) ^ ((1 / 4 - δ / 2) + (-1 + δ)) := by
          rw [← Real.rpow_add htR]
        _ = _ := by congr 2 <;> ring

/-- The actual interval `K < t l² ≤ 2 K` required by the principal
residue fiber estimate. The constant is independent of all interval and
arithmetic data. -/
theorem square_subsequence_poleWeight_uniform_dyadic_sum
    {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℝ), 0 < K → ∀ t : ℕ, Squarefree t →
      ∀ s : Finset ℕ,
      (∀ l ∈ s, K < ((t * l ^ 2 : ℕ) : ℝ) ∧ ((t * l ^ 2 : ℕ) : ℝ) ≤ 2 * K) →
      (∑ l ∈ s, poleDenominatorWeight (t * l ^ 2)) ≤
        C * K ^ (-1 / 4 + δ / 2) * (t : ℝ) ^ (-3 / 4 + δ / 2) := by
  obtain ⟨C, hC, htail⟩ := square_subsequence_poleWeight_uniform_tail_sum hδ hδhalf.le
  exact ⟨C, hC, fun K hK t ht s hs => htail K hK t ht s (fun l hl => (hs l hl).1)⟩

#print axioms square_subsequence_poleWeight_le_dyadic_weight
#print axioms square_subsequence_poleWeight_uniform_tail_sum
#print axioms square_subsequence_poleWeight_uniform_dyadic_sum

end EllipticFirstMoment
