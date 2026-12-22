import EllipticFirstMoment.SquareSubsequenceDyadic
import EllipticFirstMoment.PrincipalSquarefreeClasses

/-! # Actual dyadic sums over finitely many squarefree classes

Every index is reassembled as `naturalSquarefreePart k` times the square
of `naturalSquareRootPart k`. The finite root fibers are constructed from
the given index set, and the sum is reindexed exactly. The arithmetic
parity condition then bounds the number of classes by the divisor count
of the fixed period. Draft pending compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

noncomputable def squareRootFiber (S : Finset ℕ) (t : ℕ) : Finset ℕ :=
  (S.filter (fun k => naturalSquarefreePart k = t)).image naturalSquareRootPart

theorem mem_squareRootFiber {S : Finset ℕ} {t l : ℕ} :
    l ∈ squareRootFiber S t ↔
      ∃ k ∈ S, naturalSquarefreePart k = t ∧ naturalSquareRootPart k = l := by
  simp only [squareRootFiber, Finset.mem_image, Finset.mem_filter, and_assoc]

theorem squareRootFiber_reconstruct {S : Finset ℕ} {t l : ℕ}
    (hl : l ∈ squareRootFiber S t) : t * l ^ 2 ∈ S := by
  obtain ⟨k, hk, hkt, hkl⟩ := mem_squareRootFiber.mp hl
  have he : t * l ^ 2 = k := by
    rw [← hkt, ← hkl, naturalSquarefreePart_mul_sq]
  rwa [he]

/-- The square root is injective within a fixed actual squarefree class,
so passing to its finite image creates no multiplicity loss. -/
theorem sum_squarefree_filter_eq_sum_squareRootFiber
    (S : Finset ℕ) (t : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ S.filter (fun k => naturalSquarefreePart k = t), f k) =
      ∑ l ∈ squareRootFiber S t, f (t * l ^ 2) := by
  rw [squareRootFiber, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [← (Finset.mem_filter.mp hk).2, naturalSquarefreePart_mul_sq]
  · intro a ha b hb hab
    calc
      a = naturalSquarefreePart a * naturalSquareRootPart a ^ 2 :=
        (naturalSquarefreePart_mul_sq a).symm
      _ = naturalSquarefreePart b * naturalSquareRootPart b ^ 2 := by
        rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2, hab]
      _ = b := naturalSquarefreePart_mul_sq b

theorem sum_eq_sum_squarefree_classes (S : Finset ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ S, f k) = ∑ t ∈ S.image naturalSquarefreePart,
      ∑ l ∈ squareRootFiber S t, f (t * l ^ 2) := by
  calc
    _ = ∑ t ∈ S.image naturalSquarefreePart,
        ∑ k ∈ S.filter (fun k => naturalSquarefreePart k = t), f k :=
      (Finset.sum_fiberwise_of_maps_to
        (s := S) (t := S.image naturalSquarefreePart) (g := naturalSquarefreePart)
        (fun k hk => Finset.mem_image_of_mem naturalSquarefreePart hk) f).symm
    _ = _ := Finset.sum_congr rfl (fun t _ =>
      sum_squarefree_filter_eq_sum_squareRootFiber S t f)

/-- A finite set is bounded by its actual number of squarefree classes,
with the lower dyadic endpoint used inside every root fiber. -/
theorem poleWeight_dyadic_sum_le_squarefree_classes
    {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℝ, 0 < K → ∀ S : Finset ℕ,
      (∀ k ∈ S, K < (k : ℝ) ∧ (k : ℝ) ≤ 2 * K) →
      (∑ k ∈ S, poleDenominatorWeight k) ≤
        C * ((S.image naturalSquarefreePart).card : ℝ) * K ^ (-1 / 4 + δ / 2) := by
  obtain ⟨C, hC, hbound⟩ := square_subsequence_poleWeight_uniform_dyadic_sum hδ hδhalf
  refine ⟨C, hC, ?_⟩
  intro K hK S hS
  have hCK : 0 ≤ C * K ^ (-1 / 4 + δ / 2) :=
    mul_nonneg hC.le (Real.rpow_nonneg hK.le _)
  calc
    _ = ∑ t ∈ S.image naturalSquarefreePart,
        ∑ l ∈ squareRootFiber S t, poleDenominatorWeight (t * l ^ 2) :=
      sum_eq_sum_squarefree_classes S poleDenominatorWeight
    _ ≤ ∑ _t ∈ S.image naturalSquarefreePart, C * K ^ (-1 / 4 + δ / 2) := by
      apply Finset.sum_le_sum
      intro t ht
      obtain ⟨k, _, hkt⟩ := Finset.mem_image.mp ht
      have htsq : Squarefree t := hkt ▸ naturalSquarefreePart_squarefree k
      have htpos : 0 < t := Nat.pos_of_ne_zero htsq.ne_zero
      have htone : (1 : ℝ) ≤ t := by exact_mod_cast htpos
      have htpow : (t : ℝ) ^ (-3 / 4 + δ / 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos htone (by linarith)
      calc
        _ ≤ C * K ^ (-1 / 4 + δ / 2) * (t : ℝ) ^ (-3 / 4 + δ / 2) :=
          hbound K hK t htsq (squareRootFiber S t)
            (fun l hl => hS (t * l ^ 2) (squareRootFiber_reconstruct hl))
        _ ≤ C * K ^ (-1 / 4 + δ / 2) * 1 :=
          mul_le_mul_of_nonneg_left htpow hCK
        _ = _ := mul_one _
    _ = C * ((S.image naturalSquarefreePart).card : ℝ) * K ^ (-1 / 4 + δ / 2) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring

/-- The parity restriction is now converted to the actual class count;
no class-count or dyadic estimate is supplied as a hypothesis. -/
theorem poleWeight_dyadic_sum_le_divisors_of_parity
    {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℕ, 0 < c → ∀ K : ℝ, 0 < K → ∀ S : Finset ℕ,
      (∀ k ∈ S, K < (k : ℝ) ∧ (k : ℝ) ≤ 2 * K) →
      (∀ a ∈ S, ∀ b ∈ S, ∀ p : ℕ, p.Prime → ¬ p ∣ c →
        a.factorization p % 2 = b.factorization p % 2) →
      (∑ k ∈ S, poleDenominatorWeight k) ≤
        C * (c.divisors.card : ℝ) * K ^ (-1 / 4 + δ / 2) := by
  obtain ⟨C, hC, hbound⟩ := poleWeight_dyadic_sum_le_squarefree_classes hδ hδhalf
  refine ⟨C, hC, ?_⟩
  intro c hc K hK S hS hparity
  have hpos (k : ℕ) (hk : k ∈ S) : 0 < k := by
    exact_mod_cast hK.trans (hS k hk).1
  have hcard : ((S.image naturalSquarefreePart).card : ℝ) ≤ c.divisors.card := by
    exact_mod_cast naturalSquarefreePart_image_card_le_divisors_of_parity hc S hpos hparity
  exact (hbound K hK S hS).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard hC.le)
      (Real.rpow_nonneg hK.le _))

#print axioms squareRootFiber_reconstruct
#print axioms sum_squarefree_filter_eq_sum_squareRootFiber
#print axioms sum_eq_sum_squarefree_classes
#print axioms poleWeight_dyadic_sum_le_squarefree_classes
#print axioms poleWeight_dyadic_sum_le_divisors_of_parity

end EllipticFirstMoment
