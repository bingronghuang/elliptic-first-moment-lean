import EllipticFirstMoment.CovarianceHeadCompletion
import Mathlib.RingTheory.Coprime.Lemmas

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Identifying the actual small-period covariance mean

The index CRT modulus divides the precise head period, without assuming
that ell itself is squarefree. Finite averaging under the actual reduction
map preserves the complete mean. This identifies the zero Fourier term
in CovarianceHeadCompletion with covarianceIndexCompleteAverage and hence
with the already implemented local-product mean. All reduction and
periodicity hypotheses are proved for the original model coefficients.

Only the final error estimate retains the previously named Poisson and
Hasse inputs. The mean identification is finite algebra, not a completion
bound supplied as an assumption. Source awaiting coordinated compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

private theorem covariance_finite_mean_surjective
    {A B : Type*} [AddGroup A] [AddGroup B] [Fintype A] [Fintype B]
    (f : A →+ B) (hf : Function.Surjective f) (F : B → ℂ) :
    (∑ a : A, F (f a)) / (Fintype.card A : ℂ) =
      (∑ b : B, F b) / (Fintype.card B : ℂ) := by
  let shiftA (a : A) : A ≃ A :=
    { toFun := fun x => x + a
      invFun := fun x => x - a
      left_inv := fun x => add_sub_cancel_right x a
      right_inv := fun x => sub_add_cancel x a }
  let shiftB (b : B) : B ≃ B :=
    { toFun := fun x => b + x
      invFun := fun x => -b + x
      left_inv := fun x => by simp only [← add_assoc, neg_add_cancel, zero_add]
      right_inv := fun x => by simp only [← add_assoc, add_neg_cancel, zero_add] }
  have hshift (b : B) : (∑ a : A, F (f a + b)) = ∑ a : A, F (f a) := by
    obtain ⟨a, rfl⟩ := hf b
    have h := (shiftA a).sum_comp (fun x => F (f x))
    change (∑ x : A, F (f (x + a))) = ∑ x : A, F (f x) at h
    simpa only [map_add] using h
  have hrow (a : A) : (∑ b : B, F (f a + b)) = ∑ b : B, F b :=
    (shiftB (f a)).sum_comp F
  have hdouble : (Fintype.card B : ℂ) * (∑ a : A, F (f a)) =
      (Fintype.card A : ℂ) * (∑ b : B, F b) := by
    calc
      _ = ∑ b : B, ∑ a : A, F (f a + b) := by
        simp only [hshift, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ a : A, ∑ b : B, F (f a + b) := Finset.sum_comm
      _ = _ := by simp only [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hA : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hB : (Fintype.card B : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply (div_eq_div_iff hA hB).mpr
  simpa only [mul_comm] using hdouble

/-- Exact normalized two-coordinate averaging under reduction of the
actual residue rings. No analytic or equidistribution input is used. -/
theorem covariance_reduction_complete_mean {c d : ℕ} [NeZero c] [NeZero d]
    (hdc : d ∣ c) (F : ZMod d → ZMod d → ℂ) :
    (∑ a : ZMod c, ∑ b : ZMod c, F (a.val : ZMod d) (b.val : ZMod d)) /
        (c : ℂ) ^ 2 =
      (∑ a : ZMod d, ∑ b : ZMod d, F a b) / (d : ℂ) ^ 2 := by
  let φ : ZMod c →+ ZMod d := (ZMod.castHom hdc (ZMod d)).toAddMonoidHom
  let f : ZMod c × ZMod c →+ ZMod d × ZMod d :=
    { toFun := fun z => (φ z.1, φ z.2)
      map_zero' := by simp
      map_add' := fun x y => by simp }
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨a, ha⟩ := ZMod.castHom_surjective hdc z.1
    obtain ⟨b, hb⟩ := ZMod.castHom_surjective hdc z.2
    exact ⟨(a, b), Prod.ext ha hb⟩
  have hφ (a : ZMod c) : φ a = (a.val : ZMod d) := ZMod.cast_eq_val a
  have h := covariance_finite_mean_surjective f hf (fun z => F z.1 z.2)
  change (∑ z : ZMod c × ZMod c, F (φ z.1) (φ z.2)) /
      (Fintype.card (ZMod c × ZMod c) : ℂ) =
    (∑ z : ZMod d × ZMod d, F z.1 z.2) /
      (Fintype.card (ZMod d × ZMod d) : ℂ) at h
  simpa only [hφ, Fintype.sum_prod_type, Fintype.card_prod, ZMod.card,
    Nat.cast_mul, Nat.cast_pow, ← pow_two] using h

theorem covariance_index_period_dvd_head {m n q g ell : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) (hqell : q ∣ ell) (hgell : g ∣ ell)
    (hhead : squarefreePart (m * n) ∣ ell) :
    (∏ i : Option ↥(covarianceIndexPrimeSupport m n q g),
      covarianceCRTModulus (covarianceIndexPrimeSupport m n q g) i) ∣
        covarianceHeadPeriod ell (powerfulPart (m * n)) := by
  let S := covarianceIndexPrimeSupport m n q g
  have hc := covarianceCRTModulus_pairwise S
    (covarianceIndexPrimeSupport_prime m n q g)
    (covarianceIndexPrimeSupport_gt_three m n q g)
  have hi : (∏ i : Option ↥S, (covarianceCRTModulus S i : ℤ)) ∣
      (covarianceHeadPeriod ell (powerfulPart (m * n)) : ℤ) := by
    apply Fintype.prod_dvd_of_coprime
    · intro i j hij
      exact (hc hij).isCoprime
    · intro i
      exact_mod_cast covariance_head_local_period_dvd hm hn hqell hgell hhead i
  exact_mod_cast hi

private theorem covariance_index_model_congr {m n q g : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) (hq : Squarefree q) (hg : Squarefree g)
    (hq3 : ∀ p ∈ q.primeFactors, 3 < p) (hg3 : ∀ p ∈ g.primeFactors, 3 < p)
    {a b a' b' : ℤ}
    (ha : a ≡ a' [ZMOD (∏ i : Option ↥(covarianceIndexPrimeSupport m n q g),
      covarianceCRTModulus (covarianceIndexPrimeSupport m n q g) i)])
    (hb : b ≡ b' [ZMOD (∏ i : Option ↥(covarianceIndexPrimeSupport m n q g),
      covarianceCRTModulus (covarianceIndexPrimeSupport m n q g) i)]) :
    covarianceModelPairFactor a b m n q g = covarianceModelPairFactor a' b' m n q g := by
  let S := covarianceIndexPrimeSupport m n q g
  have hmS : ∀ p ∈ m.primeFactors, 3 < p → p ∈ S := by
    intro p hpm hp3
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _
      (Finset.mem_union_left _ hpm), hp3⟩
  have hnS : ∀ p ∈ n.primeFactors, 3 < p → p ∈ S := by
    intro p hpn hp3
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _
      (Finset.mem_union_right _ hpn), hp3⟩
  have hqS : q.primeFactors ⊆ S := by
    intro p hpq
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _
      (Finset.mem_union_left _ hpq), hq3 p hpq⟩
  have hgS : g.primeFactors ⊆ S := by
    intro p hpg
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _
      (Finset.mem_union_right _ hpg), hg3 p hpg⟩
  have hlocal (x y : ℤ) := covariance_actual_local_product x y hm hn hq hg S
    (covarianceIndexPrimeSupport_prime m n q g)
    (covarianceIndexPrimeSupport_gt_three m n q g) hmS hnS hqS hgS
  have ha' : a ≡ a' [ZMOD ((∏ j : Option ↥S, covarianceCRTModulus S j : ℕ) : ℤ)] := by
    simpa only [S, Nat.cast_prod] using ha
  have hb' : b ≡ b' [ZMOD ((∏ j : Option ↥S, covarianceCRTModulus S j : ℕ) : ℤ)] := by
    simpa only [S, Nat.cast_prod] using hb
  simp only [covarianceModelPairFactor, hlocal]
  apply Finset.prod_congr rfl
  intro i _
  have hd : (covarianceCRTModulus S i : ℤ) ∣
      ((∏ j : Option ↥S, covarianceCRTModulus S j : ℕ) : ℤ) := by
    exact_mod_cast (Finset.dvd_prod_of_mem (covarianceCRTModulus S) (Finset.mem_univ i))
  rw [(ZMod.intCast_eq_intCast_iff _ _ _).mpr (ha'.of_dvd hd),
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hb'.of_dvd hd)]

/-- The zero Fourier term on c0*[ell,rad(s)] is exactly the previously
defined actual per-index CRT average. The normalization is the full
square of each modulus, and surplus prime powers in ell are harmless. -/
theorem covarianceHeadCompleteMean_eq_index {m n q g ell : ℕ}
    (hell : 0 < ell) (hm : m ≠ 0) (hn : n ≠ 0) (hq : Squarefree q) (hg : Squarefree g)
    (hq3 : ∀ p ∈ q.primeFactors, 3 < p) (hg3 : ∀ p ∈ g.primeFactors, 3 < p)
    (hqell : q ∣ ell) (hgell : g ∣ ell)
    (hhead : squarefreePart (m * n) ∣ ell) :
    covarianceHeadCompleteMean ell (powerfulPart (m * n)) m n q g =
      (covarianceIndexCompleteAverage m n q g : ℂ) := by
  let S := covarianceIndexPrimeSupport m n q g
  let D := ∏ i : Option ↥S, covarianceCRTModulus S i
  let c := covarianceHeadPeriod ell (powerfulPart (m * n))
  letI : NeZero D := ⟨covarianceCRTProduct_ne_zero S
    (covarianceIndexPrimeSupport_prime m n q g)⟩
  letI : NeZero c := ⟨(covarianceHeadPeriod_pos hell _).ne'⟩
  let F : ZMod D → ZMod D → ℂ := fun a b =>
    (covarianceModelPairFactor a.val b.val m n q g : ℂ)
  have hrep (x : ℤ) : ((x : ZMod D).val : ℤ) ≡ x [ZMOD D] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ D).mp
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hF (a b : ℕ) : F (a : ZMod D) (b : ZMod D) =
      (covarianceModelPairFactor a b m n q g : ℂ) := by
    simpa only [F, Int.cast_natCast] using congrArg (fun x : ℝ => (x : ℂ))
      (covariance_index_model_congr hm hn hq hg hq3 hg3
        (by simpa only [D, S, Nat.cast_prod, Int.cast_natCast] using hrep a)
        (by simpa only [D, S, Nat.cast_prod, Int.cast_natCast] using hrep b))
  rw [covarianceHeadCompleteMean_eq hell]
  calc
    _ = (∑ a : ZMod c, ∑ b : ZMod c, F (a.val : ZMod D) (b.val : ZMod D)) /
        (c : ℂ) ^ 2 := by simp only [c, hF]
    _ = (∑ a : ZMod D, ∑ b : ZMod D, F a b) / (D : ℂ) ^ 2 :=
      covariance_reduction_complete_mean
        (covariance_index_period_dvd_head hm hn hqell hgell hhead) F
    _ = _ := by
      simp only [covarianceIndexCompleteAverage, covarianceActualCompleteAverage,
        Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_natCast,
        F, D, S, covarianceModelPairFactor]

/-- The head completion error now subtracts the same actual index mean
used by the local-product covariance argument. No completion estimate or
mean-identification premise is retained. -/
theorem covariance_head_index_completion_error (poisson : StandardPoissonTwo)
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {m n q g ell : ℕ}
    (hell : 0 < ell) (hm : m ≠ 0) (hn : n ≠ 0) (hq : Squarefree q) (hg : Squarefree g)
    (hq3 : ∀ p ∈ q.primeFactors, 3 < p) (hg3 : ∀ p ∈ g.primeFactors, 3 < p)
    (hqell : q ∣ ell) (hgell : g ∣ ell)
    (hhead : squarefreePart (m * n) ∣ ell) :
    ‖(∑' z : ℤ × ℤ, (covarianceModelPairFactor z.1 z.2 m n q g : ℂ) *
        w ((z.1 : ℝ) / A, (z.2 : ℝ) / B)) / ((A * B : ℝ) : ℂ) -
      fourierTwo w 0 0 * (covarianceIndexCompleteAverage m n q g : ℂ)‖ ≤
      (16 * ((Finset.Iic (4, 0)).sup
        (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) (fourierTwoSchwartzCLM w)) *
          ((m.divisors.card : ℝ) * (n.divisors.card : ℝ)) *
          (2 * covarianceHeadPeriod ell (powerfulPart (m * n)) / A +
            2 * covarianceHeadPeriod ell (powerfulPart (m * n)) / B +
            4 * (covarianceHeadPeriod ell (powerfulPart (m * n)) : ℝ) ^ 2 / (A * B)) := by
  rw [← covarianceHeadCompleteMean_eq_index hell hm hn hq hg hq3 hg3 hqell hgell hhead]
  exact covariance_head_completion_error poisson hH w hA hB hell hm hn hq hg hq3 hg3
    hqell hgell hhead

#print axioms covariance_reduction_complete_mean
#print axioms covariance_index_period_dvd_head
#print axioms covarianceHeadCompleteMean_eq_index
#print axioms covariance_head_index_completion_error

end EllipticFirstMoment
