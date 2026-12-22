import EllipticFirstMoment.PoleDenominatorWeight
import EllipticFirstMoment.PowerfulIndexDecomposition
import EllipticFirstMoment.PowerfulSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # Positive series for the actual principal-residue weight

Split every positive integer into the product of its prime powers of
exponent at least two and its primes of exponent one. The first factor
is an actual powerful integer. An integer denominator comparison then
reduces the first series to the already proved powerful-number series
and an ordinary p-series. The zero term is handled separately.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

noncomputable def polePowerfulPart (k : ℕ) : ℕ :=
  primeFactorPart (fun p => 2 ≤ k.factorization p) k

noncomputable def poleSquarefreePart (k : ℕ) : ℕ :=
  primeFactorPart (fun p => k.factorization p = 1) k

theorem polePowerfulPart_pos (k : ℕ) : 0 < polePowerfulPart k := primeFactorPart_pos _ _

theorem poleSquarefreePart_pos (k : ℕ) : 0 < poleSquarefreePart k := primeFactorPart_pos _ _

theorem polePowerfulPart_powerful (k : ℕ) : Powerful (polePowerfulPart k) := by
  refine ⟨polePowerfulPart_pos k, ?_⟩
  intro p hp hpk
  have he := (hp.dvd_iff_one_le_factorization (polePowerfulPart_pos k).ne').mp hpk
  apply (hp.pow_dvd_iff_le_factorization (polePowerfulPart_pos k).ne').mpr
  rw [polePowerfulPart, primeFactorPart_factorization] at he ⊢
  split_ifs at he ⊢ <;> omega

theorem poleSquarefreePart_squarefree (k : ℕ) : Squarefree (poleSquarefreePart k) := by
  apply Nat.squarefree_of_factorization_le_one (poleSquarefreePart_pos k).ne'
  intro p
  rw [poleSquarefreePart, primeFactorPart_factorization]
  split_ifs <;> omega

theorem pole_factor_decomposition {k : ℕ} (hk : 0 < k) :
    polePowerfulPart k * poleSquarefreePart k = k := by
  apply Nat.eq_of_factorization_eq
    (Nat.mul_pos (polePowerfulPart_pos k) (poleSquarefreePart_pos k)).ne' hk.ne'
  intro p
  rw [Nat.factorization_mul (polePowerfulPart_pos k).ne' (poleSquarefreePart_pos k).ne',
    Finsupp.add_apply, polePowerfulPart, poleSquarefreePart,
    primeFactorPart_factorization, primeFactorPart_factorization]
  split_ifs <;> omega

/-- The exact integer comparison underlying the first positive series. -/
theorem pole_parts_dvd_denominator {k : ℕ} (hk : 0 < k) :
    polePowerfulPart k * poleSquarefreePart k ^ 2 ∣ poleDenominator k := by
  apply (Nat.factorization_le_iff_dvd
    (Nat.mul_pos (polePowerfulPart_pos k) (pow_pos (poleSquarefreePart_pos k) 2)).ne'
    (poleDenominator_pos k).ne').mp
  intro p
  rw [Nat.factorization_mul (polePowerfulPart_pos k).ne'
      (pow_ne_zero 2 (poleSquarefreePart_pos k).ne'),
    Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    poleDenominator_factorization hk, polePowerfulPart, poleSquarefreePart,
    primeFactorPart_factorization, primeFactorPart_factorization]
  split_ifs <;> omega

theorem poleDenominatorWeight_le_parts {k : ℕ} (hk : 0 < k) :
    poleDenominatorWeight k ≤
      (polePowerfulPart k : ℝ) ^ (-(1 / 2 : ℝ)) *
        (poleSquarefreePart k : ℝ) ^ (-1 : ℝ) := by
  have hs : (0 : ℝ) < polePowerfulPart k := by exact_mod_cast polePowerfulPart_pos k
  have hr : (0 : ℝ) < poleSquarefreePart k := by exact_mod_cast poleSquarefreePart_pos k
  have hnat := Nat.le_of_dvd (poleDenominator_pos k) (pole_parts_dvd_denominator hk)
  have hreal : (polePowerfulPart k : ℝ) * (poleSquarefreePart k : ℝ) ^ 2 ≤
      (poleDenominator k : ℝ) := by exact_mod_cast hnat
  have hroot : Real.sqrt (polePowerfulPart k : ℝ) * (poleSquarefreePart k : ℝ) ≤
      Real.sqrt (poleDenominator k : ℝ) := by
    have h := Real.sqrt_le_sqrt hreal
    rwa [Real.sqrt_mul hs.le, Real.sqrt_sq hr.le] at h
  calc
    poleDenominatorWeight k ≤
        1 / (Real.sqrt (polePowerfulPart k : ℝ) * (poleSquarefreePart k : ℝ)) := by
      simpa only [poleDenominatorWeight, one_div] using
        one_div_le_one_div_of_le (mul_pos (Real.sqrt_pos.mpr hs) hr) hroot
    _ = _ := by
      rw [Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow, Real.rpow_neg_one]
      simp only [one_div, mul_inv_rev, mul_comm]

theorem poleWeight_term_le_parts {k : ℕ} (hk : 0 < k) (δ : ℝ) :
    poleDenominatorWeight k * (k : ℝ) ^ (-δ) ≤
      (polePowerfulPart k : ℝ) ^ (-(1 / 2 : ℝ) - δ) *
        (poleSquarefreePart k : ℝ) ^ (-1 - δ) := by
  have hs : (0 : ℝ) < polePowerfulPart k := by exact_mod_cast polePowerfulPart_pos k
  have hr : (0 : ℝ) < poleSquarefreePart k := by exact_mod_cast poleSquarefreePart_pos k
  have he : (k : ℝ) = (polePowerfulPart k : ℝ) * (poleSquarefreePart k : ℝ) := by
    exact_mod_cast (pole_factor_decomposition hk).symm
  calc
    _ ≤ ((polePowerfulPart k : ℝ) ^ (-(1 / 2 : ℝ)) *
          (poleSquarefreePart k : ℝ) ^ (-1 : ℝ)) * (k : ℝ) ^ (-δ) :=
      mul_le_mul_of_nonneg_right (poleDenominatorWeight_le_parts hk)
        (Real.rpow_nonneg (Nat.cast_nonneg k) _)
    _ = _ := by
      rw [he, Real.mul_rpow hs.le hr.le,
        show -(1 / 2 : ℝ) - δ = -(1 / 2 : ℝ) + (-δ) by ring,
        show (-1 : ℝ) - δ = (-1 : ℝ) + (-δ) by ring,
        Real.rpow_add hs, Real.rpow_add hr]
      ring

noncomputable def poleSeriesParameters (k : ℕ) : {s : ℕ // Powerful s} × ℕ :=
  (⟨polePowerfulPart (k + 1), polePowerfulPart_powerful (k + 1)⟩,
    poleSquarefreePart (k + 1))

theorem poleSeriesParameters_injective : Function.Injective poleSeriesParameters := by
  intro k l h
  have he := congrArg (fun sr : {s : ℕ // Powerful s} × ℕ => sr.1.val * sr.2) h
  change polePowerfulPart (k + 1) * poleSquarefreePart (k + 1) =
    polePowerfulPart (l + 1) * poleSquarefreePart (l + 1) at he
  rw [pole_factor_decomposition (Nat.succ_pos k),
    pole_factor_decomposition (Nat.succ_pos l)] at he
  omega

theorem poleWeight_term_zero {δ : ℝ} (hδ : 0 < δ) :
    poleDenominatorWeight 0 * (0 : ℝ) ^ (-δ) = 0 := by
  rw [Real.zero_rpow (neg_ne_zero.mpr hδ.ne'), mul_zero]

set_option maxHeartbeats 600000 in
/-- The first series in `lf:denominator-weight`, for the actual `F(k)`.
The input `δ > 0` suffices; no principal-weight summability is assumed. -/
theorem poleWeight_summable {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun k : ℕ => poleDenominatorWeight k * (k : ℝ) ^ (-δ)) := by
  have hs : Summable (fun s : {s : ℕ // Powerful s} =>
      powerfulWeight 0 (1 / 2 + δ) s.val) :=
    powerfulWeight_summable (by norm_num) (by linarith)
  have hr : Summable (fun r : ℕ => (r : ℝ) ^ (-1 - δ)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hprod : Summable (fun sr : {s : ℕ // Powerful s} × ℕ =>
      powerfulWeight 0 (1 / 2 + δ) sr.1.val * (sr.2 : ℝ) ^ (-1 - δ)) :=
    hs.mul_of_nonneg hr (fun s => powerfulWeight_nonneg _ _ s.val)
      (fun r => Real.rpow_nonneg (Nat.cast_nonneg r) _)
  have hcomp : Summable (fun k : ℕ =>
      powerfulWeight 0 (1 / 2 + δ) (poleSeriesParameters k).1.val *
        ((poleSeriesParameters k).2 : ℝ) ^ (-1 - δ)) :=
    hprod.comp_injective poleSeriesParameters_injective
  have hshift : Summable (fun k : ℕ =>
      poleDenominatorWeight (k + 1) * ((k + 1 : ℕ) : ℝ) ^ (-δ)) := by
    apply Summable.of_nonneg_of_le
      (fun k => mul_nonneg (poleDenominatorWeight_pos (k + 1)).le
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)) _ hcomp
    intro k
    have he : -(1 / 2 + δ) = -(1 / 2 : ℝ) - δ := by ring
    simpa only [Function.comp_apply, poleSeriesParameters, powerfulWeight,
      Real.rpow_zero, one_mul, he] using
      poleWeight_term_le_parts (Nat.succ_pos k) δ
  exact (summable_nat_add_iff 1).mp hshift

theorem poleWeight_uniform_sum {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Finset ℕ,
      (∑ k ∈ s, poleDenominatorWeight k * (k : ℝ) ^ (-δ)) ≤ C := by
  have hn (k : ℕ) : 0 ≤ poleDenominatorWeight k * (k : ℝ) ^ (-δ) :=
    mul_nonneg (poleDenominatorWeight_pos k).le (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  refine ⟨1 + ∑' k : ℕ, poleDenominatorWeight k * (k : ℝ) ^ (-δ), ?_, ?_⟩
  · have hnonneg : 0 ≤ ∑' k : ℕ, poleDenominatorWeight k * (k : ℝ) ^ (-δ) :=
      tsum_nonneg hn
    linarith
  · intro s
    have := (poleWeight_summable hδ).sum_le_tsum s (fun k _ => hn k)
    linarith

/-- An actual integer comparison for the second, square-subsequence
series. The uniform gcd-weighted series estimate is a separate next step. -/
theorem square_subsequence_pole_denominator_dvd
    {t l : ℕ} (ht : Squarefree t) (hl : 0 < l) :
    t ^ 2 * polePowerfulPart l ^ 2 * poleSquarefreePart l ^ 3 ∣
      poleDenominator (t * l ^ 2) * t.gcd l := by
  have htpos : 0 < t := Nat.pos_of_ne_zero ht.ne_zero
  have htl : 0 < t * l ^ 2 := Nat.mul_pos htpos (pow_pos hl _)
  have hgcd : 0 < t.gcd l := Nat.gcd_pos_of_pos_left _ htpos
  apply (Nat.factorization_le_iff_dvd
    (Nat.mul_pos (Nat.mul_pos (pow_pos htpos 2) (pow_pos (polePowerfulPart_pos l) 2))
      (pow_pos (poleSquarefreePart_pos l) 3)).ne'
    (Nat.mul_pos (poleDenominator_pos _) hgcd).ne').mp
  intro p
  have hsmall := ht.natFactorization_le_one p
  have hleft : t ^ 2 * polePowerfulPart l ^ 2 ≠ 0 :=
    Nat.mul_ne_zero (pow_ne_zero 2 ht.ne_zero) (pow_ne_zero 2 (polePowerfulPart_pos l).ne')
  rw [Nat.factorization_mul hleft
      (pow_ne_zero 3 (poleSquarefreePart_pos l).ne'),
    Nat.factorization_mul (pow_ne_zero 2 ht.ne_zero)
      (pow_ne_zero 2 (polePowerfulPart_pos l).ne')]
  simp only [Nat.factorization_mul (poleDenominator_pos _).ne' hgcd.ne',
    poleDenominator_factorization htl, Nat.factorization_mul ht.ne_zero (pow_ne_zero 2 hl.ne'),
    Nat.factorization_gcd ht.ne_zero hl.ne', Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, Finsupp.inf_apply, smul_eq_mul,
    polePowerfulPart, poleSquarefreePart, primeFactorPart_factorization]
  split_ifs <;> omega

#print axioms pole_parts_dvd_denominator
#print axioms poleWeight_summable
#print axioms poleWeight_uniform_sum
#print axioms square_subsequence_pole_denominator_dvd

end EllipticFirstMoment
