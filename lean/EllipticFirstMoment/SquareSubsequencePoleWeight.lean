import EllipticFirstMoment.PoleWeightSeries
import EllipticFirstMoment.GcdPowerSeries

/-! # Pointwise comparison on a square subsequence

For squarefree `t`, the genuine weight at `t l²` is bounded using the
powerful and squarefree parts of `l`. A square times cube parametrization
then gives three ordinary gcd-weighted p-series. All parameters are
constructed from the actual positive integer `l`.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

theorem squarefree_gcd_sq_mul_cube_mul_dvd {t a b r : ℕ}
    (ht : Squarefree t) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    t.gcd (a ^ 2 * b ^ 3 * r) ∣ t.gcd a * t.gcd b * t.gcd r := by
  have htpos : 0 < t := Nat.pos_of_ne_zero ht.ne_zero
  have hg (n : ℕ) : 0 < t.gcd n := Nat.gcd_pos_of_pos_left n htpos
  have hab : 0 < a ^ 2 * b ^ 3 := Nat.mul_pos (pow_pos ha _) (pow_pos hb _)
  apply (Nat.factorization_le_iff_dvd (hg _).ne'
    (Nat.mul_pos (Nat.mul_pos (hg a) (hg b)) (hg r)).ne').mp
  intro p
  have ht1 := ht.natFactorization_le_one p
  simp only [Nat.factorization_gcd ht.ne_zero (Nat.mul_pos hab hr).ne',
    Nat.factorization_mul hab.ne' hr.ne',
    Nat.factorization_mul (pow_ne_zero 2 ha.ne') (pow_ne_zero 3 hb.ne'),
    Nat.factorization_mul (Nat.mul_pos (hg a) (hg b)).ne' (hg r).ne',
    Nat.factorization_mul (hg a).ne' (hg b).ne',
    Nat.factorization_gcd ht.ne_zero ha.ne',
    Nat.factorization_gcd ht.ne_zero hb.ne',
    Nat.factorization_gcd ht.ne_zero hr.ne', Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, Finsupp.inf_apply, smul_eq_mul]
  omega

theorem square_subsequence_poleWeight_le_parts
    {t l : ℕ} (ht : Squarefree t) (hl : 0 < l) (δ : ℝ) :
    poleDenominatorWeight (t * l ^ 2) * (l : ℝ) ^ (1 / 2 - δ) ≤
      (t : ℝ) ^ (-1 : ℝ) * (t.gcd l : ℝ) ^ (1 / 2 : ℝ) *
        (polePowerfulPart l : ℝ) ^ (-(1 / 2 : ℝ) - δ) *
        (poleSquarefreePart l : ℝ) ^ (-1 - δ) := by
  have htpos : 0 < t := Nat.pos_of_ne_zero ht.ne_zero
  have htR : (0 : ℝ) < t := by exact_mod_cast htpos
  have hs : (0 : ℝ) < polePowerfulPart l := by exact_mod_cast polePowerfulPart_pos l
  have hr : (0 : ℝ) < poleSquarefreePart l := by exact_mod_cast poleSquarefreePart_pos l
  have hD : (0 : ℝ) < poleDenominator (t * l ^ 2) := by
    exact_mod_cast poleDenominator_pos (t * l ^ 2)
  have hn := Nat.le_of_dvd
    (Nat.mul_pos (poleDenominator_pos _) (Nat.gcd_pos_of_pos_left l htpos))
    (square_subsequence_pole_denominator_dvd ht hl)
  have hreal : (t : ℝ) ^ 2 * (polePowerfulPart l : ℝ) ^ 2 *
      (poleSquarefreePart l : ℝ) ^ 3 ≤
      (poleDenominator (t * l ^ 2) : ℝ) * (t.gcd l : ℝ) := by
    exact_mod_cast hn
  have hrroot : Real.sqrt ((poleSquarefreePart l : ℝ) ^ 3) =
      (poleSquarefreePart l : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul hr.le]
    norm_num
  have hroot : (t : ℝ) * (polePowerfulPart l : ℝ) *
      (poleSquarefreePart l : ℝ) ^ (3 / 2 : ℝ) ≤
      Real.sqrt (poleDenominator (t * l ^ 2) : ℝ) * Real.sqrt (t.gcd l : ℝ) := by
    have h := Real.sqrt_le_sqrt hreal
    simpa only [Real.sqrt_mul (mul_nonneg (sq_nonneg (t : ℝ))
        (sq_nonneg (polePowerfulPart l : ℝ))),
      Real.sqrt_mul (sq_nonneg (t : ℝ)), Real.sqrt_sq htR.le, Real.sqrt_sq hs.le,
      hrroot, Real.sqrt_mul hD.le] using h
  have hbound : poleDenominatorWeight (t * l ^ 2) ≤
      Real.sqrt (t.gcd l : ℝ) /
        ((t : ℝ) * (polePowerfulPart l : ℝ) *
          (poleSquarefreePart l : ℝ) ^ (3 / 2 : ℝ)) := by
    have hden : 0 < (t : ℝ) * (polePowerfulPart l : ℝ) *
        (poleSquarefreePart l : ℝ) ^ (3 / 2 : ℝ) := by positivity
    rw [poleDenominatorWeight, ← one_div]
    apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hD) hden).mpr
    simpa only [one_mul, mul_comm] using hroot
  have hlR : (l : ℝ) = (polePowerfulPart l : ℝ) * (poleSquarefreePart l : ℝ) := by
    exact_mod_cast (pole_factor_decomposition hl).symm
  have hsprod : (polePowerfulPart l : ℝ)⁻¹ *
      (polePowerfulPart l : ℝ) ^ (1 / 2 - δ) =
      (polePowerfulPart l : ℝ) ^ (-(1 / 2 : ℝ) - δ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hs]
    congr 1
    ring
  have hrprod : ((poleSquarefreePart l : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
      (poleSquarefreePart l : ℝ) ^ (1 / 2 - δ) =
      (poleSquarefreePart l : ℝ) ^ (-1 - δ) := by
    rw [← Real.rpow_neg hr.le, ← Real.rpow_add hr]
    congr 1
    ring
  calc
    _ ≤ (Real.sqrt (t.gcd l : ℝ) /
        ((t : ℝ) * (polePowerfulPart l : ℝ) *
          (poleSquarefreePart l : ℝ) ^ (3 / 2 : ℝ))) *
        (l : ℝ) ^ (1 / 2 - δ) :=
      mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg (Nat.cast_nonneg l) _)
    _ = (t : ℝ)⁻¹ * Real.sqrt (t.gcd l : ℝ) *
        ((polePowerfulPart l : ℝ)⁻¹ * (polePowerfulPart l : ℝ) ^ (1 / 2 - δ)) *
        (((poleSquarefreePart l : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
          (poleSquarefreePart l : ℝ) ^ (1 / 2 - δ)) := by
      rw [hlR, Real.mul_rpow hs.le hr.le, div_eq_mul_inv]
      simp only [mul_inv_rev]
      ring
    _ = _ := by rw [hsprod, hrprod, Real.sqrt_eq_rpow, Real.rpow_neg_one]

noncomputable def poleSquareSeriesParameters (n : ℕ) : (ℕ × ℕ) × ℕ :=
  (powerfulParameters ⟨polePowerfulPart (n + 1), polePowerfulPart_powerful (n + 1)⟩,
    poleSquarefreePart (n + 1))

theorem poleSquareSeriesParameters_spec (n : ℕ) :
    0 < (poleSquareSeriesParameters n).1.1 ∧
      0 < (poleSquareSeriesParameters n).1.2 ∧
      0 < (poleSquareSeriesParameters n).2 ∧
      (poleSquareSeriesParameters n).1.1 ^ 2 *
        (poleSquareSeriesParameters n).1.2 ^ 3 * (poleSquareSeriesParameters n).2 = n + 1 := by
  have hp := powerfulParameters_spec
    (⟨polePowerfulPart (n + 1), polePowerfulPart_powerful (n + 1)⟩ : {s : ℕ // Powerful s})
  refine ⟨hp.1, hp.2.1, poleSquarefreePart_pos (n + 1), ?_⟩
  dsimp only [poleSquareSeriesParameters]
  rw [hp.2.2.2]
  exact pole_factor_decomposition (Nat.succ_pos n)

theorem poleSquareSeriesParameters_injective : Function.Injective poleSquareSeriesParameters := by
  intro n m h
  have he := congrArg (fun abr : (ℕ × ℕ) × ℕ => abr.1.1 ^ 2 * abr.1.2 ^ 3 * abr.2) h
  rw [(poleSquareSeriesParameters_spec n).2.2.2,
    (poleSquareSeriesParameters_spec m).2.2.2] at he
  omega

theorem square_subsequence_poleWeight_le_parameters
    {t : ℕ} (ht : Squarefree t) (δ : ℝ) (n : ℕ) :
    poleDenominatorWeight (t * (n + 1) ^ 2) * ((n + 1 : ℕ) : ℝ) ^ (1 / 2 - δ) ≤
      (t : ℝ) ^ (-1 : ℝ) *
        ((gcdPowerWeight t (1 + 2 * δ) (poleSquareSeriesParameters n).1.1 *
          gcdPowerWeight t (3 / 2 + 3 * δ) (poleSquareSeriesParameters n).1.2) *
          gcdPowerWeight t (1 + δ) (poleSquareSeriesParameters n).2) := by
  let a := (poleSquareSeriesParameters n).1.1
  let b := (poleSquareSeriesParameters n).1.2
  let r := (poleSquareSeriesParameters n).2
  have hp := poleSquareSeriesParameters_spec n
  have ha : 0 < a := hp.1
  have hb : 0 < b := hp.2.1
  have hr : 0 < r := hp.2.2.1
  have habr : a ^ 2 * b ^ 3 * r = n + 1 := hp.2.2.2
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have htpos : 0 < t := Nat.pos_of_ne_zero ht.ne_zero
  have hga (k : ℕ) : 0 < t.gcd k := Nat.gcd_pos_of_pos_left k htpos
  have hg := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (hga a) (hga b)) (hga r))
    (squarefree_gcd_sq_mul_cube_mul_dvd ht ha hb hr)
  rw [habr] at hg
  have hgR : (t.gcd (n + 1) : ℝ) ≤
      (t.gcd a : ℝ) * (t.gcd b : ℝ) * (t.gcd r : ℝ) := by exact_mod_cast hg
  have hgp : (t.gcd (n + 1) : ℝ) ^ (1 / 2 : ℝ) ≤
      (t.gcd a : ℝ) ^ (1 / 2 : ℝ) * (t.gcd b : ℝ) ^ (1 / 2 : ℝ) *
        (t.gcd r : ℝ) ^ (1 / 2 : ℝ) := by
    have h := Real.rpow_le_rpow (Nat.cast_nonneg _) hgR (by norm_num : (0 : ℝ) ≤ 1 / 2)
    simpa only [Real.mul_rpow (mul_nonneg (Nat.cast_nonneg (t.gcd a))
        (Nat.cast_nonneg (t.gcd b))) (Nat.cast_nonneg (t.gcd r)),
      Real.mul_rpow (Nat.cast_nonneg (t.gcd a)) (Nat.cast_nonneg (t.gcd b))] using h
  have hs : (polePowerfulPart (n + 1) : ℝ) ^ (-(1 / 2 : ℝ) - δ) =
      (a : ℝ) ^ (-(1 + 2 * δ)) * (b : ℝ) ^ (-(3 / 2 + 3 * δ)) := by
    have hab : a ^ 2 * b ^ 3 = polePowerfulPart (n + 1) :=
      (powerfulParameters_spec
        (⟨polePowerfulPart (n + 1), polePowerfulPart_powerful (n + 1)⟩ :
          {s : ℕ // Powerful s})).2.2.2
    have habR : (polePowerfulPart (n + 1) : ℝ) = (a : ℝ) ^ 2 * (b : ℝ) ^ 3 := by
      exact_mod_cast hab.symm
    rw [habR, Real.mul_rpow (pow_nonneg haR.le _) (pow_nonneg hbR.le _),
      ← Real.rpow_natCast_mul haR.le, ← Real.rpow_natCast_mul hbR.le]
    congr 2 <;> push_cast <;> ring
  calc
    _ ≤ (t : ℝ) ^ (-1 : ℝ) * (t.gcd (n + 1) : ℝ) ^ (1 / 2 : ℝ) *
        (polePowerfulPart (n + 1) : ℝ) ^ (-(1 / 2 : ℝ) - δ) *
        (poleSquarefreePart (n + 1) : ℝ) ^ (-1 - δ) :=
      square_subsequence_poleWeight_le_parts ht (Nat.succ_pos n) δ
    _ ≤ (t : ℝ) ^ (-1 : ℝ) *
        ((t.gcd a : ℝ) ^ (1 / 2 : ℝ) * (t.gcd b : ℝ) ^ (1 / 2 : ℝ) *
          (t.gcd r : ℝ) ^ (1 / 2 : ℝ)) *
        (polePowerfulPart (n + 1) : ℝ) ^ (-(1 / 2 : ℝ) - δ) *
        (poleSquarefreePart (n + 1) : ℝ) ^ (-1 - δ) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      exact mul_le_mul_of_nonneg_left hgp (Real.rpow_nonneg (Nat.cast_nonneg t) _)
    _ = _ := by
      rw [hs, show (-1 : ℝ) - δ = -(1 + δ) by ring]
      change _ = (t : ℝ) ^ (-1 : ℝ) *
        ((gcdPowerWeight t (1 + 2 * δ) a * gcdPowerWeight t (3 / 2 + 3 * δ) b) *
          gcdPowerWeight t (1 + δ) r)
      change (t : ℝ) ^ (-1 : ℝ) * _ * _ * (r : ℝ) ^ (-(1 + δ)) = _
      unfold gcdPowerWeight
      ring

#print axioms squarefree_gcd_sq_mul_cube_mul_dvd
#print axioms square_subsequence_poleWeight_le_parts
#print axioms poleSquareSeriesParameters_injective
#print axioms square_subsequence_poleWeight_le_parameters

end EllipticFirstMoment
