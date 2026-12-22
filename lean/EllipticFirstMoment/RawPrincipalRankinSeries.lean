import EllipticFirstMoment.RawPrincipalDenominator
import EllipticFirstMoment.SquareSubsequencePoleWeight

/-! # A uniform Rankin series for the raw principal denominator

The period remains in the actual denominator W(c,k). The positive index
k is mapped injectively to its genuine square-times-cube-times-squarefree
parameters. Two square-root gcd series and one ordinary gcd series prove
the weighted summability. Every constant is chosen before the squarefree
period. The last comparisons strip a fixed factor c₀ from c=c₀c₁.

Development source outside batch 008; compilation and axiom audit pending.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

noncomputable def gcdFullPowerWeight (c : ℕ) (u : ℝ) (n : ℕ) : ℝ :=
  (c.gcd n : ℝ) * (n : ℝ) ^ (-u)

theorem gcdFullPowerWeight_nonneg (c : ℕ) (u : ℝ) (n : ℕ) :
    0 ≤ gcdFullPowerWeight c u n := by
  unfold gcdFullPowerWeight
  positivity

theorem gcdFullPowerWeight_le_quotient {c : ℕ} (hc : 0 < c) {u : ℝ}
    (hu : 1 ≤ u) (n : ℕ) :
    gcdFullPowerWeight c u n ≤ ((n / c.gcd n : ℕ) : ℝ) ^ (-u) := by
  have hd : 0 < c.gcd n := Nat.gcd_pos_of_pos_left n hc
  have hdR : (0 : ℝ) < c.gcd n := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ c.gcd n := by exact_mod_cast hd
  have he : (n : ℝ) = (c.gcd n : ℝ) * ((n / c.gcd n : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right c n)).symm
  calc
    gcdFullPowerWeight c u n =
        (c.gcd n : ℝ) ^ (1 - u) * ((n / c.gcd n : ℕ) : ℝ) ^ (-u) := by
      unfold gcdFullPowerWeight
      rw [he, Real.mul_rpow hdR.le (Nat.cast_nonneg _)]
      rw [show (1 : ℝ) - u = 1 + -u by ring, Real.rpow_add hdR, Real.rpow_one]
      ring
    _ ≤ 1 * ((n / c.gcd n : ℕ) : ℝ) ^ (-u) :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_one_of_one_le_of_nonpos hd1 (by linarith))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = _ := one_mul _

theorem gcdFullPowerWeight_summable {c : ℕ} (hc : 0 < c) {u : ℝ} (hu : 1 < u) :
    Summable (gcdFullPowerWeight c u) := by
  have hd : Summable (fun _ : {d : ℕ // d ∈ c.divisors} => (1 : ℝ)) :=
    Summable.of_finite
  have hm : Summable (fun m : ℕ => (m : ℝ) ^ (-u)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hp : Summable (fun dm : {d : ℕ // d ∈ c.divisors} × ℕ =>
      (1 : ℝ) * (dm.2 : ℝ) ^ (-u)) :=
    hd.mul_of_nonneg hm (fun _ => zero_le_one)
      (fun m => Real.rpow_nonneg (Nat.cast_nonneg m) _)
  have hcomp := hp.comp_injective (gcdSeriesParameters_injective hc)
  apply Summable.of_nonneg_of_le (gcdFullPowerWeight_nonneg c u) _ hcomp
  intro n
  simpa only [Function.comp_apply, gcdSeriesParameters, one_mul] using
    gcdFullPowerWeight_le_quotient hc hu.le n

theorem gcdFullPowerWeight_tsum_le {c : ℕ} (hc : 0 < c) {u : ℝ} (hu : 1 < u) :
    (∑' n : ℕ, gcdFullPowerWeight c u n) ≤
      (c.divisors.card : ℝ) * ∑' m : ℕ, (m : ℝ) ^ (-u) := by
  have hd : Summable (fun _ : {d : ℕ // d ∈ c.divisors} => (1 : ℝ)) :=
    Summable.of_finite
  have hm : Summable (fun m : ℕ => (m : ℝ) ^ (-u)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hp : Summable (fun dm : {d : ℕ // d ∈ c.divisors} × ℕ =>
      (1 : ℝ) * (dm.2 : ℝ) ^ (-u)) :=
    hd.mul_of_nonneg hm (fun _ => zero_le_one)
      (fun m => Real.rpow_nonneg (Nat.cast_nonneg m) _)
  have hcomp := hp.comp_injective (gcdSeriesParameters_injective hc)
  have hpoint (n : ℕ) : gcdFullPowerWeight c u n ≤
      (1 : ℝ) * (((gcdSeriesParameters hc n).2 : ℕ) : ℝ) ^ (-u) := by
    simpa only [gcdSeriesParameters, one_mul] using gcdFullPowerWeight_le_quotient hc hu.le n
  calc
    _ ≤ ∑' n : ℕ, (1 : ℝ) * (((gcdSeriesParameters hc n).2 : ℕ) : ℝ) ^ (-u) :=
      (gcdFullPowerWeight_summable hc hu).tsum_le_tsum hpoint hcomp
    _ ≤ ∑' dm : {d : ℕ // d ∈ c.divisors} × ℕ, (1 : ℝ) * (dm.2 : ℝ) ^ (-u) :=
      tsum_comp_le_tsum_of_inj hp
        (fun dm => mul_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (gcdSeriesParameters_injective hc)
    _ = _ := by
      rw [← hd.tsum_mul_tsum hm hp]
      simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        nsmul_eq_mul, mul_one]

theorem rawPrincipalDenominatorWeight_nonneg (c k : ℕ) :
    0 ≤ rawPrincipalDenominatorWeight c k := by
  unfold rawPrincipalDenominatorWeight
  exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem poleSquareSeriesParameters_squarefree (n : ℕ) :
    Squarefree (poleSquareSeriesParameters n).2 :=
  poleSquarefreePart_squarefree (n + 1)

/-- Taking square roots of the proved integer divisibility comparison. -/
theorem rawPrincipalDenominatorWeight_le_parameters_fraction {c a b r k : ℕ}
    (hc : Squarefree c) (ha : 0 < a) (hb : 0 < b) (hr : Squarefree r)
    (hprod : a ^ 2 * b ^ 3 * r = k) :
    rawPrincipalDenominatorWeight c k ≤
      (Real.sqrt (c.gcd a : ℝ) * Real.sqrt (c.gcd b : ℝ) * (c.gcd r : ℝ)) /
        (Real.sqrt (c : ℝ) * (a : ℝ) * (b : ℝ) ^ (3 / 2 : ℝ) * (r : ℝ)) := by
  have hcR : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc.ne_zero
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hrR : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr.ne_zero
  have hD : (0 : ℝ) < rawPrincipalDenominator c k := by
    exact_mod_cast rawPrincipalDenominator_pos c k
  have hg (n : ℕ) : 0 < c.gcd n :=
    Nat.gcd_pos_of_pos_left n (Nat.pos_of_ne_zero hc.ne_zero)
  have hn := Nat.le_of_dvd
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (rawPrincipalDenominator_pos c k) (hg a))
      (hg b)) (pow_pos (hg r) 2))
    (raw_squarefree_denominator_parameters_dvd hc ha hb hr hprod)
  have hreal : (c : ℝ) * (c.gcd k : ℝ) * (a : ℝ) ^ 2 * (b : ℝ) ^ 3 *
      (r : ℝ) ^ 2 ≤
      (rawPrincipalDenominator c k : ℝ) * (c.gcd a : ℝ) * (c.gcd b : ℝ) *
        (c.gcd r : ℝ) ^ 2 := by exact_mod_cast hn
  have hbroot : Real.sqrt ((b : ℝ) ^ 3) = (b : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul hbR.le]
    norm_num
  have hroot : Real.sqrt (c : ℝ) * Real.sqrt (c.gcd k : ℝ) * (a : ℝ) *
      (b : ℝ) ^ (3 / 2 : ℝ) * (r : ℝ) ≤
      Real.sqrt (rawPrincipalDenominator c k : ℝ) * Real.sqrt (c.gcd a : ℝ) *
        Real.sqrt (c.gcd b : ℝ) * (c.gcd r : ℝ) := by
    have h := Real.sqrt_le_sqrt hreal
    rw [Real.sqrt_mul' _ (sq_nonneg (r : ℝ)),
      Real.sqrt_mul' _ (pow_nonneg hbR.le 3),
      Real.sqrt_mul' _ (sq_nonneg (a : ℝ)), Real.sqrt_mul hcR.le,
      Real.sqrt_mul' _ (sq_nonneg (c.gcd r : ℝ)),
      Real.sqrt_mul' _ (Nat.cast_nonneg (c.gcd b)), Real.sqrt_mul hD.le,
      Real.sqrt_sq hrR.le, Real.sqrt_sq haR.le,
      Real.sqrt_sq (Nat.cast_nonneg (c.gcd r)), hbroot] at h
    exact h
  have hden : 0 < Real.sqrt (c : ℝ) * (a : ℝ) *
      (b : ℝ) ^ (3 / 2 : ℝ) * (r : ℝ) := by positivity
  unfold rawPrincipalDenominatorWeight
  apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hD) hden).mpr
  convert hroot using 1 <;> ring

theorem rawPrincipalDenominatorWeight_rankin_le_parameters
    {c : ℕ} (hc : Squarefree c) (s : ℝ) (n : ℕ) :
    rawPrincipalDenominatorWeight c (n + 1) * ((n + 1 : ℕ) : ℝ) ^ (-s) ≤
      (c : ℝ) ^ (-(1 / 2 : ℝ)) *
        ((gcdPowerWeight c (1 + 2 * s) (poleSquareSeriesParameters n).1.1 *
          gcdPowerWeight c (3 / 2 + 3 * s) (poleSquareSeriesParameters n).1.2) *
          gcdFullPowerWeight c (1 + s) (poleSquareSeriesParameters n).2) := by
  let a := (poleSquareSeriesParameters n).1.1
  let b := (poleSquareSeriesParameters n).1.2
  let r := (poleSquareSeriesParameters n).2
  have hp := poleSquareSeriesParameters_spec n
  have ha : 0 < a := hp.1
  have hb : 0 < b := hp.2.1
  have hr : Squarefree r := poleSquareSeriesParameters_squarefree n
  have habr : a ^ 2 * b ^ 3 * r = n + 1 := hp.2.2.2
  have hcR : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc.ne_zero
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hrR : (0 : ℝ) < r := by exact_mod_cast hp.2.2.1
  have hkpow : ((n + 1 : ℕ) : ℝ) ^ (-s) =
      (a : ℝ) ^ (-2 * s) * (b : ℝ) ^ (-3 * s) * (r : ℝ) ^ (-s) := by
    have he : ((n + 1 : ℕ) : ℝ) = (a : ℝ) ^ 2 * (b : ℝ) ^ 3 * (r : ℝ) := by
      exact_mod_cast habr.symm
    rw [he, Real.mul_rpow (mul_nonneg (sq_nonneg _) (pow_nonneg hbR.le 3)) hrR.le,
      Real.mul_rpow (sq_nonneg _) (pow_nonneg hbR.le 3),
      ← Real.rpow_natCast_mul haR.le, ← Real.rpow_natCast_mul hbR.le]
    norm_num only [Nat.cast_ofNat]
    congr 2 <;> congr 1 <;> ring
  have haMerge : (a : ℝ)⁻¹ * (a : ℝ) ^ (-2 * s) = (a : ℝ) ^ (-(1 + 2 * s)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add haR]
    congr 1
    ring
  have hbMerge : ((b : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (b : ℝ) ^ (-3 * s) =
      (b : ℝ) ^ (-(3 / 2 + 3 * s)) := by
    rw [← Real.rpow_neg hbR.le, ← Real.rpow_add hbR]
    congr 1
    ring
  have hrMerge : (r : ℝ)⁻¹ * (r : ℝ) ^ (-s) = (r : ℝ) ^ (-(1 + s)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hrR]
    congr 1
    ring
  have hcInv : (Real.sqrt (c : ℝ))⁻¹ = (c : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hcR.le, Real.sqrt_eq_rpow]
  calc
    _ ≤ ((Real.sqrt (c.gcd a : ℝ) * Real.sqrt (c.gcd b : ℝ) * (c.gcd r : ℝ)) /
        (Real.sqrt (c : ℝ) * (a : ℝ) * (b : ℝ) ^ (3 / 2 : ℝ) * (r : ℝ))) *
        ((n + 1 : ℕ) : ℝ) ^ (-s) :=
      mul_le_mul_of_nonneg_right
        (rawPrincipalDenominatorWeight_le_parameters_fraction hc ha hb hr habr)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = (Real.sqrt (c : ℝ))⁻¹ *
        ((Real.sqrt (c.gcd a : ℝ) * ((a : ℝ)⁻¹ * (a : ℝ) ^ (-2 * s))) *
          (Real.sqrt (c.gcd b : ℝ) *
            (((b : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (b : ℝ) ^ (-3 * s)))) *
        ((c.gcd r : ℝ) * ((r : ℝ)⁻¹ * (r : ℝ) ^ (-s))) := by
      rw [hkpow, div_eq_mul_inv]
      simp only [mul_inv_rev]
      ring
    _ = _ := by
      rw [haMerge, hbMerge, hrMerge, hcInv]
      simp only [gcdPowerWeight, gcdFullPowerWeight, Real.sqrt_eq_rpow]
      ring

theorem rawPrincipalRankin_summable {s : ℝ} (hs : 0 < s)
    {c : ℕ} (hc : Squarefree c) :
    Summable (fun n : ℕ => rawPrincipalDenominatorWeight c (n + 1) *
      ((n + 1 : ℕ) : ℝ) ^ (-s)) := by
  have hcpos := Nat.pos_of_ne_zero hc.ne_zero
  have h1 := gcdPowerWeight_summable hcpos (by linarith : (1 : ℝ) < 1 + 2 * s)
  have h2 := gcdPowerWeight_summable hcpos (by linarith : (1 : ℝ) < 3 / 2 + 3 * s)
  have h3 := gcdFullPowerWeight_summable hcpos (by linarith : (1 : ℝ) < 1 + s)
  have h12 : Summable (fun ab : ℕ × ℕ =>
      gcdPowerWeight c (1 + 2 * s) ab.1 * gcdPowerWeight c (3 / 2 + 3 * s) ab.2) :=
    h1.mul_of_nonneg h2 (gcdPowerWeight_nonneg c (1 + 2 * s))
      (gcdPowerWeight_nonneg c (3 / 2 + 3 * s))
  have h123 : Summable (fun abr : (ℕ × ℕ) × ℕ =>
      (gcdPowerWeight c (1 + 2 * s) abr.1.1 * gcdPowerWeight c (3 / 2 + 3 * s) abr.1.2) *
        gcdFullPowerWeight c (1 + s) abr.2) :=
    h12.mul_of_nonneg h3
      (fun ab => mul_nonneg (gcdPowerWeight_nonneg _ _ ab.1)
        (gcdPowerWeight_nonneg _ _ ab.2)) (gcdFullPowerWeight_nonneg c (1 + s))
  exact Summable.of_nonneg_of_le
    (fun n => mul_nonneg (rawPrincipalDenominatorWeight_nonneg c (n + 1))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (rawPrincipalDenominatorWeight_rankin_le_parameters hc s)
    ((h123.mul_left ((c : ℝ) ^ (-(1 / 2 : ℝ)))).comp_injective
      poleSquareSeriesParameters_injective)

/-- The p-series constant is independent of the squarefree period c. -/
theorem rawPrincipalRankin_tsum_le_divisors {s : ℝ} (hs : 0 < s)
    {c : ℕ} (hc : Squarefree c) :
    (∑' n : ℕ, rawPrincipalDenominatorWeight c (n + 1) *
      ((n + 1 : ℕ) : ℝ) ^ (-s)) ≤
      (c : ℝ) ^ (-(1 / 2 : ℝ)) * (c.divisors.card : ℝ) ^ 3 *
        ((∑' a : ℕ, (a : ℝ) ^ (-(1 + 2 * s))) *
          (∑' b : ℕ, (b : ℝ) ^ (-(3 / 2 + 3 * s))) *
          ∑' r : ℕ, (r : ℝ) ^ (-(1 + s))) := by
  have hcpos := Nat.pos_of_ne_zero hc.ne_zero
  have hu1 : (1 : ℝ) < 1 + 2 * s := by linarith
  have hu2 : (1 : ℝ) < 3 / 2 + 3 * s := by linarith
  have hu3 : (1 : ℝ) < 1 + s := by linarith
  have h1 := gcdPowerWeight_summable hcpos hu1
  have h2 := gcdPowerWeight_summable hcpos hu2
  have h3 := gcdFullPowerWeight_summable hcpos hu3
  have h12 : Summable (fun ab : ℕ × ℕ =>
      gcdPowerWeight c (1 + 2 * s) ab.1 * gcdPowerWeight c (3 / 2 + 3 * s) ab.2) :=
    h1.mul_of_nonneg h2 (gcdPowerWeight_nonneg c (1 + 2 * s))
      (gcdPowerWeight_nonneg c (3 / 2 + 3 * s))
  let f : (ℕ × ℕ) × ℕ → ℝ := fun abr =>
    (gcdPowerWeight c (1 + 2 * s) abr.1.1 * gcdPowerWeight c (3 / 2 + 3 * s) abr.1.2) *
      gcdFullPowerWeight c (1 + s) abr.2
  have hf : Summable f := h12.mul_of_nonneg h3
    (fun ab => mul_nonneg (gcdPowerWeight_nonneg _ _ ab.1)
      (gcdPowerWeight_nonneg _ _ ab.2)) (gcdFullPowerWeight_nonneg c (1 + s))
  have hfn (abr : (ℕ × ℕ) × ℕ) : 0 ≤ f abr :=
    mul_nonneg (mul_nonneg (gcdPowerWeight_nonneg _ _ _) (gcdPowerWeight_nonneg _ _ _))
      (gcdFullPowerWeight_nonneg _ _ _)
  have hcomp := (hf.mul_left ((c : ℝ) ^ (-(1 / 2 : ℝ)))).comp_injective
    poleSquareSeriesParameters_injective
  have hz (u : ℝ) : 0 ≤ ∑' n : ℕ, (n : ℝ) ^ (-u) :=
    tsum_nonneg (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hb12 := mul_le_mul (gcdPowerWeight_tsum_le hcpos hu1)
    (gcdPowerWeight_tsum_le hcpos hu2)
    (tsum_nonneg (gcdPowerWeight_nonneg c (3 / 2 + 3 * s)))
    (mul_nonneg (Nat.cast_nonneg _) (hz (1 + 2 * s)))
  have hb123 := mul_le_mul hb12 (gcdFullPowerWeight_tsum_le hcpos hu3)
    (tsum_nonneg (gcdFullPowerWeight_nonneg c (1 + s)))
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hz (1 + 2 * s)))
      (mul_nonneg (Nat.cast_nonneg _) (hz (3 / 2 + 3 * s))))
  calc
    _ ≤ ∑' n : ℕ, (c : ℝ) ^ (-(1 / 2 : ℝ)) * f (poleSquareSeriesParameters n) :=
      (rawPrincipalRankin_summable hs hc).tsum_le_tsum
        (rawPrincipalDenominatorWeight_rankin_le_parameters hc s) hcomp
    _ ≤ ∑' abr : (ℕ × ℕ) × ℕ, (c : ℝ) ^ (-(1 / 2 : ℝ)) * f abr :=
      tsum_comp_le_tsum_of_inj (hf.mul_left _)
        (fun abr => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg c) _) (hfn abr))
        poleSquareSeriesParameters_injective
    _ = (c : ℝ) ^ (-(1 / 2 : ℝ)) *
        (((∑' a : ℕ, gcdPowerWeight c (1 + 2 * s) a) *
          ∑' b : ℕ, gcdPowerWeight c (3 / 2 + 3 * s) b) *
          ∑' r : ℕ, gcdFullPowerWeight c (1 + s) r) := by
      rw [tsum_mul_left]
      congr 1
      dsimp only [f]
      rw [← h12.tsum_mul_tsum h3 hf, ← h1.tsum_mul_tsum h2 h12]
    _ ≤ (c : ℝ) ^ (-(1 / 2 : ℝ)) *
        (((c.divisors.card : ℝ) * ∑' a : ℕ, (a : ℝ) ^ (-(1 + 2 * s))) *
          ((c.divisors.card : ℝ) * ∑' b : ℕ, (b : ℝ) ^ (-(3 / 2 + 3 * s))) *
          ((c.divisors.card : ℝ) * ∑' r : ℕ, (r : ℝ) ^ (-(1 + s)))) :=
      mul_le_mul_of_nonneg_left hb123 (Real.rpow_nonneg (Nat.cast_nonneg c) _)
    _ = _ := by ring

theorem rawPrincipalRankin_uniform_tsum {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℕ, Squarefree c →
      (∑' n : ℕ, rawPrincipalDenominatorWeight c (n + 1) *
        ((n + 1 : ℕ) : ℝ) ^ (-s)) ≤
        C * (c : ℝ) ^ (-(1 / 2 : ℝ)) * (c.divisors.card : ℝ) ^ 3 := by
  let B : ℝ := (∑' a : ℕ, (a : ℝ) ^ (-(1 + 2 * s))) *
    (∑' b : ℕ, (b : ℝ) ^ (-(3 / 2 + 3 * s))) *
    ∑' r : ℕ, (r : ℝ) ^ (-(1 + s))
  have hz (u : ℝ) : 0 ≤ ∑' n : ℕ, (n : ℝ) ^ (-u) :=
    tsum_nonneg (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (hz _) (hz _)) (hz _)
  refine ⟨1 + B, by linarith, ?_⟩
  intro c hc
  calc
    _ ≤ (c : ℝ) ^ (-(1 / 2 : ℝ)) * (c.divisors.card : ℝ) ^ 3 * B :=
      rawPrincipalRankin_tsum_le_divisors hs hc
    _ ≤ (c : ℝ) ^ (-(1 / 2 : ℝ)) * (c.divisors.card : ℝ) ^ 3 * (1 + B) :=
      mul_le_mul_of_nonneg_left (by linarith)
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg c) _) (by positivity))
    _ = _ := by ring

theorem rawPrincipalRankin_uniform_sum {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℕ, Squarefree c → ∀ T : Finset ℕ,
      (∀ k ∈ T, 0 < k) →
      (∑ k ∈ T, rawPrincipalDenominatorWeight c k * (k : ℝ) ^ (-s)) ≤
        C * (c : ℝ) ^ (-(1 / 2 : ℝ)) * (c.divisors.card : ℝ) ^ 3 := by
  obtain ⟨C, hC, hbound⟩ := rawPrincipalRankin_uniform_tsum hs
  refine ⟨C, hC, ?_⟩
  intro c hc T hT
  have he : (∑ k ∈ T, rawPrincipalDenominatorWeight c k * (k : ℝ) ^ (-s)) =
      ∑ n ∈ T.image (fun k => k - 1), rawPrincipalDenominatorWeight c (n + 1) *
        ((n + 1 : ℕ) : ℝ) ^ (-s) := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro k hk
      rw [Nat.sub_add_cancel (hT k hk)]
    · intro a ha b hb hab
      change a - 1 = b - 1 at hab
      have := hT a ha
      have := hT b hb
      omega
  rw [he]
  exact ((rawPrincipalRankin_summable hs hc).sum_le_tsum _
    (fun n _ => mul_nonneg (rawPrincipalDenominatorWeight_nonneg c (n + 1))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))).trans (hbound c hc)

theorem rawPrincipalDenominatorWeight_rankin {s K : ℝ} (hs : 0 ≤ s)
    {c k : ℕ} (hk : 0 < k) (hkK : (k : ℝ) ≤ K) :
    rawPrincipalDenominatorWeight c k ≤ K ^ s *
      (rawPrincipalDenominatorWeight c k * (k : ℝ) ^ (-s)) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have he : rawPrincipalDenominatorWeight c k = (k : ℝ) ^ s *
      (rawPrincipalDenominatorWeight c k * (k : ℝ) ^ (-s)) := by
    rw [mul_left_comm, ← Real.rpow_add hkR, add_neg_cancel, Real.rpow_zero, mul_one]
  calc
    _ = (k : ℝ) ^ s * (rawPrincipalDenominatorWeight c k * (k : ℝ) ^ (-s)) := he
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hkR.le hkK hs)
      (mul_nonneg (rawPrincipalDenominatorWeight_nonneg c k) (Real.rpow_nonneg hkR.le _))

/-- The finite Rankin estimate uses only the upper endpoint of the interval. -/
theorem rawPrincipalRankin_uniform_upper_sum {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℕ, Squarefree c → ∀ K : ℝ, 0 < K →
      ∀ T : Finset ℕ, (∀ k ∈ T, 0 < k ∧ (k : ℝ) ≤ K) →
      (∑ k ∈ T, rawPrincipalDenominatorWeight c k) ≤
        C * (c : ℝ) ^ (-(1 / 2 : ℝ)) * (c.divisors.card : ℝ) ^ 3 * K ^ s := by
  obtain ⟨C, hC, hbound⟩ := rawPrincipalRankin_uniform_sum hs
  refine ⟨C, hC, ?_⟩
  intro c hc K hK T hT
  calc
    _ ≤ ∑ k ∈ T, K ^ s * (rawPrincipalDenominatorWeight c k * (k : ℝ) ^ (-s)) :=
      Finset.sum_le_sum (fun k hk => rawPrincipalDenominatorWeight_rankin hs.le
        (hT k hk).1 (hT k hk).2)
    _ = K ^ s * ∑ k ∈ T, rawPrincipalDenominatorWeight c k * (k : ℝ) ^ (-s) := by
      rw [Finset.mul_sum]
    _ ≤ K ^ s * (C * (c : ℝ) ^ (-(1 / 2 : ℝ)) * (c.divisors.card : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left (hbound c hc T (fun k hk => (hT k hk).1))
        (Real.rpow_nonneg hK.le _)
    _ = _ := by ring

/-- Multiplying the period can only enlarge its divisibility denominator. -/
theorem rawPrincipalDenominator_dvd_mul_period {c0 c1 k : ℕ}
    (hc0 : 0 < c0) (hc1 : 0 < c1) (hk : 0 < k) :
    rawPrincipalDenominator c1 k ∣ rawPrincipalDenominator (c0 * c1) k := by
  apply (Nat.factorization_le_iff_dvd (rawPrincipalDenominator_pos c1 k).ne'
    (rawPrincipalDenominator_pos (c0 * c1) k).ne').mp
  intro p
  rw [rawPrincipalDenominator_factorization hc1 hk,
    rawPrincipalDenominator_factorization (Nat.mul_pos hc0 hc1) hk,
    Nat.factorization_mul hc0.ne' hc1.ne', Finsupp.add_apply]
  omega

theorem raw_gcd_mul_period_dvd {c0 c1 k : ℕ}
    (hc0 : 0 < c0) (hc1 : 0 < c1) (hk : 0 < k) :
    (c0 * c1).gcd k ∣ c0 * c1.gcd k := by
  have hg := Nat.gcd_pos_of_pos_left k hc1
  apply (Nat.factorization_le_iff_dvd
    (Nat.gcd_pos_of_pos_left k (Nat.mul_pos hc0 hc1)).ne'
    (Nat.mul_pos hc0 hg).ne').mp
  intro p
  simp only [Nat.factorization_gcd (Nat.mul_pos hc0 hc1).ne' hk.ne',
    Nat.factorization_mul hc0.ne' hc1.ne', Nat.factorization_mul hc0.ne' hg.ne',
    Nat.factorization_gcd hc1.ne' hk.ne', Finsupp.inf_apply, Finsupp.add_apply]
  omega

/-- No coprimality between c₀ and c₁ is needed for this fixed-factor loss. -/
theorem rawPrincipalDenominatorWeight_mul_period_le {c0 c1 k : ℕ}
    (hc0 : 0 < c0) (hc1 : 0 < c1) (hk : 0 < k) :
    rawPrincipalDenominatorWeight (c0 * c1) k ≤
      Real.sqrt (c0 : ℝ) * rawPrincipalDenominatorWeight c1 k := by
  have hgn := Nat.le_of_dvd
    (Nat.mul_pos hc0 (Nat.gcd_pos_of_pos_left k hc1))
    (raw_gcd_mul_period_dvd hc0 hc1 hk)
  have hgR : ((c0 * c1).gcd k : ℝ) ≤ (c0 : ℝ) * (c1.gcd k : ℝ) := by
    exact_mod_cast hgn
  have hgroot : Real.sqrt ((c0 * c1).gcd k : ℝ) ≤
      Real.sqrt (c0 : ℝ) * Real.sqrt (c1.gcd k : ℝ) := by
    simpa only [Real.sqrt_mul (Nat.cast_nonneg c0)] using Real.sqrt_le_sqrt hgR
  have hdn := Nat.le_of_dvd (rawPrincipalDenominator_pos (c0 * c1) k)
    (rawPrincipalDenominator_dvd_mul_period hc0 hc1 hk)
  have hdR : (rawPrincipalDenominator c1 k : ℝ) ≤
      (rawPrincipalDenominator (c0 * c1) k : ℝ) := by exact_mod_cast hdn
  have hD : (0 : ℝ) < rawPrincipalDenominator c1 k := by
    exact_mod_cast rawPrincipalDenominator_pos c1 k
  calc
    _ ≤ (Real.sqrt (c0 : ℝ) * Real.sqrt (c1.gcd k : ℝ)) /
        Real.sqrt (rawPrincipalDenominator (c0 * c1) k : ℝ) :=
      div_le_div_of_nonneg_right hgroot (Real.sqrt_nonneg _)
    _ ≤ (Real.sqrt (c0 : ℝ) * Real.sqrt (c1.gcd k : ℝ)) /
        Real.sqrt (rawPrincipalDenominator c1 k : ℝ) :=
      div_le_div_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (Real.sqrt_pos.mpr hD) (Real.sqrt_le_sqrt hdR)
    _ = _ := by unfold rawPrincipalDenominatorWeight; ring

theorem rawPrincipalPeriod_sqrt_scale {c0 c1 : ℕ} (hc0 : 0 < c0) (hc1 : 0 < c1) :
    Real.sqrt (c0 : ℝ) * (c1 : ℝ) ^ (-(1 / 2 : ℝ)) =
      (c0 : ℝ) * ((c0 * c1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hc0R : (0 : ℝ) < c0 := by exact_mod_cast hc0
  have hc1R : (0 : ℝ) < c1 := by exact_mod_cast hc1
  have h0 : (c0 : ℝ) * (c0 : ℝ) ^ (-(1 / 2 : ℝ)) = (c0 : ℝ) ^ (1 / 2 : ℝ) := by
    calc
      _ = (c0 : ℝ) ^ (1 : ℝ) * (c0 : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hc0R]; norm_num
  rw [Nat.cast_mul, Real.mul_rpow hc0R.le hc1R.le, Real.sqrt_eq_rpow, ← mul_assoc, h0]

theorem rawPrincipalRankin_fixedFactor_summable {s : ℝ} (hs : 0 < s)
    {c0 c1 : ℕ} (hc0 : 0 < c0) (hc1 : Squarefree c1) :
    Summable (fun n : ℕ => rawPrincipalDenominatorWeight (c0 * c1) (n + 1) *
      ((n + 1 : ℕ) : ℝ) ^ (-s)) := by
  have hc1pos := Nat.pos_of_ne_zero hc1.ne_zero
  apply Summable.of_nonneg_of_le
    (fun n => mul_nonneg (rawPrincipalDenominatorWeight_nonneg _ _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) _
    ((rawPrincipalRankin_summable hs hc1).mul_left (Real.sqrt (c0 : ℝ)))
  intro n
  have h := mul_le_mul_of_nonneg_right
    (rawPrincipalDenominatorWeight_mul_period_le hc0 hc1pos (Nat.succ_pos n))
    (Real.rpow_nonneg (Nat.cast_nonneg (n + 1)) (-s))
  simpa only [mul_assoc] using h

theorem rawPrincipalRankin_fixedFactor_uniform_tsum {s : ℝ} (hs : 0 < s)
    (c0 : ℕ) (hc0 : 0 < c0) :
    ∃ C : ℝ, 0 < C ∧ ∀ c1 : ℕ, Squarefree c1 →
      (∑' n : ℕ, rawPrincipalDenominatorWeight (c0 * c1) (n + 1) *
        ((n + 1 : ℕ) : ℝ) ^ (-s)) ≤
        C * ((c0 * c1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * (c1.divisors.card : ℝ) ^ 3 := by
  obtain ⟨C, hC, hbound⟩ := rawPrincipalRankin_uniform_tsum hs
  refine ⟨C * c0, mul_pos hC (by exact_mod_cast hc0), ?_⟩
  intro c1 hc1
  have hc1pos := Nat.pos_of_ne_zero hc1.ne_zero
  calc
    _ ≤ ∑' n : ℕ, Real.sqrt (c0 : ℝ) *
        (rawPrincipalDenominatorWeight c1 (n + 1) * ((n + 1 : ℕ) : ℝ) ^ (-s)) :=
      (rawPrincipalRankin_fixedFactor_summable hs hc0 hc1).tsum_le_tsum
        (fun n => by
          have h := mul_le_mul_of_nonneg_right
            (rawPrincipalDenominatorWeight_mul_period_le hc0 hc1pos (Nat.succ_pos n))
            (Real.rpow_nonneg (Nat.cast_nonneg (n + 1)) (-s))
          simpa only [mul_assoc] using h)
        ((rawPrincipalRankin_summable hs hc1).mul_left _)
    _ = Real.sqrt (c0 : ℝ) *
        ∑' n : ℕ, rawPrincipalDenominatorWeight c1 (n + 1) *
          ((n + 1 : ℕ) : ℝ) ^ (-s) := tsum_mul_left
    _ ≤ Real.sqrt (c0 : ℝ) *
        (C * (c1 : ℝ) ^ (-(1 / 2 : ℝ)) * (c1.divisors.card : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left (hbound c1 hc1) (Real.sqrt_nonneg _)
    _ = C * (Real.sqrt (c0 : ℝ) * (c1 : ℝ) ^ (-(1 / 2 : ℝ))) *
        (c1.divisors.card : ℝ) ^ 3 := by ring
    _ = _ := by rw [rawPrincipalPeriod_sqrt_scale hc0 hc1pos]; ring

theorem rawPrincipalRankin_fixedFactor_uniform_upper_sum {s : ℝ} (hs : 0 < s)
    (c0 : ℕ) (hc0 : 0 < c0) :
    ∃ C : ℝ, 0 < C ∧ ∀ c1 : ℕ, Squarefree c1 → ∀ K : ℝ, 0 < K →
      ∀ T : Finset ℕ, (∀ k ∈ T, 0 < k ∧ (k : ℝ) ≤ K) →
      (∑ k ∈ T, rawPrincipalDenominatorWeight (c0 * c1) k) ≤
        C * ((c0 * c1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * (c1.divisors.card : ℝ) ^ 3 *
          K ^ s := by
  obtain ⟨C, hC, hbound⟩ := rawPrincipalRankin_uniform_upper_sum hs
  refine ⟨C * c0, mul_pos hC (by exact_mod_cast hc0), ?_⟩
  intro c1 hc1 K hK T hT
  have hc1pos := Nat.pos_of_ne_zero hc1.ne_zero
  calc
    _ ≤ ∑ k ∈ T, Real.sqrt (c0 : ℝ) * rawPrincipalDenominatorWeight c1 k :=
      Finset.sum_le_sum (fun k hk =>
        rawPrincipalDenominatorWeight_mul_period_le hc0 hc1pos (hT k hk).1)
    _ = Real.sqrt (c0 : ℝ) * ∑ k ∈ T, rawPrincipalDenominatorWeight c1 k := by
      rw [Finset.mul_sum]
    _ ≤ Real.sqrt (c0 : ℝ) *
        (C * (c1 : ℝ) ^ (-(1 / 2 : ℝ)) * (c1.divisors.card : ℝ) ^ 3 * K ^ s) :=
      mul_le_mul_of_nonneg_left (hbound c1 hc1 K hK T hT) (Real.sqrt_nonneg _)
    _ = C * (Real.sqrt (c0 : ℝ) * (c1 : ℝ) ^ (-(1 / 2 : ℝ))) *
        (c1.divisors.card : ℝ) ^ 3 * K ^ s := by ring
    _ = _ := by rw [rawPrincipalPeriod_sqrt_scale hc0 hc1pos]; ring

#print axioms gcdFullPowerWeight
#print axioms gcdFullPowerWeight_nonneg
#print axioms gcdFullPowerWeight_le_quotient
#print axioms gcdFullPowerWeight_summable
#print axioms gcdFullPowerWeight_tsum_le
#print axioms rawPrincipalDenominatorWeight_nonneg
#print axioms poleSquareSeriesParameters_squarefree
#print axioms rawPrincipalDenominatorWeight_le_parameters_fraction
#print axioms rawPrincipalDenominatorWeight_rankin_le_parameters
#print axioms rawPrincipalRankin_summable
#print axioms rawPrincipalRankin_tsum_le_divisors
#print axioms rawPrincipalRankin_uniform_tsum
#print axioms rawPrincipalRankin_uniform_sum
#print axioms rawPrincipalDenominatorWeight_rankin
#print axioms rawPrincipalRankin_uniform_upper_sum
#print axioms rawPrincipalDenominator_dvd_mul_period
#print axioms raw_gcd_mul_period_dvd
#print axioms rawPrincipalDenominatorWeight_mul_period_le
#print axioms rawPrincipalPeriod_sqrt_scale
#print axioms rawPrincipalRankin_fixedFactor_summable
#print axioms rawPrincipalRankin_fixedFactor_uniform_tsum
#print axioms rawPrincipalRankin_fixedFactor_uniform_upper_sum

end EllipticFirstMoment
