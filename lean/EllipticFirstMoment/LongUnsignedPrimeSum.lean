import EllipticFirstMoment.TwistedFirstMeanEulerIdentity
import EllipticFirstMoment.ActualRawTwistAFE
import EllipticFirstMoment.FourierTwoSchwartz
import EllipticFirstMoment.PrimeProgressionDyadic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-!
# The actual unsigned prime sum from the paper's long mean

The actual uniform Euler lower bound and the actual residue-class prime
count are used here, including the d^100 error and D=Y^delta. The long
mean estimate is an explicit intermediate paper premise, not an upstream
input. The final long-mean proof must supply it before this proves
bridge:unsigned. Source awaiting compilation and independent review.
-/

namespace EllipticFirstMoment

open Filter Set MeasureTheory
open scoped BigOperators SchwartzMap Topology

theorem fourierTwo_zero_zero_eq_integral (w : 𝓢(ℝ × ℝ, ℂ)) :
    fourierTwo w 0 0 = ∫ z : ℝ × ℝ, w z := by
  simpa only [realFourierKernel, mul_zero, zero_mul, Complex.ofReal_zero,
    Complex.exp_zero, one_mul, Measure.volume_eq_prod] using
      fourierTwo_eq_product_integral w 0 0

/-- Summation over the genuine prime set, with the logarithm of Y and
the complete threshold after substituting D=Y^delta. -/
theorem rawTwistFormalMean_unsigned_of_pointwise_lower
    (hPNT : FixedModTwentyFourPNTInput) (w : ℝ × ℝ → ℂ)
    {δ c Y₁ : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    (hlower : ∀ (Y : ℝ) (hY : 0 < Y), Y₁ ≤ Y →
      ∀ d ∈ primesOneModTwentyFourDyadic (Y ^ δ),
        c * Y ^ (5 / 6 : ℝ) ≤
          (rawTwistFormalMean w Y d (Y ^ (2 / 3 + 1 / 1000 : ℝ))).re) :
    ∃ c₀ Y₀ : ℝ, 0 < c₀ ∧ 2 ≤ Y₀ ∧ ∀ (Y : ℝ) (hY : 0 < Y), Y₀ ≤ Y →
      c₀ * Y ^ (5 / 6 + δ : ℝ) / Real.log Y ≤
        (∑ d ∈ primesOneModTwentyFourDyadic (Y ^ δ),
          rawTwistFormalMean w Y d (Y ^ (2 / 3 + 1 / 1000 : ℝ))).re := by
  obtain ⟨D₀, _, hcount⟩ := primesOneModTwentyFourDyadic_rpow_threshold hPNT
  refine ⟨c / (32 * δ), max Y₁ (max 2 (D₀ ^ (1 / δ))),
    by positivity, (le_max_left _ _).trans (le_max_right _ _), ?_⟩
  intro Y hY hYY₀
  have hP := hcount δ hδ Y ((le_max_right _ _).trans hYY₀)
  rw [Complex.re_sum]
  calc
    _ = (c * Y ^ (5 / 6 : ℝ)) * ((1 / 32 : ℝ) * Y ^ δ / (δ * Real.log Y)) := by
      rw [Real.rpow_add hY]
      ring
    _ ≤ (c * Y ^ (5 / 6 : ℝ)) *
        (primesOneModTwentyFourDyadic (Y ^ δ)).card :=
      mul_le_mul_of_nonneg_left hP (by positivity)
    _ = ∑ _d ∈ primesOneModTwentyFourDyadic (Y ^ δ), c * Y ^ (5 / 6 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := Finset.sum_le_sum (fun d hd =>
      hlower Y hY ((le_max_left _ _).trans hYY₀) d hd)

-- The constructor-name style linter unfolds large Euler constants here.
-- This local option does not change elaboration or kernel checking.
set_option linter.constructorNameAsVariable false in
/-- The paper's d^100 error is negligible simultaneously for all primes
in (Y^delta,2Y^delta]. The main term is the genuine Euler product, whose
uniform positivity was proved from its actual local factors. -/
theorem rawTwistFormalMean_unsigned_of_long_mean
    (hH : PrimeCubicHasseInput) (hPNT : FixedModTwentyFourPNTInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : 0 < (fourierTwo w 0 0).re)
    {δ C Y₁ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ (1 / 100000000 : ℝ)) (hC : 0 < C)
    (hlong : ∀ (Y : ℝ) (hY : 0 < Y), Y₁ ≤ Y →
      ∀ (d : ℕ) (hd : d.Prime), 3 < d → d % 24 = 1 →
        letI : Fact d.Prime := ⟨hd⟩
        ‖rawTwistFormalMean w Y d (Y ^ (2 / 3 + 1 / 1000 : ℝ)) /
            ((Y ^ (1 / 3 : ℝ) * Real.sqrt Y : ℝ) : ℂ) -
          fourierTwo w 0 0 *
            ((SmallPrime.completeSmallPrimeEulerMean * twistedLargePrimeFirstMomentProduct d : ℝ) : ℂ)‖ ≤
          C * (d : ℝ) ^ (100 : ℕ) * Y ^ (-(1 / 10000 : ℝ))) :
    ∃ c₀ Y₀ : ℝ, 0 < c₀ ∧ 2 ≤ Y₀ ∧ ∀ (Y : ℝ) (hY : 0 < Y), Y₀ ≤ Y →
      c₀ * Y ^ (5 / 6 + δ : ℝ) / Real.log Y ≤
        (∑ d ∈ primesOneModTwentyFourDyadic (Y ^ δ),
          rawTwistFormalMean w Y d (Y ^ (2 / 3 + 1 / 1000 : ℝ))).re := by
  have hSpos : 0 < SmallPrime.completeSmallPrimeEulerMean := by
    with_reducible exact SmallPrime.completeSmallPrimeEulerMean_pos
  generalize hSdef : SmallPrime.completeSmallPrimeEulerMean = S at hlong hSpos
  have hPpos : 0 < largePrimeFirstMomentProduct := by
    with_reducible exact largePrimeFirstMomentProduct_pos hH
  generalize hPdef : largePrimeFirstMomentProduct = P at hPpos
  let a : ℝ := (3 / 136) * (fourierTwo w 0 0).re * (S * P)
  have ha : 0 < a := by
    dsimp only [a]
    exact mul_pos (mul_pos (by norm_num) hw)
      (mul_pos hSpos hPpos)
  let e : ℝ := 1 / 10000 - 100 * δ
  have he : 0 < e := by dsimp only [e]; linarith
  have htend : Tendsto (fun Y : ℝ => (C * (2 : ℝ) ^ (100 : ℕ)) * Y ^ (-e))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (_root_.tendsto_rpow_neg_atTop he).const_mul
      (C * (2 : ℝ) ^ (100 : ℕ))
  obtain ⟨Y₂, hsmall⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds ha))
  apply rawTwistFormalMean_unsigned_of_pointwise_lower hPNT w hδ0 ha
    (Y₁ := max Y₁ Y₂)
  intro Y hY hYY₀ d hdP
  obtain ⟨hd, hd24, _, hdD⟩ := (mem_primesOneModTwentyFourDyadic (by positivity) d).mp hdP
  have hd3 : 3 < d := by have := hd.two_le; omega
  letI : Fact d.Prime := ⟨hd⟩
  have herr := hlong Y hY ((le_max_left _ _).trans hYY₀) d hd hd3 hd24
  have herror : C * (d : ℝ) ^ (100 : ℕ) * Y ^ (-(1 / 10000 : ℝ)) ≤ a := by
    calc
      _ ≤ C * (2 * Y ^ δ) ^ (100 : ℕ) * Y ^ (-(1 / 10000 : ℝ)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg d) hdD 100) hC.le)
          (by positivity)
      _ = (C * (2 : ℝ) ^ (100 : ℕ)) * Y ^ (-e) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hY.le]
        calc
          _ = (C * (2 : ℝ) ^ (100 : ℕ)) *
              (Y ^ (δ * 100) * Y ^ (-(1 / 10000 : ℝ))) := by ring
          _ = _ := by
            have heq : δ * 100 + -(1 / 10000 : ℝ) = -e := by dsimp only [e]; ring
            rw [← Real.rpow_add hY, heq]
      _ ≤ _ := (hsmall Y ((le_max_right _ _).trans hYY₀)).le
  have hratio := (twistedLargePrimeFirstMomentProduct_uniform_bounds hH hd3).1
  rw [hPdef] at hratio
  generalize hTdef : twistedLargePrimeFirstMomentProduct d = T at herr hratio
  have hmain : 2 * a ≤ (fourierTwo w 0 0).re *
      (S * T) := by
    have hm := mul_le_mul_of_nonneg_left hratio
      (mul_pos hw hSpos).le
    dsimp only [a]
    nlinarith only [hm]
  have hreal := Complex.re_le_norm
    (fourierTwo w 0 0 *
        ((S * T : ℝ) : ℂ) -
      rawTwistFormalMean w Y d (Y ^ (2 / 3 + 1 / 1000 : ℝ)) /
        ((Y ^ (1 / 3 : ℝ) * Real.sqrt Y : ℝ) : ℂ))
  rw [norm_sub_rev] at hreal
  have hreal' := hreal.trans (herr.trans herror)
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.div_ofReal_re] at hreal'
  have hAB : Y ^ (1 / 3 : ℝ) * Real.sqrt Y = Y ^ (5 / 6 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY]
    norm_num
  rw [hAB] at hreal'
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hY (5 / 6 : ℝ))).mp
  linarith only [hmain, hreal']

#print axioms fourierTwo_zero_zero_eq_integral
#print axioms rawTwistFormalMean_unsigned_of_pointwise_lower
#print axioms rawTwistFormalMean_unsigned_of_long_mean

end EllipticFirstMoment
