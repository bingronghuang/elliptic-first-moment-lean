import EllipticFirstMoment.LongSmoothedMain
import EllipticFirstMoment.LongUnsignedPrimeSum

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! The actual unsigned prime sum at a logarithmic twist scale.
The proved long mean supplies the estimate; only the named classical
inputs used by that theorem and the fixed-modulus PNT remain external.
Awaiting coordinated compilation. -/

namespace EllipticFirstMoment

open Filter Set
open scoped BigOperators SchwartzMap Topology

theorem log_power_mul_rpow_neg_eventually_le (r : ℝ) {c C ε : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, 2 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
      C * (Real.log Y) ^ r * Y ^ (-c) ≤ ε := by
  have hevent := (_root_.isLittleO_log_rpow_rpow_atTop r hc).bound (div_pos hε hC)
  obtain ⟨Y₁, hbound⟩ := eventually_atTop.mp hevent
  refine ⟨max 2 Y₁, le_max_left _ _, ?_⟩
  intro Y hY
  have hY2 : 2 ≤ Y := (le_max_left _ _).trans hY
  have hYpos : 0 < Y := by linarith
  have hlog : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  have hb : (Real.log Y) ^ r ≤ (ε / C) * Y ^ c := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog r),
      abs_of_nonneg (Real.rpow_nonneg hYpos.le c)] using
      hbound Y ((le_max_right _ _).trans hY)
  calc
    _ ≤ C * ((ε / C) * Y ^ c) * Y ^ (-c) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hC.le) (by positivity)
    _ = ε * (Y ^ c * Y ^ (-c)) := by field_simp [hC.ne'] <;> ring
    _ = ε := by rw [← Real.rpow_add hYpos, add_neg_cancel, Real.rpow_zero, mul_one]

theorem log_power_eventually_ge (α : ℝ) (hα : 0 < α) (D₀ : ℝ) :
    ∃ Y₀ : ℝ, 2 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y → D₀ ≤ (Real.log Y) ^ α := by
  have ht : Tendsto (fun Y : ℝ => (Real.log Y) ^ α) atTop atTop :=
    (_root_.tendsto_rpow_atTop hα).comp Real.tendsto_log_atTop
  obtain ⟨Y₁, hbound⟩ := eventually_atTop.mp (ht.eventually_ge_atTop D₀)
  exact ⟨max 2 Y₁, le_max_left _ _, fun Y hY => hbound Y ((le_max_right _ _).trans hY)⟩

/-- The residue-class prime count at any fixed positive power of log Y.
This theorem proves the logarithmic substitution from the cited PNT. -/
theorem primesOneModTwentyFourDyadic_log_power_lower
    (hPNT : FixedModTwentyFourPNTInput) {α : ℝ} (hα : 0 < α) :
    ∃ Y₀ : ℝ, 2 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
      (1 / 32 : ℝ) * (Real.log Y) ^ α / (α * Real.log (Real.log Y)) ≤
        (primesOneModTwentyFourDyadic ((Real.log Y) ^ α)).card := by
  obtain ⟨D₀, hD₀, hb⟩ := primesOneModTwentyFourDyadic_card_lower hPNT
  obtain ⟨Y₀, hY₀, hlarge⟩ := log_power_eventually_ge α hα D₀
  refine ⟨Y₀, hY₀, ?_⟩
  intro Y hY
  have hlog : 0 < Real.log Y := Real.log_pos (by linarith [hY₀.trans hY])
  simpa only [Real.log_rpow hlog α] using hb ((Real.log Y) ^ α) (hlarge Y hY)

set_option linter.constructorNameAsVariable false in
/-- The manuscript's actual unsigned main sum, with the true prime
cardinality retained and D=(log Y)^(1+delta). -/
theorem actual_rawTwist_unsigned_logarithmic
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hLS : GallagherHybridLargeSieveInput) (hOLS : GallagherOrdinaryLargeSieveInput)
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) (hw : 0 < (fourierTwo w 0 0).re)
    (δ : ℝ) :
    ∃ c Y₀ : ℝ, 0 < c ∧ 2 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
      c * Y ^ (5 / 6 : ℝ) *
          (primesOneModTwentyFourDyadic ((Real.log Y) ^ (1 + δ))).card ≤
        (∑ d ∈ primesOneModTwentyFourDyadic ((Real.log Y) ^ (1 + δ)),
          rawTwistFormalMean w Y d (Y ^ (2 / 3 + 1 / 1000 : ℝ))).re := by
  obtain ⟨C, hC, hlong⟩ := rawTwistFormalMean_long_smoothed_bound
    poisson hMS hLS hOLS hH w hc
  have hSpos : 0 < SmallPrime.completeSmallPrimeEulerMean := by
    with_reducible exact SmallPrime.completeSmallPrimeEulerMean_pos
  generalize hSdef : SmallPrime.completeSmallPrimeEulerMean = S at hlong hSpos
  have hPpos : 0 < largePrimeFirstMomentProduct := by
    with_reducible exact largePrimeFirstMomentProduct_pos hH
  generalize hPdef : largePrimeFirstMomentProduct = P at hPpos
  let a : ℝ := (3 / 136) * (fourierTwo w 0 0).re * (S * P)
  have ha : 0 < a := by
    dsimp only [a]
    exact mul_pos (mul_pos (by norm_num) hw) (mul_pos hSpos hPpos)
  obtain ⟨Y₀, hY₀, hsmall⟩ := log_power_mul_rpow_neg_eventually_le
    ((1 + δ) * 100) (by norm_num : 0 < (1 / 10000 : ℝ))
    (by positivity : 0 < C * (2 : ℝ) ^ (100 : ℕ)) ha
  refine ⟨a, Y₀, ha, hY₀, ?_⟩
  intro Y hYY₀
  have hY2 : 2 ≤ Y := hY₀.trans hYY₀
  have hY : 0 < Y := by linarith
  have hlog : 0 < Real.log Y := Real.log_pos (by linarith)
  rw [Complex.re_sum]
  calc
    _ = ∑ _d ∈ primesOneModTwentyFourDyadic ((Real.log Y) ^ (1 + δ)),
        a * Y ^ (5 / 6 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro d hdP
      obtain ⟨hd, hd24, _, hdD⟩ :=
        (mem_primesOneModTwentyFourDyadic (by positivity) d).mp hdP
      have hd3 : 3 < d := by have := hd.two_le; omega
      letI : Fact d.Prime := ⟨hd⟩
      have herr := hlong Y (by linarith : 1 ≤ Y) d hd hd3 hd24
      have herror : C * (d : ℝ) ^ (100 : ℝ) * Y ^ (-(1 / 10000 : ℝ)) ≤ a := by
        rw [Real.rpow_ofNat]
        calc
          _ ≤ C * (2 * (Real.log Y) ^ (1 + δ)) ^ (100 : ℕ) *
              Y ^ (-(1 / 10000 : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg d) hdD 100) hC.le)
              (by positivity)
          _ = (C * (2 : ℝ) ^ (100 : ℕ)) * (Real.log Y) ^ ((1 + δ) * 100) *
              Y ^ (-(1 / 10000 : ℝ)) := by
            rw [mul_pow, ← Real.rpow_mul_natCast hlog.le]
            norm_num only [Nat.cast_ofNat]
            ring
          _ ≤ a := hsmall Y hYY₀
      have hratio := (twistedLargePrimeFirstMomentProduct_uniform_bounds hH hd3).1
      rw [hPdef] at hratio
      generalize hTdef : twistedLargePrimeFirstMomentProduct d = T at herr hratio
      have hmain : 2 * a ≤ (fourierTwo w 0 0).re * (S * T) := by
        have hm := mul_le_mul_of_nonneg_left hratio (mul_pos hw hSpos).le
        dsimp only [a]
        nlinarith only [hm]
      have hreal := Complex.re_le_norm
        (fourierTwo w 0 0 * ((S * T : ℝ) : ℂ) -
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

#print axioms log_power_mul_rpow_neg_eventually_le
#print axioms log_power_eventually_ge
#print axioms primesOneModTwentyFourDyadic_log_power_lower
#print axioms actual_rawTwist_unsigned_logarithmic

end EllipticFirstMoment
