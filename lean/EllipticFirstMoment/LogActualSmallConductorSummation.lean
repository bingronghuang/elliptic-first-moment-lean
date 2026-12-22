import EllipticFirstMoment.LogActualSmallConductorSupport
import EllipticFirstMoment.LogSmallConductorSqrt
import EllipticFirstMoment.LogSmallConductorScaledSum

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

/-! The original signed small-class dual, summed over all small scalings.
The proof applies the actual model theorem at an explicit natural cutoff,
then sums the exact deletion product with exponents ten and seven.
All logarithmic main factors remain visible. Fresh compilation is required. -/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem actual_smallConductor_small_scaling_logarithmic
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hHasse : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (hG : ClassicalGammaVerticalLogInput) (hdivisor : LogDivisorMeanInput)
    (hFE : EllipticFunctionalEquationInput) (hTw : EllipticPrimeQuadraticTwistInput)
    (hcond : EllipticArithmeticConductorInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ))
    (hwa : ∀ z, w z ≠ 0 → 0 < z.1) :
    ∃ C H₀ : ℝ, 0 < C ∧ 4 ≤ H₀ ∧ ∀ H D T : ℝ, H₀ ≤ H → 2 ≤ D → 1 ≤ T →
      D ≤ H ^ (1 / 100000000 : ℝ) → ∀ F : Finset ℕ, 1 ≤ F.card →
      (∀ p ∈ F, p.Prime ∧ p % 24 = 1 ∧ D < (p : ℝ) ∧ (p : ℝ) ≤ 2 * D) →
      ∀ J : Finset ℕ,
      (∀ v ∈ J, 0 < v ∧ v.Coprime 6 ∧ (v : ℝ) ≤ H ^ (1 / 100000000 : ℝ)) →
      ∀ s : ℕ → Finset ShortModel, (∀ v ∈ J, ∀ E ∈ s v, E.Primitive) →
      (∀ v ∈ J, ∀ E ∈ s v, scaledModelWeight w (H / (v : ℝ) ^ 12) E ≠ 0) →
      (∀ v ∈ J, ∀ E ∈ s v, (conductorSquarefreePart E : ℝ) ≤ T) →
      ‖∑ v ∈ J, ∑ E ∈ s v, ((scaledModelWeight w (H / (v : ℝ) ^ 12) E).re : ℂ) *
        ∑ d ∈ F.filter (fun d => v.Coprime d ∧ ¬ (d : ℤ) ∣ E.discriminant),
          actualTwistedDeletedDual E d v (H ^ (2 / 3 + 1 / 1000 : ℝ))‖ ≤
        C * H ^ (5 / 6 : ℝ) *
          ((1 + Real.log (Real.log (2 * H))) * Real.sqrt ((F.card : ℝ) * Real.log (2 * H)) *
            ((1 + Real.log T) ^ 2 + H ^ (-(1 / 4 : ℝ)) * T * (1 + Real.log T)) +
            (F.card : ℝ) * H ^ (-(1 : ℝ))) := by
  obtain ⟨K, C₀, hK, hC₀, hsupport⟩ := actual_smallConductor_support_prime_logarithmic
    poisson hMS hHasse hMertens hG hdivisor hFE hTw hcond w hw hw0 hc hwa
    (by norm_num : (0 : ℝ) < 1 / 100000) (1 : ℝ) (2 : ℝ)
  obtain ⟨Ct, hCt, htail⟩ := height_exponential_tail_arbitrary_power
    (B := (2 : ℝ)) (ξ := (1 / 4000 : ℝ)) (A := (1 : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨Cs, hCs, hsum⟩ := log_small_class_scaled_sum_bound
  let CE : ℝ := (32 * K) ^ (1 / 100000 : ℝ) * (16 * K + (16 * K) ^ 2 + (16 * K) ^ 3)
  let Cp : ℝ := Real.sqrt (2 + CE)
  let Cb : ℝ := Cp + Ct
  have hCE : 0 ≤ CE := by dsimp only [CE]; positivity
  have hCp : 0 < Cp := by
    dsimp only [Cp]
    exact Real.sqrt_pos.mpr (by linarith only [hCE])
  have hCb : 0 < Cb := add_pos hCp hCt
  refine ⟨C₀ * Cb * Cs, max 4 (16 * K), mul_pos (mul_pos hC₀ hCb) hCs, le_max_left _ _, ?_⟩
  intro H D T hH₀ hD hT hDH F hFcard hF J hJ s hs hweight hclass
  have hH4 : 4 ≤ H := (le_max_left _ _).trans hH₀
  have hH2 : 2 ≤ H := by linarith
  have hH1 : 1 ≤ H := by linarith
  have hHpos : 0 < H := by linarith
  have hKH : 16 * K ≤ H := (le_max_right _ _).trans hH₀
  have hKpos := zero_lt_one.trans_le hK
  have hDpos : 0 < D := by linarith
  let U : ℝ := H ^ (2 / 3 + 1 / 1000 : ℝ)
  have hU : 0 < U := by dsimp only [U]; positivity
  have hU1 : 1 ≤ U := Real.one_le_rpow hH1 (by norm_num)
  have hKB : K * H / U ≤ (2 * H) ^ (2 : ℝ) := by
    calc
      _ ≤ K * H := div_le_self (by positivity) hU1
      _ ≤ H * H := mul_le_mul_of_nonneg_right (by linarith : K ≤ H) hHpos.le
      _ ≤ (2 * H) ^ (2 : ℕ) := by nlinarith only [sq_nonneg H]
      _ = _ := (Real.rpow_natCast (2 * H) 2).symm
  have hDA : 2 * D ≤ (2 * H) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    exact hDH.trans (by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num : (1 / 100000000 : ℝ) ≤ 1))
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg hT
  have hJlog : 0 < 1 + Real.log (Real.log (2 * H)) := by
    obtain ⟨hσ, hσ1⟩ := covariance_log_line_range hH2
    simpa only [one_div_one_div] using gamma_log_factor_pos hσ hσ1
  let P : ℝ := (1 + Real.log (Real.log (2 * H))) * Real.sqrt ((F.card : ℝ) * Real.log (2 * H))
  let A : ℝ := (1 + Real.log T) ^ 2
  let B : ℝ := T * (1 + Real.log T)
  let Z : ℝ := (F.card : ℝ) * H ^ (-(1 : ℝ))
  have hP : 0 ≤ P := by
    dsimp only [P]
    exact mul_nonneg hJlog.le (Real.sqrt_nonneg _)
  have hA : 0 ≤ A := sq_nonneg _
  have hB : 0 ≤ B := mul_nonneg (zero_le_one.trans hT) (add_nonneg zero_le_one hlogT)
  have hZ : 0 ≤ Z := mul_nonneg (Nat.cast_nonneg F.card) (Real.rpow_nonneg hHpos.le _)
  let G : ℕ → ℂ := fun v =>
    ∑ E ∈ s v, ((scaledModelWeight w (H / (v : ℝ) ^ 12) E).re : ℂ) *
      ∑ d ∈ F.filter (fun d => v.Coprime d ∧ ¬ (d : ℤ) ∣ E.discriminant),
        actualTwistedDeletedDual E d v U
  let R : ℕ → ℝ := fun v =>
    P * (H / (v : ℝ) ^ 12) ^ (5 / 12 : ℝ) *
      ((H / (v : ℝ) ^ 12) ^ (5 / 12 : ℝ) * A +
        (H / (v : ℝ) ^ 12) ^ (1 / 6 : ℝ) * B) +
      Z * (H / (v : ℝ) ^ 12) ^ (5 / 6 : ℝ)
  have hpoint (v : ℕ) (hvJ : v ∈ J) :
      ‖G v‖ ≤ (C₀ * Cb) * (deletionWeightProduct v * R v) := by
    have hv := (hJ v hvJ).1
    have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
    have hvpos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
    have hvH := (hJ v hvJ).2.2
    let Y : ℝ := H / (v : ℝ) ^ 12
    let M : ℝ := 4 * K * H ^ (1 / 3 - 1 / 1000 + 2 / 100000000 + 1 / 4000 : ℝ) / (v : ℝ) ^ 10
    let N : ℕ := ⌈M⌉₊ + 2
    let L : ℝ := ((K * H / U) / (v : ℝ) ^ 10) * (2 * D) ^ 2
    let S : ℝ := Y ^ (5 / 12 : ℝ) * A + Y ^ (1 / 6 : ℝ) * B
    let E : ℝ := (F.card : ℝ) * Real.log (2 * N) +
      (Y * D * N) ^ (1 / 100000 : ℝ) * D ^ 8 * CovarianceFamily.heightShape Y N
    have hYpos : 0 < Y := by dsimp only [Y]; positivity
    have hS : 0 ≤ S := by
      dsimp only [S]
      exact add_nonneg (mul_nonneg (Real.rpow_nonneg hYpos.le _) hA)
        (mul_nonneg (Real.rpow_nonneg hYpos.le _) hB)
    have hL : 0 < L := by dsimp only [L]; positivity
    have hdata := log_small_conductor_cutoff_data hH1 hK hKH hv1 hvH hDpos.le hDH
    change 2 ≤ N ∧ 2 ≤ Y ∧ _ ∧ _ ∧ L * H ^ (1 / 4000 : ℝ) ≤ (N : ℝ) ∧ L ≤ H ^ (2 : ℕ) at hdata
    have hsq : Real.sqrt E ≤ Cp * Real.sqrt ((F.card : ℝ) * Real.log (2 * H)) :=
      log_small_conductor_cutoff_sqrt hH2 hK hKH hv1 hvH hDpos.le hDH
        (by exact_mod_cast hFcard)
    have ht : (2 * L) * Real.exp (-(N : ℝ) / (2 * L)) * (1 + 2 * L) ≤
        Ct * H ^ (-(1 : ℝ)) := htail H hH1 L N hL
      (by simpa only [Real.rpow_two] using hdata.2.2.2.2.2) hdata.2.2.2.2.1
    have hd := hsupport H U D hH2 hU hD hKB hDA N hdata.1 F hF v hv (hJ v hvJ).2.1
      hdata.2.1 (s v) (hs v hvJ) (hweight v hvJ) T hT (hclass v hvJ)
    change ‖G v‖ ≤ _ at hd
    have hm : (1 + Real.log (Real.log (2 * H))) * Y ^ (5 / 12 : ℝ) * Real.sqrt E * S ≤
        Cp * (P * Y ^ (5 / 12 : ℝ) * S) := by
      calc
        _ ≤ (1 + Real.log (Real.log (2 * H))) * Y ^ (5 / 12 : ℝ) *
            (Cp * Real.sqrt ((F.card : ℝ) * Real.log (2 * H))) * S :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq
            (mul_nonneg hJlog.le (Real.rpow_nonneg hYpos.le _))) hS
        _ = _ := by dsimp only [P]; ring
    have hz : (F.card : ℝ) *
        ((2 * L) * Real.exp (-(N : ℝ) / (2 * L)) * (1 + 2 * L)) * Y ^ (5 / 6 : ℝ) ≤
        Ct * (Z * Y ^ (5 / 6 : ℝ)) := by
      calc
        _ ≤ (F.card : ℝ) * (Ct * H ^ (-(1 : ℝ))) * Y ^ (5 / 6 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)) (by positivity)
        _ = _ := by dsimp only [Z]; ring
    have hcomb : Cp * (P * Y ^ (5 / 12 : ℝ) * S) + Ct * (Z * Y ^ (5 / 6 : ℝ)) ≤ Cb * R v := by
      have ha : 0 ≤ Ct * (P * Y ^ (5 / 12 : ℝ) * S) :=
        mul_nonneg hCt.le (mul_nonneg (mul_nonneg hP (Real.rpow_nonneg hYpos.le _)) hS)
      have hb : 0 ≤ Cp * (Z * Y ^ (5 / 6 : ℝ)) :=
        mul_nonneg hCp.le (mul_nonneg hZ (Real.rpow_nonneg hYpos.le _))
      apply sub_nonneg.mp
      convert add_nonneg ha hb using 1 <;> dsimp only [Cb, R, S, Y] <;> ring
    have hbound := mul_le_mul_of_nonneg_left ((add_le_add hm hz).trans hcomb)
      (mul_nonneg hC₀.le (deletionWeightProduct_nonneg v))
    apply hd.trans
    convert hbound using 1 <;> (try dsimp only [S, A, B, Y, L, E]) <;> ring
  have hseries := hsum H P A B Z hHpos hP hA hB hZ J (fun v hv => (hJ v hv).1)
  calc
    _ ≤ ∑ v ∈ J, ‖G v‖ := norm_sum_le _ _
    _ ≤ ∑ v ∈ J, (C₀ * Cb) * (deletionWeightProduct v * R v) := Finset.sum_le_sum hpoint
    _ = (C₀ * Cb) * ∑ v ∈ J, deletionWeightProduct v * R v := (Finset.mul_sum _ _ _).symm
    _ ≤ (C₀ * Cb) * (Cs * H ^ (5 / 6 : ℝ) * (P * (A + H ^ (-(1 / 4 : ℝ)) * B) + Z)) :=
      mul_le_mul_of_nonneg_left hseries (mul_nonneg hC₀.le hCb.le)
    _ = _ := by dsimp only [P, A, B, Z]; ring

#print axioms actual_smallConductor_small_scaling_logarithmic

end EllipticFirstMoment
