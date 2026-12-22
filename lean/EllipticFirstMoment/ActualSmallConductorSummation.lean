import EllipticFirstMoment.ActualSmallConductorSupport
import EllipticFirstMoment.SmallConductorCutoff

set_option autoImplicit false
set_option maxHeartbeats 2400000

/-!
# Summing the actual small-conductor branch over every small scaling integer

The manuscript parameters are inserted into the proved actual signed
dual bound. The natural truncation cutoff satisfies both the covariance
and exponential-tail requirements. The logarithm and polynomial loss
are absorbed with an explicit exponent 4*kappa. The remaining v-series
converges, so all finite outer sums have been performed.
Development source awaiting root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem small_scaling_height_ge_two {H r δ : ℝ}
    (hH : 4 ≤ H) (hr : 1 ≤ r) (hrH : r ≤ H ^ δ)
    (hδ : δ ≤ (1 / 100000000 : ℝ)) : 2 ≤ H / r ^ 12 := by
  have hH1 : 1 ≤ H := by linarith
  have hHpos : 0 < H := by linarith
  have hrpos := zero_lt_one.trans_le hr
  have hr12 : r ^ (12 : ℕ) ≤ Real.sqrt H := by
    calc
      _ ≤ (H ^ δ) ^ (12 : ℕ) := pow_le_pow_left₀ hrpos.le hrH 12
      _ = H ^ (δ * 12) := (Real.rpow_mul_natCast hHpos.le δ 12).symm
      _ ≤ H ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
      _ = _ := (Real.sqrt_eq_rpow H).symm
  have hsqrt : 2 ≤ Real.sqrt H := by
    have h := Real.sqrt_le_sqrt hH
    norm_num at h
    exact h
  apply (le_div_iff₀ (pow_pos hrpos 12)).mpr
  nlinarith [Real.sq_sqrt hHpos.le]

/-- The full bracket in the actual small-r endpoint, at the concrete
natural cutoff. The exponentially small tail is proved negligible;
no negligibility or covariance bound is a premise. -/
theorem small_conductor_parameter_bracket_bound {K κ δ : ℝ}
    (hK : 1 ≤ K) (hκ : 0 < κ) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ (1 / 100000000 : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ H r : ℝ, 1 ≤ H → 4 * K ≤ H →
      1 ≤ r → r ≤ H ^ δ → ∀ Q : ℕ, 0 < Q → (Q : ℝ) ≤ 2 * H ^ δ →
      let Y := H / r ^ 12
      let M := 4 * K * H ^ (1 / 3 - 1 / 1000 + 2 * δ + 1 / 4000 : ℝ) / r ^ 10
      let N := ⌈M⌉₊ + 2
      let L := ((K * H / H ^ (2 / 3 + 1 / 1000 : ℝ)) / r ^ 10) * (Q : ℝ) ^ 2
      Real.log (2 * H) * (Y * Q * N) ^ κ *
          Real.sqrt ((Q : ℝ) + (Q : ℝ) ^ 8 * CovarianceFamily.heightShape Y N) *
          Real.sqrt (H ^ (δ / 2)) +
        (Q : ℝ) * ((2 * L) * Real.exp (-(N : ℝ) / (2 * L)) * (1 + 2 * L)) ≤
      C * H ^ (4 * κ + 3 * δ / 4) := by
  obtain ⟨Ctail, hCtail, htail⟩ := height_exponential_tail_arbitrary_power
    (B := (2 : ℝ)) (ξ := (1 / 4000 : ℝ)) (A := (1 : ℝ)) (by norm_num) (by norm_num)
  let S : ℝ := 2 + 256 * (16 * K + (16 * K) ^ 2 + (16 * K) ^ 3)
  let Clog : ℝ := (1 + κ⁻¹) * (2 : ℝ) ^ κ
  let Cmain : ℝ := Clog * (32 * K) ^ κ * Real.sqrt S
  have hKpos := zero_lt_one.trans_le hK
  have hS : 0 < S := by dsimp only [S]; positivity
  have hClog : 0 < Clog := by dsimp only [Clog]; positivity
  have hCmain : 0 < Cmain := by dsimp only [Cmain]; positivity
  refine ⟨Cmain + 2 * Ctail, by positivity, ?_⟩
  intro H r hH hKH hr hrH Q hQ hQD
  dsimp only
  let Y : ℝ := H / r ^ 12
  let M : ℝ := 4 * K * H ^ (1 / 3 - 1 / 1000 + 2 * δ + 1 / 4000 : ℝ) / r ^ 10
  let N : ℕ := ⌈M⌉₊ + 2
  let L : ℝ := ((K * H / H ^ (2 / 3 + 1 / 1000 : ℝ)) / r ^ 10) * (Q : ℝ) ^ 2
  have hHpos := zero_lt_one.trans_le hH
  have hrpos := zero_lt_one.trans_le hr
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hYpos : 0 < Y := by dsimp only [Y]; positivity
  have hLpos : 0 < L := by dsimp only [L]; positivity
  have hcut := small_conductor_natural_cutoff_spec hH hK hKH hr hrH hδ hQpos.le hQD
  change 2 ≤ N ∧ (N : ℝ) ≤ 16 * K *
      H ^ (1 / 3 - 1 / 1000 + 2 * δ + 1 / 4000 : ℝ) / r ^ 10 ∧
    L * H ^ (1 / 4000 : ℝ) ≤ (N : ℝ) ∧ L ≤ H ^ (2 : ℕ) ∧
    Y * Q * N ≤ 32 * K * H ^ (3 : ℕ) at hcut
  have hshape := manuscript_small_conductor_covariance_shape hH hr
    (by positivity : 0 ≤ 16 * K) hQpos.le hδ hQD hcut.2.1
  have hsqrt : Real.sqrt ((Q : ℝ) + (Q : ℝ) ^ 8 * CovarianceFamily.heightShape Y N) ≤
      Real.sqrt S * H ^ (δ / 2) := by
    calc
      _ ≤ Real.sqrt (S * H ^ δ) := Real.sqrt_le_sqrt hshape
      _ = Real.sqrt S * Real.sqrt (H ^ δ) := Real.sqrt_mul hS.le _
      _ = _ := by
        rw [Real.sqrt_eq_rpow (H ^ δ), ← Real.rpow_mul hHpos.le]
        congr 2 <;> ring
  have hsqrtT : Real.sqrt (H ^ (δ / 2)) = H ^ (δ / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hHpos.le]
    congr 1
    ring
  have hpoly : (Y * Q * N) ^ κ ≤ (32 * K) ^ κ * H ^ (3 * κ) := by
    calc
      _ ≤ (32 * K * H ^ (3 : ℕ)) ^ κ :=
        Real.rpow_le_rpow (by positivity) hcut.2.2.2.2 hκ.le
      _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast_mul hHpos.le]; norm_num
  have hlog : Real.log (2 * H) ≤ Clog * H ^ κ := by
    calc
      _ ≤ 1 + Real.log (2 * H) := by linarith
      _ ≤ (1 + κ⁻¹) * (2 * H) ^ κ := one_add_log_le_rpow hκ (by linarith)
      _ = _ := by rw [Real.mul_rpow (by norm_num) hHpos.le]; dsimp only [Clog]; ring
  have hlog0 : 0 ≤ Real.log (2 * H) := (Real.log_pos (by linarith)).le
  have hmain : Real.log (2 * H) * (Y * Q * N) ^ κ *
        Real.sqrt ((Q : ℝ) + (Q : ℝ) ^ 8 * CovarianceFamily.heightShape Y N) *
        Real.sqrt (H ^ (δ / 2)) ≤ Cmain * H ^ (4 * κ + 3 * δ / 4) := by
    calc
      _ ≤ (Clog * H ^ κ) * ((32 * K) ^ κ * H ^ (3 * κ)) *
          (Real.sqrt S * H ^ (δ / 2)) * H ^ (δ / 4) := by
        rw [hsqrtT]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul hlog hpoly (by positivity) (by positivity)) hsqrt
            (Real.sqrt_nonneg _) (by positivity)) (by positivity)
      _ = Cmain * (H ^ κ * H ^ (3 * κ) * H ^ (δ / 2) * H ^ (δ / 4)) := by
        dsimp only [Cmain]
        ring
      _ = _ := by
        rw [← Real.rpow_add hHpos, ← Real.rpow_add hHpos, ← Real.rpow_add hHpos]
        congr 1
        congr 1
        ring
  have ht := htail H hH L (N : ℝ) hLpos
    (by simpa only [Real.rpow_two] using hcut.2.2.2.1) hcut.2.2.1
  have hQH : (Q : ℝ) ≤ 2 * H := hQD.trans (mul_le_mul_of_nonneg_left
    (by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hH (by linarith : δ ≤ 1)) (by norm_num))
  have htailTerm : (Q : ℝ) *
      ((2 * L) * Real.exp (-(N : ℝ) / (2 * L)) * (1 + 2 * L)) ≤
      (2 * Ctail) * H ^ (4 * κ + 3 * δ / 4) := by
    calc
      _ ≤ (2 * H) * (Ctail * H ^ (-(1 : ℝ))) :=
        mul_le_mul hQH ht (by positivity) (by positivity)
      _ = 2 * Ctail := by rw [Real.rpow_neg_one]; field_simp [hHpos.ne'] <;> ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow hH (by linarith))
  exact (add_le_add hmain htailTerm).trans_eq (by ring)

/-- The complete actual small-conductor contribution for v<=H^delta.
The left side is the original signed quadratic-twist deleted dual.
There is no unperformed sum or family estimate among the premises. -/
theorem actual_smallConductor_small_scaling_sum_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hHasse : PrimeCubicHasseInput) (hFE : EllipticFunctionalEquationInput)
    (hTw : EllipticPrimeQuadraticTwistInput) (hcond : EllipticArithmeticConductorInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ))
    (hwa : ∀ z, w z ≠ 0 → 0 < z.1) {κ δ : ℝ}
    (hκ : 0 < κ) (hκ1 : κ < 1) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ (1 / 100000000 : ℝ)) :
    ∃ C H₀ : ℝ, 0 < C ∧ 4 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
      ∀ Q : ℕ, 0 < Q → (Q : ℝ) ≤ 2 * H ^ δ →
      ∀ D : Finset ℕ, D ⊆ Finset.Icc 1 Q → (∀ d ∈ D, d.Prime ∧ d % 24 = 1) →
      ∀ J : Finset ℕ, (∀ v ∈ J, 0 < v ∧ v.Coprime 6 ∧ (v : ℝ) ≤ H ^ δ) →
      ∀ s : ℕ → Finset ShortModel, (∀ v ∈ J, ∀ E ∈ s v, E.Primitive) →
      (∀ v ∈ J, ∀ E ∈ s v, scaledModelWeight w (H / (v : ℝ) ^ 12) E ≠ 0) →
      (∀ v ∈ J, ∀ E ∈ s v, (conductorSquarefreePart E : ℝ) ≤ H ^ (δ / 2)) →
      ‖∑ v ∈ J, ∑ E ∈ s v, ((scaledModelWeight w (H / (v : ℝ) ^ 12) E).re : ℂ) *
        ∑ d ∈ D.filter (fun d => v.Coprime d ∧ ¬ (d : ℤ) ∣ E.discriminant),
          actualTwistedDeletedDual E d v (H ^ (2 / 3 + 1 / 1000 : ℝ))‖ ≤
        C * H ^ (5 / 6 + 4 * κ + 3 * δ / 4 : ℝ) := by
  obtain ⟨K, C₀, hK, hC₀, hsupport⟩ := actual_smallConductor_support_log_bound
    poisson hMS hHasse hFE hTw hcond w hw hw0 hc hwa hκ (1 : ℝ) (2 : ℝ)
  obtain ⟨C₁, hC₁, hbracket⟩ := small_conductor_parameter_bracket_bound hK hκ hδ0 hδ
  have hsummable : Summable (fun v : ℕ => (v : ℝ) ^ (-10 + κ)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  let Z : ℝ := 1 + ∑' v : ℕ, (v : ℝ) ^ (-10 + κ)
  have hZ : 0 < Z := by
    have hz : 0 ≤ ∑' v : ℕ, (v : ℝ) ^ (-10 + κ) :=
      tsum_nonneg (fun v : ℕ => Real.rpow_nonneg (Nat.cast_nonneg v) (-10 + κ))
    dsimp only [Z]
    linarith
  refine ⟨C₀ * C₁ * Z, max 4 (4 * K), by positivity, le_max_left _ _, ?_⟩
  intro H hH₀ Q hQ hQD D hDQ hD J hJ s hs hweight hclass
  have hH4 : 4 ≤ H := (le_max_left _ _).trans hH₀
  have hH1 : 1 ≤ H := by linarith
  have hH2 : 2 ≤ H := by linarith
  have hHpos : 0 < H := by linarith
  have hKH : 4 * K ≤ H := (le_max_right _ _).trans hH₀
  have hKpos := zero_lt_one.trans_le hK
  have hU : 0 < H ^ (2 / 3 + 1 / 1000 : ℝ) := by positivity
  have hU1 : 1 ≤ H ^ (2 / 3 + 1 / 1000 : ℝ) := Real.one_le_rpow hH1 (by norm_num)
  have hKB : K * H / H ^ (2 / 3 + 1 / 1000 : ℝ) ≤ (2 * H) ^ (2 : ℝ) := by
    calc
      _ ≤ K * H := div_le_self (by positivity) hU1
      _ ≤ H * H := mul_le_mul_of_nonneg_right (by linarith : K ≤ H) hHpos.le
      _ ≤ (2 * H) ^ (2 : ℕ) := by nlinarith
      _ = _ := (Real.rpow_natCast (2 * H) 2).symm
  have hQA : (Q : ℝ) ≤ (2 * H) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    exact hQD.trans (mul_le_mul_of_nonneg_left
      (by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hH1 (by linarith : δ ≤ 1)) (by norm_num))
  let A : ℝ := (C₀ * C₁) * H ^ (5 / 6 + 4 * κ + 3 * δ / 4 : ℝ)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hpoint (v : ℕ) (hvJ : v ∈ J) :
      ‖∑ E ∈ s v, ((scaledModelWeight w (H / (v : ℝ) ^ 12) E).re : ℂ) *
        ∑ d ∈ D.filter (fun d => v.Coprime d ∧ ¬ (d : ℤ) ∣ E.discriminant),
          actualTwistedDeletedDual E d v (H ^ (2 / 3 + 1 / 1000 : ℝ))‖ ≤
        A * (v : ℝ) ^ (-10 + κ) := by
    have hv := (hJ v hvJ).1
    have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
    have hvH := (hJ v hvJ).2.2
    let M : ℝ := 4 * K * H ^ (1 / 3 - 1 / 1000 + 2 * δ + 1 / 4000 : ℝ) / (v : ℝ) ^ 10
    let N : ℕ := ⌈M⌉₊ + 2
    have hN : 2 ≤ N := by dsimp only [N]; omega
    have hdual := hsupport H (H ^ (2 / 3 + 1 / 1000 : ℝ)) hH2 hU hKB
      Q N hQ hN hQA D hDQ hD v hv (hJ v hvJ).2.1
      (small_scaling_height_ge_two hH4 hv1 hvH hδ)
      (s v) (hs v hvJ) (hweight v hvJ) (H ^ (δ / 2)) (by positivity) (hclass v hvJ)
    have hb := hbracket H (v : ℝ) hH1 hKH hv1 hvH Q hQ hQD
    apply hdual.trans
    calc
      _ ≤ (C₀ * H ^ (5 / 6 : ℝ) * (v : ℝ) ^ (-10 + κ)) *
          (C₁ * H ^ (4 * κ + 3 * δ / 4)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (C₀ * C₁) * (H ^ (5 / 6 : ℝ) * H ^ (4 * κ + 3 * δ / 4)) *
          (v : ℝ) ^ (-10 + κ) := by ring
      _ = _ := by
        rw [← Real.rpow_add hHpos]
        have he : (5 / 6 : ℝ) + (4 * κ + 3 * δ / 4) = 5 / 6 + 4 * κ + 3 * δ / 4 := by ring
        rw [he]
  have hseries : (∑ v ∈ J, (v : ℝ) ^ (-10 + κ)) ≤ Z := by
    have ht := hsummable.sum_le_tsum J (fun v hv => Real.rpow_nonneg (Nat.cast_nonneg v) _)
    dsimp only [Z]
    linarith
  calc
    _ ≤ ∑ v ∈ J, ‖∑ E ∈ s v, ((scaledModelWeight w (H / (v : ℝ) ^ 12) E).re : ℂ) *
        ∑ d ∈ D.filter (fun d => v.Coprime d ∧ ¬ (d : ℤ) ∣ E.discriminant),
          actualTwistedDeletedDual E d v (H ^ (2 / 3 + 1 / 1000 : ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ v ∈ J, A * (v : ℝ) ^ (-10 + κ) := Finset.sum_le_sum hpoint
    _ = A * ∑ v ∈ J, (v : ℝ) ^ (-10 + κ) := (Finset.mul_sum _ _ _).symm
    _ ≤ A * Z := mul_le_mul_of_nonneg_left hseries hA
    _ = _ := by dsimp only [A]; ring

#print axioms small_scaling_height_ge_two
#print axioms small_conductor_parameter_bracket_bound
#print axioms actual_smallConductor_small_scaling_sum_bound

end EllipticFirstMoment
