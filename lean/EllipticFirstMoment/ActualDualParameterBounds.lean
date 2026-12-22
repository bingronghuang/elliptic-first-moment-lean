import EllipticFirstMoment.ActualLargeScalingDual
import EllipticFirstMoment.ActualLargeConductorScaling
import EllipticFirstMoment.ActualSmallConductorSummation

set_option autoImplicit false
set_option maxHeartbeats 2400000

/-!
# The actual dual bounds at the manuscript's parameter choice

The short-polynomial bracket is uniformly bounded when V<=K*H^(1/3).
The stated choices of D and U imply this inequality. The true large-v
dual, including all terminal heights, is then bounded by a power with
the manuscript's large-scaling saving. Source awaiting compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem short_actual_dual_shape_bound {H V K : ℝ}
    (hH : 1 ≤ H) (hV : 0 < V) (hK : 0 < K) (hVK : V ≤ K * H ^ (1 / 3 : ℝ)) :
    1 + H ^ (-(1 / 3 : ℝ)) * V + H ^ (-(1 / 6 : ℝ)) * Real.sqrt V +
        H ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ) ≤
      1 + K + Real.sqrt K + K ^ (3 / 2 : ℝ) := by
  have hHpos := zero_lt_one.trans_le hH
  have h₁ : H ^ (-(1 / 3 : ℝ)) * V ≤ K := by
    calc
      _ ≤ H ^ (-(1 / 3 : ℝ)) * (K * H ^ (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hVK (by positivity)
      _ = K * (H ^ (-(1 / 3 : ℝ)) * H ^ (1 / 3 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hHpos]; norm_num
  have hsqrt : Real.sqrt V ≤ Real.sqrt K * H ^ (1 / 6 : ℝ) := by
    calc
      _ ≤ Real.sqrt (K * H ^ (1 / 3 : ℝ)) := Real.sqrt_le_sqrt hVK
      _ = Real.sqrt K * Real.sqrt (H ^ (1 / 3 : ℝ)) := Real.sqrt_mul hK.le _
      _ = _ := by rw [Real.sqrt_eq_rpow (H ^ (1 / 3 : ℝ)), ← Real.rpow_mul hHpos.le]; norm_num
  have h₂ : H ^ (-(1 / 6 : ℝ)) * Real.sqrt V ≤ Real.sqrt K := by
    calc
      _ ≤ H ^ (-(1 / 6 : ℝ)) * (Real.sqrt K * H ^ (1 / 6 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = Real.sqrt K * (H ^ (-(1 / 6 : ℝ)) * H ^ (1 / 6 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hHpos]; norm_num
  have hpow : V ^ (3 / 2 : ℝ) ≤ K ^ (3 / 2 : ℝ) * H ^ (1 / 2 : ℝ) := by
    calc
      _ ≤ (K * H ^ (1 / 3 : ℝ)) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow hV.le hVK (by norm_num)
      _ = _ := by rw [Real.mul_rpow hK.le (by positivity), ← Real.rpow_mul hHpos.le]; norm_num
  have h₃ : H ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ) ≤ K ^ (3 / 2 : ℝ) := by
    calc
      _ ≤ H ^ (-(7 / 12 : ℝ)) * (K ^ (3 / 2 : ℝ) * H ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = K ^ (3 / 2 : ℝ) * H ^ (-(1 / 12 : ℝ)) := by
        calc
          _ = K ^ (3 / 2 : ℝ) * (H ^ (-(7 / 12 : ℝ)) * H ^ (1 / 2 : ℝ)) := by ring
          _ = _ := by rw [← Real.rpow_add hHpos]; norm_num
      _ ≤ K ^ (3 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left
        (by simpa only [Real.rpow_zero] using
          Real.rpow_le_rpow_of_exponent_le hH (by norm_num : -(1 / 12 : ℝ) ≤ 0)) (by positivity)
      _ = _ := mul_one _
  exact add_le_add (add_le_add (add_le_add le_rfl h₁) h₂) h₃

theorem manuscript_actual_dual_length_bound {H K δ : ℝ}
    (hH : 1 ≤ H) (hK : 0 ≤ K) (hδ : δ ≤ (1 / 100000000 : ℝ)) :
    K * H * (H ^ δ) ^ 2 / H ^ (2 / 3 + 1 / 1000 : ℝ) ≤ K * H ^ (1 / 3 : ℝ) := by
  have hHpos := zero_lt_one.trans_le hH
  have he : H * (H ^ δ) ^ 2 / H ^ (2 / 3 + 1 / 1000 : ℝ) =
      H ^ (1 / 3 - 1 / 1000 + 2 * δ : ℝ) := by
    calc
      _ = (H ^ (1 : ℝ) * H ^ (δ * 2)) / H ^ (2 / 3 + 1 / 1000 : ℝ) := by
        rw [Real.rpow_one, ← Real.rpow_mul_natCast hHpos.le]
        norm_num
      _ = H ^ ((1 + δ * 2) - (2 / 3 + 1 / 1000 : ℝ)) := by
        rw [← Real.rpow_add hHpos, ← Real.rpow_sub hHpos]
      _ = _ := by congr 1; ring
  calc
    _ = K * (H * (H ^ δ) ^ 2 / H ^ (2 / 3 + 1 / 1000 : ℝ)) := by ring
    _ = K * H ^ (1 / 3 - 1 / 1000 + 2 * δ : ℝ) := by rw [he]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hH (by linarith)) hK

/-- A bound for the whole main bracket and its terminal-height term.
It is a scalar consequence of the manuscript's actual length bound. -/
theorem manuscript_actual_dual_bracket_bound {K η : ℝ} (hK : 0 < K) (hη : 0 ≤ η) :
    ∃ C : ℝ, 0 < C ∧ ∀ H V : ℝ, 1 ≤ H → 0 < V → V ≤ K * H ^ (1 / 3 : ℝ) →
      H ^ (5 / 6 : ℝ) * (H * (1 + V)) ^ η *
          (1 + H ^ (-(1 / 3 : ℝ)) * V + H ^ (-(1 / 6 : ℝ)) * Real.sqrt V +
            H ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ)) + V ≤
        C * H ^ (5 / 6 + 2 * η : ℝ) := by
  let S : ℝ := 1 + K + Real.sqrt K + K ^ (3 / 2 : ℝ)
  let C₀ : ℝ := (1 + K) ^ η * S
  have hS : 0 < S := by dsimp only [S]; positivity
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  refine ⟨C₀ + K, by positivity, ?_⟩
  intro H V hH hV hVK
  have hHpos := zero_lt_one.trans_le hH
  have hH13 : H ^ (1 / 3 : ℝ) ≤ H := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hH (by norm_num : (1 / 3 : ℝ) ≤ 1)
  have hVH : V ≤ K * H := hVK.trans (mul_le_mul_of_nonneg_left hH13 hK.le)
  have hbase : H * (1 + V) ≤ (1 + K) * H ^ (2 : ℕ) := by
    have hadd : 1 + V ≤ (1 + K) * H := by nlinarith
    exact (mul_le_mul_of_nonneg_left hadd hHpos.le).trans_eq (by ring)
  have hp : (H * (1 + V)) ^ η ≤ (1 + K) ^ η * H ^ (2 * η) := by
    calc
      _ ≤ ((1 + K) * H ^ (2 : ℕ)) ^ η := Real.rpow_le_rpow (by positivity) hbase hη
      _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul hHpos.le]; norm_num
  have hs := short_actual_dual_shape_bound hH hV hK hVK
  have hv : V ≤ K * H ^ (5 / 6 + 2 * η : ℝ) := hVK.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hH (by linarith)) hK.le)
  have hm : H ^ (5 / 6 : ℝ) * (H * (1 + V)) ^ η *
      (1 + H ^ (-(1 / 3 : ℝ)) * V + H ^ (-(1 / 6 : ℝ)) * Real.sqrt V +
        H ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ)) ≤ C₀ * H ^ (5 / 6 + 2 * η : ℝ) := by
    calc
      _ ≤ H ^ (5 / 6 : ℝ) * ((1 + K) ^ η * H ^ (2 * η)) * S :=
        mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) hs (by positivity) (by positivity)
      _ = C₀ * (H ^ (5 / 6 : ℝ) * H ^ (2 * η)) := by dsimp only [C₀]; ring
      _ = _ := by rw [← Real.rpow_add hHpos]
  exact (add_le_add hm hv).trans_eq (by ring)

/-- The actual large-v dual with D=H^delta, U=H^(2/3+1/1000),
and threshold H^delta. Every positive scaled height is included. -/
theorem actual_large_scaling_dual_manuscript_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hFE : EllipticFunctionalEquationInput)
    (hTw : EllipticPrimeQuadraticTwistInput) (hcond : EllipticArithmeticConductorInput)
    {η δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ (1 / 100000000 : ℝ))
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 1 ≤ H → ∀ J : Finset ℕ,
      (∀ v ∈ J, 0 < v ∧ v.Coprime 6 ∧ H ^ δ < (v : ℝ)) →
      ∀ s : ℕ → Finset ShortModel,
      (∀ v ∈ J, ∀ E ∈ s v, E.Primitive ∧ E.discriminant ≠ 0) →
      (∀ v ∈ J, ∀ E ∈ s v, scaledModelWeight w (H / (v : ℝ) ^ 12) E ≠ 0) →
      ∀ P : ℕ → Finset ℕ,
      (∀ v ∈ J, ∀ d ∈ P v, d.Prime ∧ d % 24 = 1 ∧ (d : ℝ) ≤ 2 * H ^ δ) →
      ‖∑ v ∈ J, ∑ d ∈ P v, ∑ E ∈ (s v).filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
        ((scaledModelWeight w (H / (v : ℝ) ^ 12) E).re : ℂ) *
          actualTwistedDeletedDual E d v (H ^ (2 / 3 + 1 / 1000 : ℝ))‖ ≤
        C * H ^ (5 / 6 + 3 * η - 8 * δ : ℝ) := by
  obtain ⟨K, C₀, hK, hC₀, hbound⟩ := actual_large_scaling_twisted_deleted_dual_bound
    poisson hMS hH hFE hTw hcond hη hη1 w hw hw0 hc
  obtain ⟨C₁, hC₁, hbracket⟩ := manuscript_actual_dual_bracket_bound hK hη.le
  refine ⟨C₀ * C₁, mul_pos hC₀ hC₁, ?_⟩
  intro H hH J hJ s hs hweight P hP
  have hHpos := zero_lt_one.trans_le hH
  let V : ℝ := K * H * (H ^ δ) ^ 2 / H ^ (2 / 3 + 1 / 1000 : ℝ)
  have hV : 0 < V := by dsimp only [V]; positivity
  have hVK : V ≤ K * H ^ (1 / 3 : ℝ) := manuscript_actual_dual_length_bound hH hK.le hδ
  have hb := hbound H (H ^ δ) (H ^ (2 / 3 + 1 / 1000 : ℝ)) (H ^ δ)
    hHpos (by positivity) (by positivity) (Real.one_le_rpow hH hδ0) J hJ s hs hweight P hP
  have hscl := hbracket H V hH hV hVK
  apply hb.trans
  calc
    _ ≤ C₀ * H ^ δ * (C₁ * H ^ (5 / 6 + 2 * η : ℝ)) * (H ^ δ) ^ (-9 + η) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscl (by positivity)) (by positivity)
    _ = (C₀ * C₁) * H ^ (5 / 6 + 2 * η - 8 * δ + η * δ : ℝ) := by
      rw [← Real.rpow_mul hHpos.le]
      calc
        _ = (C₀ * C₁) * (H ^ δ * H ^ (5 / 6 + 2 * η : ℝ) * H ^ (δ * (-9 + η))) := by ring
        _ = _ := by
          rw [← Real.rpow_add hHpos, ← Real.rpow_add hHpos]
          congr 2 <;> ring
    _ ≤ _ := by
      have hηδ : η * δ ≤ η := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (by linarith : δ ≤ 1) hη.le
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hH (by linarith)) (mul_pos hC₀ hC₁).le

/-- The large-conductor-squareclass part of the small-v branch, after
the same manuscript parameter choice. No class-tail or moment estimate
is an input: both were proved in the actual large-conductor chain. -/
theorem actual_largeConductor_small_scaling_manuscript_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hFE : EllipticFunctionalEquationInput)
    (hTw : EllipticPrimeQuadraticTwistInput) (hcond : EllipticArithmeticConductorInput)
    {η δ : ℝ} (hη : 0 < η) (hη1 : η < 1) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ (1 / 100000000 : ℝ))
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 4 ≤ H → ∀ J : Finset ℕ,
      (∀ v ∈ J, 0 < v ∧ v.Coprime 6 ∧ (v : ℝ) ≤ H ^ δ) →
      ∀ s : ℕ → Finset ShortModel,
      (∀ v ∈ J, ∀ E ∈ s v, E.Primitive ∧ E.discriminant ≠ 0) →
      (∀ v ∈ J, ∀ E ∈ s v, scaledModelWeight w (H / (v : ℝ) ^ 12) E ≠ 0) →
      (∀ v ∈ J, ∀ E ∈ s v, H ^ (δ / 2) < (conductorSquarefreePart E : ℝ)) →
      ∀ P : ℕ → Finset ℕ,
      (∀ v ∈ J, ∀ d ∈ P v, d.Prime ∧ d % 24 = 1 ∧ (d : ℝ) ≤ 2 * H ^ δ) →
      ‖∑ v ∈ J, ∑ d ∈ P v, ∑ E ∈ (s v).filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
        ((scaledModelWeight w (H / (v : ℝ) ^ 12) E).re : ℂ) *
          actualTwistedDeletedDual E d v (H ^ (2 / 3 + 1 / 1000 : ℝ))‖ ≤
        C * H ^ (5 / 6 + 3 * η + 3 * δ / 4 : ℝ) := by
  obtain ⟨K, C₀, hK, hC₀, hbound⟩ := actual_largeConductor_twisted_deleted_v_sum_bound
    poisson hMS hH hFE hTw hcond hη hη1 w hw hw0 hc
  obtain ⟨C₁, hC₁, hbracket⟩ := manuscript_actual_dual_bracket_bound hK hη.le
  refine ⟨2 * C₀ * C₁, by positivity, ?_⟩
  intro H hH4 J hJ s hs hweight hclass P hP
  have hH : 1 ≤ H := by linarith
  have hHpos : 0 < H := by linarith
  let V : ℝ := K * H * (H ^ δ) ^ 2 / H ^ (2 / 3 + 1 / 1000 : ℝ)
  have hV : 0 < V := by dsimp only [V]; positivity
  have hVK : V ≤ K * H ^ (1 / 3 : ℝ) := manuscript_actual_dual_length_bound hH hK.le hδ
  have hJ' (v : ℕ) (hv : v ∈ J) : 0 < v ∧ v.Coprime 6 ∧ 2 ≤ H / (v : ℝ) ^ 12 :=
    ⟨(hJ v hv).1, (hJ v hv).2.1,
      small_scaling_height_ge_two hH4 (by exact_mod_cast (hJ v hv).1) (hJ v hv).2.2 hδ⟩
  have hb := hbound H (H ^ δ) (H ^ (2 / 3 + 1 / 1000 : ℝ)) (H ^ (δ / 2))
    hHpos (by positivity) (by positivity) (Real.one_le_rpow hH (by linarith))
    J hJ' s hs hweight hclass P hP
  have hbig : H ^ (5 / 6 : ℝ) * (H * (1 + V)) ^ η *
      (1 + H ^ (-(1 / 3 : ℝ)) * V + H ^ (-(1 / 6 : ℝ)) * Real.sqrt V +
        H ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ)) ≤ C₁ * H ^ (5 / 6 + 2 * η : ℝ) :=
    (le_add_of_nonneg_right hV.le).trans (hbracket H V hH hV hVK)
  have hR : 1 / Real.sqrt (H ^ (δ / 2)) + H ^ (-(1 / 12 : ℝ)) ≤
      2 * H ^ (-δ / 4) := by
    have hroot : Real.sqrt (H ^ (δ / 2)) = H ^ (δ / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hHpos.le]
      congr 1
      ring
    have hfirst : 1 / Real.sqrt (H ^ (δ / 2)) = H ^ (-δ / 4) := by
      rw [hroot, one_div, ← Real.rpow_neg hHpos.le]
      congr 1
      ring
    have hsecond : H ^ (-(1 / 12 : ℝ)) ≤ H ^ (-δ / 4) :=
      Real.rpow_le_rpow_of_exponent_le hH (by linarith)
    rw [hfirst]
    linarith
  apply hb.trans
  calc
    _ = (C₀ * H ^ δ * H ^ η) *
        (H ^ (5 / 6 : ℝ) * (H * (1 + V)) ^ η *
          (1 + H ^ (-(1 / 3 : ℝ)) * V + H ^ (-(1 / 6 : ℝ)) * Real.sqrt V +
            H ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ))) *
        (1 / Real.sqrt (H ^ (δ / 2)) + H ^ (-(1 / 12 : ℝ))) := by dsimp only [V]; ring
    _ ≤ (C₀ * H ^ δ * H ^ η) * (C₁ * H ^ (5 / 6 + 2 * η : ℝ)) *
        (2 * H ^ (-δ / 4)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hbig (by positivity)) hR (by positivity) (by positivity)
    _ = (2 * C₀ * C₁) *
        (H ^ δ * H ^ η * H ^ (5 / 6 + 2 * η : ℝ) * H ^ (-δ / 4)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hHpos, ← Real.rpow_add hHpos, ← Real.rpow_add hHpos]
      congr 2 <;> ring

#print axioms short_actual_dual_shape_bound
#print axioms manuscript_actual_dual_length_bound
#print axioms manuscript_actual_dual_bracket_bound
#print axioms actual_large_scaling_dual_manuscript_bound
#print axioms actual_largeConductor_small_scaling_manuscript_bound

end EllipticFirstMoment
