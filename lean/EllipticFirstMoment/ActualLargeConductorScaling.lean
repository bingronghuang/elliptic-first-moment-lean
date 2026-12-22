import EllipticFirstMoment.ActualLargeConductorDual

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
# Summing the actual large-squareclass dual over scaling integers

The tail square root gives exactly Y_v^(5/6)/sqrt(R)+Y_v^(3/4).
After Y_v=Y/v^12 these contribute v^(-10) and v^(-9).
The proved varying-length bracket has the manuscript's extra negative
powers of v. The actual finite signed sum over every v,d,k and model is
therefore bounded by a convergent numerical series, with constants fixed
before all finite families. Source awaiting compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

namespace ActualLargeConductor

theorem tail_sqrt_product_le {Y R : ℝ} (hY : 0 < Y) (hR : 0 < R) (η : ℝ) :
    Real.sqrt (Y ^ (2 * η) * (Y ^ (5 / 6 : ℝ) / R + Y ^ (2 / 3 : ℝ))) *
        Y ^ (5 / 12 : ℝ) ≤
      Y ^ η * (Y ^ (5 / 6 : ℝ) / Real.sqrt R + Y ^ (3 / 4 : ℝ)) := by
  have hηroot : Real.sqrt (Y ^ (2 * η)) = Y ^ η := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hY.le]
    congr 1
    ring
  have h₁ : (Y ^ (5 / 12 : ℝ) / Real.sqrt R) ^ 2 = Y ^ (5 / 6 : ℝ) / R := by
    rw [div_pow, Real.sq_sqrt hR.le, ← Real.rpow_mul_natCast hY.le]
    norm_num
  have h₂ : (Y ^ (1 / 3 : ℝ)) ^ 2 = Y ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_mul_natCast hY.le]
    norm_num
  have hsum : Real.sqrt (Y ^ (5 / 6 : ℝ) / R + Y ^ (2 / 3 : ℝ)) ≤
      Y ^ (5 / 12 : ℝ) / Real.sqrt R + Y ^ (1 / 3 : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [add_sq, h₁, h₂]
    have hp : 0 ≤ (Y ^ (5 / 12 : ℝ) / Real.sqrt R) * Y ^ (1 / 3 : ℝ) := by positivity
    nlinarith
  have h56 : Y ^ (5 / 12 : ℝ) * Y ^ (5 / 12 : ℝ) = Y ^ (5 / 6 : ℝ) := by
    rw [← Real.rpow_add hY]
    congr 1 <;> norm_num
  have h34 : Y ^ (1 / 3 : ℝ) * Y ^ (5 / 12 : ℝ) = Y ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hY]
    congr 1 <;> norm_num
  calc
    _ = Y ^ η * Real.sqrt (Y ^ (5 / 6 : ℝ) / R + Y ^ (2 / 3 : ℝ)) * Y ^ (5 / 12 : ℝ) := by
      rw [Real.sqrt_mul (Real.rpow_nonneg hY.le _), hηroot]
    _ ≤ Y ^ η * (Y ^ (5 / 12 : ℝ) / Real.sqrt R + Y ^ (1 / 3 : ℝ)) * Y ^ (5 / 12 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by positivity)) (by positivity)
    _ = Y ^ η * ((Y ^ (5 / 12 : ℝ) * Y ^ (5 / 12 : ℝ)) / Real.sqrt R +
        Y ^ (1 / 3 : ℝ) * Y ^ (5 / 12 : ℝ)) := by ring
    _ = _ := by rw [h56, h34]

/-- A single summable v-power bounds both actual tail contributions. -/
theorem scaled_tail_mass_le {Y R r η : ℝ}
    (hY : 0 < Y) (hR : 0 < R) (hr : 1 ≤ r) (hη : 0 ≤ η) :
    r ^ η * Real.sqrt ((Y / r ^ 12) ^ (2 * η) *
      ((Y / r ^ 12) ^ (5 / 6 : ℝ) / R + (Y / r ^ 12) ^ (2 / 3 : ℝ))) *
        (Y / r ^ 12) ^ (5 / 12 : ℝ) ≤
      Y ^ η * Y ^ (5 / 6 : ℝ) * (1 / Real.sqrt R + Y ^ (-(1 / 12 : ℝ))) *
        r ^ (-9 + η) := by
  have hrpos := zero_lt_one.trans_le hr
  have hy : 0 < Y / r ^ 12 := by positivity
  have hyY : Y / r ^ 12 ≤ Y := div_le_self hY.le (one_le_pow₀ hr)
  have hsmall : (Y / r ^ 12) ^ η ≤ Y ^ η := Real.rpow_le_rpow hy.le hyY hη
  have h56 : (Y / r ^ 12) ^ (5 / 6 : ℝ) = Y ^ (5 / 6 : ℝ) * r ^ (-10 : ℝ) := by
    convert ActualDeletedDualBound.scaled_div_rpow hY.le hrpos 12 (5 / 6 : ℝ) using 1 <;> norm_num
  have h34 : (Y / r ^ 12) ^ (3 / 4 : ℝ) = Y ^ (3 / 4 : ℝ) * r ^ (-9 : ℝ) := by
    convert ActualDeletedDualBound.scaled_div_rpow hY.le hrpos 12 (3 / 4 : ℝ) using 1 <;> norm_num
  have hY34 : Y ^ (3 / 4 : ℝ) = Y ^ (5 / 6 : ℝ) * Y ^ (-(1 / 12 : ℝ)) := by
    rw [← Real.rpow_add hY]
    congr 1 <;> norm_num
  have hrpow : r ^ (-10 : ℝ) ≤ r ^ (-9 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
  have hmass : (Y / r ^ 12) ^ (5 / 6 : ℝ) / Real.sqrt R + (Y / r ^ 12) ^ (3 / 4 : ℝ) ≤
      Y ^ (5 / 6 : ℝ) * (1 / Real.sqrt R + Y ^ (-(1 / 12 : ℝ))) * r ^ (-9 : ℝ) := by
    rw [h56, h34, hY34]
    calc
      _ ≤ (Y ^ (5 / 6 : ℝ) * r ^ (-9 : ℝ)) / Real.sqrt R +
          (Y ^ (5 / 6 : ℝ) * Y ^ (-(1 / 12 : ℝ))) * r ^ (-9 : ℝ) :=
        add_le_add (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrpow (by positivity)) (Real.sqrt_nonneg _)) le_rfl
      _ = _ := by ring
  have hrcombine : r ^ η * r ^ (-9 : ℝ) = r ^ (-9 + η) := by
    rw [← Real.rpow_add hrpos]
    congr 1
    ring
  calc
    _ = r ^ η * (Real.sqrt ((Y / r ^ 12) ^ (2 * η) *
        ((Y / r ^ 12) ^ (5 / 6 : ℝ) / R + (Y / r ^ 12) ^ (2 / 3 : ℝ))) *
          (Y / r ^ 12) ^ (5 / 12 : ℝ)) := by ring
    _ ≤ r ^ η * ((Y / r ^ 12) ^ η *
        ((Y / r ^ 12) ^ (5 / 6 : ℝ) / Real.sqrt R + (Y / r ^ 12) ^ (3 / 4 : ℝ))) :=
      mul_le_mul_of_nonneg_left (tail_sqrt_product_le hy hR η) (by positivity)
    _ ≤ r ^ η * (Y ^ η *
        (Y ^ (5 / 6 : ℝ) * (1 / Real.sqrt R + Y ^ (-(1 / 12 : ℝ))) * r ^ (-9 : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hsmall hmass (by positivity) (by positivity)) (by positivity)
    _ = (Y ^ η * Y ^ (5 / 6 : ℝ) * (1 / Real.sqrt R + Y ^ (-(1 / 12 : ℝ)))) *
        (r ^ η * r ^ (-9 : ℝ)) := by ring
    _ = _ := by rw [hrcombine]

theorem scaled_largeConductor_shape_le {Y V R r η : ℝ}
    (hY : 0 < Y) (hV : 0 < V) (hR : 0 < R) (hr : 1 ≤ r) (hη : 0 ≤ η) :
    r ^ η * Real.sqrt ((Y / r ^ 12) ^ (2 * η) *
      ((Y / r ^ 12) ^ (5 / 6 : ℝ) / R + (Y / r ^ 12) ^ (2 / 3 : ℝ))) *
      (Y / r ^ 12) ^ (5 / 12 : ℝ) * ((Y / r ^ 12) * (1 + V / r ^ 10)) ^ η *
      (1 + (Y / r ^ 12) ^ (-(1 / 3 : ℝ)) * (V / r ^ 10) +
        (Y / r ^ 12) ^ (-(1 / 6 : ℝ)) * Real.sqrt (V / r ^ 10) +
        (Y / r ^ 12) ^ (-(7 / 12 : ℝ)) * (V / r ^ 10) ^ (3 / 2 : ℝ)) ≤
      (Y ^ η * Y ^ (5 / 6 : ℝ) * (Y * (1 + V)) ^ η *
        (1 / Real.sqrt R + Y ^ (-(1 / 12 : ℝ))) * r ^ (-9 + η) *
        (1 + Y ^ (-(1 / 3 : ℝ)) * V + Y ^ (-(1 / 6 : ℝ)) * Real.sqrt V +
          Y ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ))) := by
  have hrpos := zero_lt_one.trans_le hr
  have hyY : Y / r ^ 12 ≤ Y := div_le_self hY.le (one_le_pow₀ hr)
  have hvV : V / r ^ 10 ≤ V := div_le_self hV.le (one_le_pow₀ hr)
  have hpower : ((Y / r ^ 12) * (1 + V / r ^ 10)) ^ η ≤ (Y * (1 + V)) ^ η :=
    Real.rpow_le_rpow (by positivity)
      (mul_le_mul hyY (add_le_add le_rfl hvV) (by positivity) hY.le) hη
  have hshape := ActualDeletedDualBound.scaled_dual_shape_le hY hV hr
  have hshape' : 1 + (Y / r ^ 12) ^ (-(1 / 3 : ℝ)) * (V / r ^ 10) +
      (Y / r ^ 12) ^ (-(1 / 6 : ℝ)) * Real.sqrt (V / r ^ 10) +
      (Y / r ^ 12) ^ (-(7 / 12 : ℝ)) * (V / r ^ 10) ^ (3 / 2 : ℝ) ≤
      1 + Y ^ (-(1 / 3 : ℝ)) * V + Y ^ (-(1 / 6 : ℝ)) * Real.sqrt V +
        Y ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ) := by
    rw [ActualDeletedDualBound.scaled_dual_shape hY hV hrpos]
    exact hshape
  calc
    _ ≤ (Y ^ η * Y ^ (5 / 6 : ℝ) * (1 / Real.sqrt R + Y ^ (-(1 / 12 : ℝ))) *
        r ^ (-9 + η)) * (Y * (1 + V)) ^ η *
        (1 + Y ^ (-(1 / 3 : ℝ)) * V + Y ^ (-(1 / 6 : ℝ)) * Real.sqrt V +
          Y ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ)) :=
      mul_le_mul (mul_le_mul (scaled_tail_mass_le hY hR hr hη) hpower
        (by positivity) (by positivity)) hshape' (by positivity) (by positivity)
    _ = _ := by ring

end ActualLargeConductor

/-- Every scaling integer in the positive-height range is now summed.
Both finite families may depend on v, as in the original primitive
reindexing. In particular the twist family may impose (d,v)=1. -/
theorem actual_largeConductor_twisted_deleted_v_sum_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hFE : EllipticFunctionalEquationInput)
    (hTw : EllipticPrimeQuadraticTwistInput) (hcond : EllipticArithmeticConductorInput)
    {η : ℝ} (hη : 0 < η) (hη1 : η < 1) (w : 𝓢(ℝ × ℝ, ℂ))
    (hw : ∀ z, w z = ((w z).re : ℂ)) (hw0 : ∀ z, 0 ≤ (w z).re)
    (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ Y D U R : ℝ,
      0 < Y → 0 < D → 0 < U → 1 ≤ R → ∀ J : Finset ℕ,
      (∀ v ∈ J, 0 < v ∧ v.Coprime 6 ∧ 2 ≤ Y / (v : ℝ) ^ 12) →
      ∀ s : ℕ → Finset ShortModel,
      (∀ v ∈ J, ∀ E ∈ s v, E.Primitive ∧ E.discriminant ≠ 0) →
      (∀ v ∈ J, ∀ E ∈ s v, scaledModelWeight w (Y / (v : ℝ) ^ 12) E ≠ 0) →
      (∀ v ∈ J, ∀ E ∈ s v, R < (conductorSquarefreePart E : ℝ)) →
      ∀ P : ℕ → Finset ℕ,
      (∀ v ∈ J, ∀ d ∈ P v, d.Prime ∧ d % 24 = 1 ∧ (d : ℝ) ≤ 2 * D) →
      let V := K * Y * D ^ 2 / U
      ‖∑ v ∈ J, ∑ d ∈ P v, ∑ E ∈ (s v).filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
        ((scaledModelWeight w (Y / (v : ℝ) ^ 12) E).re : ℂ) *
          actualTwistedDeletedDual E d v U‖ ≤
        C * D * Y ^ η * Y ^ (5 / 6 : ℝ) * (Y * (1 + V)) ^ η *
          (1 / Real.sqrt R + Y ^ (-(1 / 12 : ℝ))) *
          (1 + Y ^ (-(1 / 3 : ℝ)) * V + Y ^ (-(1 / 6 : ℝ)) * Real.sqrt V +
            Y ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ)) := by
  obtain ⟨K, C₀, hK, hC₀, hbound⟩ := actual_largeConductor_twisted_deleted_dual_bound
    poisson hMS hH hFE hTw hcond hη w hw hw0 hc
  have hsummable : Summable (fun v : ℕ => (v : ℝ) ^ (-9 + η)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  let Z : ℝ := 1 + ∑' v : ℕ, (v : ℝ) ^ (-9 + η)
  have hZ : 0 < Z := by
    have hz : 0 ≤ ∑' v : ℕ, (v : ℝ) ^ (-9 + η) :=
      tsum_nonneg (fun v : ℕ => Real.rpow_nonneg (Nat.cast_nonneg v) (-9 + η))
    dsimp only [Z]
    linarith
  refine ⟨K, C₀ * Z, hK, mul_pos hC₀ hZ, ?_⟩
  intro Y D U R hY hD hU hR J hJ s hs hweight hclass P hP
  dsimp only
  let V : ℝ := K * Y * D ^ 2 / U
  have hV : 0 < V := by dsimp only [V]; positivity
  have hRpos := zero_lt_one.trans_le hR
  let B : ℝ := C₀ * D * Y ^ η * Y ^ (5 / 6 : ℝ) * (Y * (1 + V)) ^ η *
    (1 / Real.sqrt R + Y ^ (-(1 / 12 : ℝ))) *
    (1 + Y ^ (-(1 / 3 : ℝ)) * V + Y ^ (-(1 / 6 : ℝ)) * Real.sqrt V +
      Y ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hpoint (v : ℕ) (hvJ : v ∈ J) :
      ‖∑ d ∈ P v, ∑ E ∈ (s v).filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
        ((scaledModelWeight w (Y / (v : ℝ) ^ 12) E).re : ℂ) *
          actualTwistedDeletedDual E d v U‖ ≤ B * (v : ℝ) ^ (-9 + η) := by
    have hvpos : (0 : ℝ) < v := Nat.cast_pos.mpr (hJ v hvJ).1
    have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast (hJ v hvJ).1
    have he : K * (Y / (v : ℝ) ^ 12) * D ^ 2 * (v : ℝ) ^ 2 / U =
        V / (v : ℝ) ^ 10 := by
      dsimp only [V]
      field_simp [hU.ne', hvpos.ne'] <;> ring
    have h := hbound (Y / (v : ℝ) ^ 12) D U R (hJ v hvJ).2.2 hD hU hR
      v (hJ v hvJ).1 (hJ v hvJ).2.1 (s v) (hs v hvJ) (hweight v hvJ)
      (hclass v hvJ) (P v) (hP v hvJ)
    dsimp only at h
    rw [he] at h
    have hscale := ActualLargeConductor.scaled_largeConductor_shape_le hY hV hRpos hv1 hη.le
    calc
      _ ≤ (C₀ * D) * ((v : ℝ) ^ η *
          Real.sqrt ((Y / (v : ℝ) ^ 12) ^ (2 * η) *
            ((Y / (v : ℝ) ^ 12) ^ (5 / 6 : ℝ) / R +
              (Y / (v : ℝ) ^ 12) ^ (2 / 3 : ℝ))) *
          (Y / (v : ℝ) ^ 12) ^ (5 / 12 : ℝ) *
          ((Y / (v : ℝ) ^ 12) * (1 + V / (v : ℝ) ^ 10)) ^ η *
          (1 + (Y / (v : ℝ) ^ 12) ^ (-(1 / 3 : ℝ)) * (V / (v : ℝ) ^ 10) +
            (Y / (v : ℝ) ^ 12) ^ (-(1 / 6 : ℝ)) * Real.sqrt (V / (v : ℝ) ^ 10) +
            (Y / (v : ℝ) ^ 12) ^ (-(7 / 12 : ℝ)) *
              (V / (v : ℝ) ^ 10) ^ (3 / 2 : ℝ))) := by
        simpa only [mul_assoc] using h
      _ ≤ (C₀ * D) * ((Y ^ η * Y ^ (5 / 6 : ℝ) * (Y * (1 + V)) ^ η *
          (1 / Real.sqrt R + Y ^ (-(1 / 12 : ℝ)))) * (v : ℝ) ^ (-9 + η) *
          (1 + Y ^ (-(1 / 3 : ℝ)) * V + Y ^ (-(1 / 6 : ℝ)) * Real.sqrt V +
            Y ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ))) := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hscale (mul_nonneg hC₀.le hD.le)
      _ = _ := by dsimp only [B]; ring
  have hseries : (∑ v ∈ J, (v : ℝ) ^ (-9 + η)) ≤ Z := by
    have ht := hsummable.sum_le_tsum J (fun v hv => Real.rpow_nonneg (Nat.cast_nonneg v) _)
    dsimp only [Z]
    linarith
  calc
    _ ≤ ∑ v ∈ J, ‖∑ d ∈ P v, ∑ E ∈ (s v).filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
        ((scaledModelWeight w (Y / (v : ℝ) ^ 12) E).re : ℂ) *
          actualTwistedDeletedDual E d v U‖ := norm_sum_le _ _
    _ ≤ ∑ v ∈ J, B * (v : ℝ) ^ (-9 + η) := Finset.sum_le_sum hpoint
    _ = B * ∑ v ∈ J, (v : ℝ) ^ (-9 + η) := (Finset.mul_sum _ _ _).symm
    _ ≤ B * Z := mul_le_mul_of_nonneg_left hseries hB
    _ = _ := by dsimp only [B, V]; ring

#print axioms ActualLargeConductor.tail_sqrt_product_le
#print axioms ActualLargeConductor.scaled_tail_mass_le
#print axioms ActualLargeConductor.scaled_largeConductor_shape_le
#print axioms actual_largeConductor_twisted_deleted_v_sum_bound

end EllipticFirstMoment
