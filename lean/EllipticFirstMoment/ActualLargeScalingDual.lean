import EllipticFirstMoment.ActualTwistedDeletedMassBound
import EllipticFirstMoment.ActualSmallConductorSupport
import EllipticFirstMoment.ActualLargeScaleCentral

set_option autoImplicit false
set_option maxHeartbeats 2400000

/-!
# The actual deleted quadratic-twist dual for all large scaling integers

The whole weighted model and twist sum is bounded at every positive
scaled height. The usual moment controls heights at least two; the
proved actual linear smoothing bound controls the terminal heights.
The concrete conductor lengths are derived from compact support.
Only the elementary numerical tail lemma is used from
ActualLargeScaleCentral; no central-value upper theorem enters.
Development source awaiting root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem actual_twisted_deleted_scaled_full_shape {H V η : ℝ} {v : ℕ}
    (hH : 0 < H) (hV : 0 < V) (hη : 0 ≤ η) (hv : 0 < v) :
    (v : ℝ) ^ η * (H / (v : ℝ) ^ 12) ^ (5 / 6 : ℝ) *
        ((H / (v : ℝ) ^ 12) * (1 + V / (v : ℝ) ^ 10)) ^ η *
        (1 + (H / (v : ℝ) ^ 12) ^ (-(1 / 3 : ℝ)) * (V / (v : ℝ) ^ 10) +
          (H / (v : ℝ) ^ 12) ^ (-(1 / 6 : ℝ)) * Real.sqrt (V / (v : ℝ) ^ 10) +
          (H / (v : ℝ) ^ 12) ^ (-(7 / 12 : ℝ)) * (V / (v : ℝ) ^ 10) ^ (3 / 2 : ℝ)) ≤
      (H ^ (5 / 6 : ℝ) * (H * (1 + V)) ^ η *
        (1 + H ^ (-(1 / 3 : ℝ)) * V + H ^ (-(1 / 6 : ℝ)) * Real.sqrt V +
          H ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ))) * (v : ℝ) ^ (-10 + η) := by
  have hvpos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hYH : H / (v : ℝ) ^ 12 ≤ H := div_le_self hH.le (one_le_pow₀ hv1)
  have hVV : V / (v : ℝ) ^ 10 ≤ V := div_le_self hV.le (one_le_pow₀ hv1)
  have hpower : ((H / (v : ℝ) ^ 12) * (1 + V / (v : ℝ) ^ 10)) ^ η ≤
      (H * (1 + V)) ^ η := Real.rpow_le_rpow (by positivity)
    (mul_le_mul hYH (add_le_add le_rfl hVV) (by positivity) hH.le) hη
  have hshape :
      1 + (H / (v : ℝ) ^ 12) ^ (-(1 / 3 : ℝ)) * (V / (v : ℝ) ^ 10) +
        (H / (v : ℝ) ^ 12) ^ (-(1 / 6 : ℝ)) * Real.sqrt (V / (v : ℝ) ^ 10) +
        (H / (v : ℝ) ^ 12) ^ (-(7 / 12 : ℝ)) * (V / (v : ℝ) ^ 10) ^ (3 / 2 : ℝ) ≤
      1 + H ^ (-(1 / 3 : ℝ)) * V + H ^ (-(1 / 6 : ℝ)) * Real.sqrt V +
        H ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ) := by
    rw [ActualDeletedDualBound.scaled_dual_shape hH hV hvpos]
    exact ActualDeletedDualBound.scaled_dual_shape_le hH hV hv1
  rw [covariance_scaled_height_mass hH.le hv η]
  calc
    _ ≤ (H ^ (5 / 6 : ℝ) * (v : ℝ) ^ (-10 + η)) * (H * (1 + V)) ^ η *
        (1 + H ^ (-(1 / 3 : ℝ)) * V + H ^ (-(1 / 6 : ℝ)) * Real.sqrt V +
          H ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpower (by positivity)) hshape
        (by positivity) (by positivity)
    _ = _ := by ring

/-- All actual dual terms with v>Z, at every scaled height. Both the
model family and prime-twist family may depend on v. In particular the
prime family may already impose coprimality with v. -/
theorem actual_large_scaling_twisted_deleted_dual_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hFE : EllipticFunctionalEquationInput)
    (hTw : EllipticPrimeQuadraticTwistInput) (hcond : EllipticArithmeticConductorInput)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ H D U Z : ℝ,
      0 < H → 0 < D → 0 < U → 1 ≤ Z → ∀ J : Finset ℕ,
      (∀ v ∈ J, 0 < v ∧ v.Coprime 6 ∧ Z < (v : ℝ)) →
      ∀ s : ℕ → Finset ShortModel,
      (∀ v ∈ J, ∀ E ∈ s v, E.Primitive ∧ E.discriminant ≠ 0) →
      (∀ v ∈ J, ∀ E ∈ s v, scaledModelWeight w (H / (v : ℝ) ^ 12) E ≠ 0) →
      ∀ P : ℕ → Finset ℕ,
      (∀ v ∈ J, ∀ d ∈ P v, d.Prime ∧ d % 24 = 1 ∧ (d : ℝ) ≤ 2 * D) →
      let V := K * H * D ^ 2 / U
      ‖∑ v ∈ J, ∑ d ∈ P v, ∑ E ∈ (s v).filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
        ((scaledModelWeight w (H / (v : ℝ) ^ 12) E).re : ℂ) *
          actualTwistedDeletedDual E d v U‖ ≤
        C * D *
          (H ^ (5 / 6 : ℝ) * (H * (1 + V)) ^ η *
            (1 + H ^ (-(1 / 3 : ℝ)) * V + H ^ (-(1 / 6 : ℝ)) * Real.sqrt V +
              H ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ)) + V) * Z ^ (-9 + η) := by
  obtain ⟨K, hK, hlength⟩ := actualTwistedDeletedLength_on_scaled_support
    hcond w w.continuous hc
  obtain ⟨C₀, hC₀, hlarge⟩ := actual_twisted_deleted_family_full_mass_bound
    poisson hMS hH hFE hTw hη w hw hw0 hc
  obtain ⟨C₁, hC₁, hsmall⟩ := actual_twisted_deleted_family_bounded_height_bound
    hH hFE hTw hη w hw0 hc
  refine ⟨K, 4 * (C₀ + C₁), hK, by positivity, ?_⟩
  intro H D U Z hHpos hD hU hZ J hJ s hs hweight P hP
  dsimp only
  let V : ℝ := K * H * D ^ 2 / U
  let B₀ : ℝ := H ^ (5 / 6 : ℝ) * (H * (1 + V)) ^ η *
    (1 + H ^ (-(1 / 3 : ℝ)) * V + H ^ (-(1 / 6 : ℝ)) * Real.sqrt V +
      H ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ))
  let B : ℝ := B₀ + V
  have hV : 0 < V := by dsimp only [V]; positivity
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hpoint (v : ℕ) (hvJ : v ∈ J) (d : ℕ) (hdP : d ∈ P v) :
      ‖∑ E ∈ (s v).filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
        ((scaledModelWeight w (H / (v : ℝ) ^ 12) E).re : ℂ) *
          actualTwistedDeletedDual E d v U‖ ≤
        ((C₀ + C₁) * B) * (v : ℝ) ^ (-10 + η) := by
    have hv := (hJ v hvJ).1
    have hvpos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
    let s₀ := (s v).filter (fun E => ¬ (d : ℤ) ∣ E.discriminant)
    have hs₀ (E : ShortModel) (hE : E ∈ s₀) : E ∈ s v ∧ ¬ (d : ℤ) ∣ E.discriminant :=
      Finset.mem_filter.mp hE
    have he : K * (H / (v : ℝ) ^ 12) * D ^ 2 * (v : ℝ) ^ 2 / U =
        V / (v : ℝ) ^ 10 := by
      dsimp only [V]
      field_simp [hU.ne', hvpos.ne'] <;> ring
    have hlen (k : ℕ) (hk : k ∈ (EulerDeletion.radical v ^ 2).divisors)
        (E : ShortModel) (hE : E ∈ s₀) :
        0 < (ellipticFEConductor E.curve : ℝ) * (d : ℝ) ^ 2 * k / U ∧
        (ellipticFEConductor E.curve : ℝ) * (d : ℝ) ^ 2 * k / U ≤ V / (v : ℝ) ^ 10 := by
      have h := hlength (H / (v : ℝ) ^ 12) D U (by positivity) hD hU v hv k hk
        d (hP v hvJ d hdP).1.pos (hP v hvJ d hdP).2.2 E
        (hs v hvJ E (hs₀ E hE).1).2 (hweight v hvJ E (hs₀ E hE).1)
      simpa only [he] using h
    by_cases hY : 2 ≤ H / (v : ℝ) ^ 12
    · have hb := hlarge (H / (v : ℝ) ^ 12) (V / (v : ℝ) ^ 10) hY (by positivity)
        s₀ (fun E hE => hs v hvJ E (hs₀ E hE).1)
        (fun E hE => hweight v hvJ E (hs₀ E hE).1)
        d v (hP v hvJ d hdP).1 (hP v hvJ d hdP).2.1 hv (hJ v hvJ).2.1
        (fun E hE => (hs₀ E hE).2) U
        (fun k hk E hE => (hlen k hk E hE).1) (fun k hk E hE => (hlen k hk E hE).2)
      apply hb.trans
      calc
        _ ≤ C₀ * (B₀ * (v : ℝ) ^ (-10 + η)) := by
          simpa only [mul_assoc, B₀] using mul_le_mul_of_nonneg_left
            (actual_twisted_deleted_scaled_full_shape hHpos hV hη.le hv) hC₀.le
        _ ≤ ((C₀ + C₁) * B) * (v : ℝ) ^ (-10 + η) := by
          have hb₀ : B₀ ≤ B := by dsimp only [B]; linarith
          have hc₀ : C₀ ≤ C₀ + C₁ := by linarith
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
            (mul_le_mul hc₀ hb₀ hB₀ (by positivity)) (by positivity : 0 ≤ (v : ℝ) ^ (-10 + η))
    · have hb := hsmall (H / (v : ℝ) ^ 12) (V / (v : ℝ) ^ 10) (by positivity)
        (le_of_not_ge hY) (by positivity) s₀ (fun E hE => hs v hvJ E (hs₀ E hE).1)
        (fun E hE => hweight v hvJ E (hs₀ E hE).1)
        d v (hP v hvJ d hdP).1 (hP v hvJ d hdP).2.1 hv (hJ v hvJ).2.1
        (fun E hE => (hs₀ E hE).2) U
        (fun k hk E hE => (hlen k hk E hE).1) (fun k hk E hE => (hlen k hk E hE).2)
      apply hb.trans
      have heV : (v : ℝ) ^ η * (V / (v : ℝ) ^ 10) = V * (v : ℝ) ^ (-10 + η) := by
        have hvpow : V / (v : ℝ) ^ 10 = V * (v : ℝ) ^ (-10 : ℝ) := by
          simpa using ActualDeletedDualBound.scaled_div_rpow hV.le hvpos 10 1
        rw [hvpow]
        calc
          _ = V * ((v : ℝ) ^ (-10 : ℝ) * (v : ℝ) ^ η) := by ring
          _ = _ := by rw [← Real.rpow_add hvpos]
      calc
        _ = (C₁ * V) * (v : ℝ) ^ (-10 + η) := by
          calc
            _ = C₁ * ((v : ℝ) ^ η * (V / (v : ℝ) ^ 10)) := by ring
            _ = _ := by rw [heV]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul (by linarith : C₁ ≤ C₀ + C₁)
            (by dsimp only [B]; linarith : V ≤ B) hV.le (by positivity)) (by positivity)
  have hcard (v : ℕ) (hv : v ∈ J) : ((P v).card : ℝ) ≤ 2 * D :=
    nat_positive_interval_card_le (P v) (by positivity)
      (fun d hd => (hP v hv d hd).1.pos) (fun d hd => (hP v hv d hd).2.2)
  have htail := sum_large_scaling_rpow_le hη1 hZ J (fun v hv => (hJ v hv).2.2)
  calc
    _ ≤ ∑ v ∈ J, ∑ d ∈ P v,
        ‖∑ E ∈ (s v).filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
          ((scaledModelWeight w (H / (v : ℝ) ^ 12) E).re : ℂ) *
            actualTwistedDeletedDual E d v U‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun v hv => norm_sum_le _ _))
    _ ≤ ∑ v ∈ J, ((P v).card : ℝ) * (((C₀ + C₁) * B) * (v : ℝ) ^ (-10 + η)) := by
      apply Finset.sum_le_sum
      intro v hv
      exact (Finset.sum_le_sum (hpoint v hv)).trans_eq (by simp)
    _ ≤ ∑ v ∈ J, (2 * D) * (((C₀ + C₁) * B) * (v : ℝ) ^ (-10 + η)) :=
      Finset.sum_le_sum (fun v hv => mul_le_mul_of_nonneg_right (hcard v hv) (by positivity))
    _ = ((2 * D) * ((C₀ + C₁) * B)) * ∑ v ∈ J, (v : ℝ) ^ (-10 + η) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      ring
    _ ≤ ((2 * D) * ((C₀ + C₁) * B)) * (2 * Z ^ (-9 + η)) :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    _ = _ := by dsimp only [B, B₀, V]; ring

#print axioms actual_twisted_deleted_scaled_full_shape
#print axioms actual_large_scaling_twisted_deleted_dual_bound

end EllipticFirstMoment
