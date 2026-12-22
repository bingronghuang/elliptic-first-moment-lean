import EllipticFirstMoment.RawDyadicEpsilonAbsorption
import EllipticFirstMoment.RawPoissonSignedBlocks
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false

/-!
# Absolute dyadic summation of the actual original blocks

The five nonnegative monomials use the same proved envelope constant.
The actual four-sign block is controlled pointwise by the proved
original-block estimate and the triangle inequality. This gives both
its absolute summability and a uniform bound for every finite scale sum.
The essential lengths are arbitrary positive reals, including values
below one. Their later specialization retains the full original data.

This source awaits root-controlled compilation and axiom audit.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

/-- A common envelope constant controls the five shifted monomials.
No lower bound of one is imposed on either essential length. -/
theorem raw_five_monomial_envelope_summation {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b d : Fin 5 → ℝ,
      (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) → (∀ i, 0 ≤ d i) →
      (∀ i, a i + b i + 14 * t ≤ 7) →
      ∀ H₀ K₀ : ℝ, 0 < H₀ → 0 < K₀ →
      Summable (fun p : ℕ × ℕ => ∑ i : Fin 5,
        d i * (RawDyadic.length p.1 ^ (a i + 6 * t) * RawDyadic.length p.2 ^ (b i + 6 * t) /
          (1 + RawDyadic.length p.1 / H₀ + RawDyadic.length p.2 / K₀) ^ 7)) ∧
      (∑' p : ℕ × ℕ, ∑ i : Fin 5,
        d i * (RawDyadic.length p.1 ^ (a i + 6 * t) * RawDyadic.length p.2 ^ (b i + 6 * t) /
          (1 + RawDyadic.length p.1 / H₀ + RawDyadic.length p.2 / K₀) ^ 7)) ≤
        C * H₀ ^ (7 * t) * K₀ ^ (7 * t) *
          (∑ i : Fin 5, d i * H₀ ^ (a i) * K₀ ^ (b i)) := by
  obtain ⟨C, hC, henv⟩ := RawDyadic.raw_envelope_summation ht
  refine ⟨C, hC, ?_⟩
  intro a b d ha hb hd hJ H₀ K₀ hH₀ hK₀
  have he (i : Fin 5) := henv (a i + 6 * t) (b i + 6 * t)
    (by linarith [ha i]) (by linarith [hb i]) 7 (by norm_num; linarith [hJ i]) H₀ K₀ hH₀ hK₀
  have hs (i : Fin 5) : Summable (fun p : ℕ × ℕ =>
      d i * (RawDyadic.length p.1 ^ (a i + 6 * t) * RawDyadic.length p.2 ^ (b i + 6 * t) /
        (1 + RawDyadic.length p.1 / H₀ + RawDyadic.length p.2 / K₀) ^ 7)) :=
    (he i).1.mul_left (d i)
  have htotal (i : Fin 5) :
      (∑' p : ℕ × ℕ, d i *
        (RawDyadic.length p.1 ^ (a i + 6 * t) * RawDyadic.length p.2 ^ (b i + 6 * t) /
          (1 + RawDyadic.length p.1 / H₀ + RawDyadic.length p.2 / K₀) ^ 7)) ≤
        C * H₀ ^ (7 * t) * K₀ ^ (7 * t) * (d i * H₀ ^ (a i) * K₀ ^ (b i)) := by
    calc
      _ = d i * (∑' p : ℕ × ℕ,
          RawDyadic.length p.1 ^ (a i + 6 * t) * RawDyadic.length p.2 ^ (b i + 6 * t) /
            (1 + RawDyadic.length p.1 / H₀ + RawDyadic.length p.2 / K₀) ^ 7) := tsum_mul_left
      _ ≤ d i * (C * H₀ ^ ((a i + 6 * t) + t) * K₀ ^ ((b i + 6 * t) + t)) :=
        mul_le_mul_of_nonneg_left (he i).2.2 (hd i)
      _ = _ := by
        have haexp : (a i + 6 * t) + t = a i + 7 * t := by ring
        have hbexp : (b i + 6 * t) + t = b i + 7 * t := by ring
        rw [haexp, hbexp, Real.rpow_add hH₀, Real.rpow_add hK₀]
        ring
  refine ⟨summable_sum (fun i _ => hs i), ?_⟩
  calc
    _ = ∑ i : Fin 5, ∑' p : ℕ × ℕ, d i *
        (RawDyadic.length p.1 ^ (a i + 6 * t) * RawDyadic.length p.2 ^ (b i + 6 * t) /
          (1 + RawDyadic.length p.1 / H₀ + RawDyadic.length p.2 / K₀) ^ 7) :=
      Summable.tsum_finsetSum (fun i _ => hs i)
    _ ≤ ∑ i : Fin 5, C * H₀ ^ (7 * t) * K₀ ^ (7 * t) *
        (d i * H₀ ^ (a i) * K₀ ^ (b i)) := Finset.sum_le_sum (fun i _ => htotal i)
    _ = _ := by rw [Finset.mul_sum]

/-- The total small power is absorbed after substituting the essential
lengths. Bounding them above by cP also covers essential lengths below one. -/
theorem raw_dyadic_essential_small_power_le {c P A B ε : ℝ}
    (hc : 1 ≤ c) (hP : 1 ≤ P) (hA : 1 ≤ A) (hB : 1 ≤ B) (hε : 0 < ε) :
    let t := min (ε / 20) (1 / 4)
    c ^ (5 * t) * P ^ t * (c * P / A) ^ (7 * t) * (c * P / B) ^ (7 * t) ≤
      (c * P * A * B) ^ ε := by
  let t := min (ε / 20) (1 / 4)
  have ht : 0 < t := (raw_dyadic_epsilon_budget hε).1
  have h19 : 19 * t ≤ ε := (raw_dyadic_epsilon_budget hε).2.2.2.1
  have h15 : 15 * t ≤ ε := (raw_dyadic_epsilon_budget hε).2.2.2.2.1
  have hc0 : 0 < c := by linarith
  have hP0 : 0 < P := by linarith
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hH : c * P / A ≤ c * P := by
    exact (div_le_iff₀ hA0).mpr (le_mul_of_one_le_right (by positivity) hA)
  have hK : c * P / B ≤ c * P := by
    exact (div_le_iff₀ hB0).mpr (le_mul_of_one_le_right (by positivity) hB)
  calc
    _ ≤ c ^ (5 * t) * P ^ t * (c * P) ^ (7 * t) * (c * P) ^ (7 * t) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hH (by linarith))
          (by positivity))
        (Real.rpow_le_rpow (by positivity) hK (by linarith)) (by positivity) (by positivity)
    _ = c ^ (19 * t) * P ^ (15 * t) := by
      simp only [Real.mul_rpow hc0.le hP0.le]
      calc
        _ = (c ^ (5 * t) * (c ^ (7 * t) * c ^ (7 * t))) *
            (P ^ t * (P ^ (7 * t) * P ^ (7 * t))) := by ring
        _ = _ := by
          rw [← Real.rpow_add hc0, ← Real.rpow_add hc0,
            ← Real.rpow_add hP0, ← Real.rpow_add hP0]
          have hec : 5 * t + (7 * t + 7 * t) = 19 * t := by ring
          have hep : t + (7 * t + 7 * t) = 15 * t := by ring
          rw [hec, hep]
    _ ≤ c ^ ε * P ^ ε := mul_le_mul
      (Real.rpow_le_rpow_of_exponent_le hc h19)
      (Real.rpow_le_rpow_of_exponent_le hP h15) (by positivity) (by positivity)
    _ = (c * P) ^ ε := (Real.mul_rpow hc0.le hP0.le).symm
    _ ≤ _ := by
      apply Real.rpow_le_rpow (by positivity) ?_ hε.le
      calc
        _ ≤ c * P * A := le_mul_of_one_le_right (by positivity) hA
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hB

/-- Conversion of the only half-integral power needed below. -/
theorem raw_dyadic_three_half_eq {x : ℝ} (hx : 0 < x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  calc
    _ = x ^ (1 + 1 / 2 : ℝ) := by congr 1 <;> norm_num
    _ = x ^ (1 : ℝ) * x ^ (1 / 2 : ℝ) := Real.rpow_add hx _ _
    _ = _ := by rw [Real.rpow_one, ← Real.sqrt_eq_rpow x]

/-- The essential-length values are exactly the five non-axis
monomials in the raw periodic estimate. -/
theorem raw_dyadic_essential_five_monomials_eq {c P A B : ℝ}
    (hc : 0 < c) (hP : 0 < P) (hA : 0 < A) (hB : 0 < B) :
    (c * P / A) / (Real.sqrt c * Real.sqrt P) +
      (Real.sqrt c * Real.sqrt (c * P / A) * (c * P / B) ^ 2 / P +
        Real.sqrt (c * P / A) * (c * P / B) / Real.sqrt P +
        (c * P / A) ^ 2 * (c * P / B) / P ^ (3 / 2 : ℝ) +
        (c * P / A) ^ 2 / (Real.sqrt c * P)) =
      Real.sqrt c * Real.sqrt P / A +
        (c ^ 3 * P ^ (3 / 2 : ℝ) / (Real.sqrt A * B ^ 2) +
          c ^ (3 / 2 : ℝ) * P / (Real.sqrt A * B) +
          c ^ 3 * P ^ (3 / 2 : ℝ) / (A ^ 2 * B) +
          c ^ (3 / 2 : ℝ) * P / A ^ 2) := by
  have hs : Real.sqrt (c * P / A) = Real.sqrt c * Real.sqrt P / Real.sqrt A := by
    rw [Real.sqrt_div (mul_nonneg hc.le hP.le), Real.sqrt_mul hc.le]
  simp only [hs, raw_dyadic_three_half_eq hP, raw_dyadic_three_half_eq hc]
  generalize hu : Real.sqrt c = u
  generalize hv : Real.sqrt P = v
  generalize hz : Real.sqrt A = z
  have hu2 : u ^ 2 = c := by simpa only [hu] using Real.sq_sqrt hc.le
  have hv2 : v ^ 2 = P := by simpa only [hv] using Real.sq_sqrt hP.le
  have hz2 : z ^ 2 = A := by simpa only [hz] using Real.sq_sqrt hA.le
  have hu0 : u ≠ 0 := by simpa only [hu] using (Real.sqrt_pos.mpr hc).ne'
  have hv0 : v ≠ 0 := by simpa only [hv] using (Real.sqrt_pos.mpr hP).ne'
  have hz0 : z ≠ 0 := by simpa only [hz] using (Real.sqrt_pos.mpr hA).ne'
  rw [← hu2, ← hv2, ← hz2]
  field_simp [hu0, hv0, hz0, hB.ne']
  <;> ring

/-- The actual four-sign blocks are absolutely summable at arbitrary
positive essential lengths, with one bound for all finite scale sets. -/
theorem rawPeriodicFourSignedDyadicBlock_essential_summation
    (hMS : DirichletMeanSquareInput) (c₀ : ℕ) (hc₀ : 0 < c₀)
    (divisorPower : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let t := min (ε / 20) (1 / 4)
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ P : ℝ, 1 ≤ P →
      ∀ (c c₁ : ℕ) [NeZero c], c = c₀ * c₁ → 0 < c₁ →
        c₀.Coprime c₁ → Squarefree c₁ →
      ∀ H₀ K₀ : ℝ, 0 < H₀ → 0 < K₀ →
      ∀ G : ZMod c → ZMod c → ℂ, (∀ x y, ‖G x y‖ ≤ 1) →
      ∀ R : Finset ℕ,
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ Squarefree r ∧ r.Coprime 6) →
        (∀ r ∈ R, r.Coprime c) →
      ∀ C_b : ℝ, 0 ≤ C_b → ∀ b : ℕ → ℂ,
        (∀ r ∈ R, ‖b r‖ ≤ C_b * (r.divisors.card : ℝ) ^ divisorPower) →
      Summable (fun p : ℕ × ℕ =>
        ‖rawPeriodicFourSignedDyadicBlock w ((c : ℝ) * P / H₀) ((c : ℝ) * P / K₀) p G R b‖) ∧
      (∀ s : Finset (ℕ × ℕ),
        (∑ p ∈ s,
          ‖rawPeriodicFourSignedDyadicBlock w ((c : ℝ) * P / H₀) ((c : ℝ) * P / K₀) p G R b‖) ≤
          C * C_b * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
            (c : ℝ) ^ (5 * t) * P ^ t * H₀ ^ (7 * t) * K₀ ^ (7 * t) *
            (H₀ / (Real.sqrt (c : ℝ) * Real.sqrt P) +
              (Real.sqrt (c : ℝ) * Real.sqrt H₀ * K₀ ^ 2 / P + Real.sqrt H₀ * K₀ / Real.sqrt P +
                H₀ ^ 2 * K₀ / P ^ (3 / 2 : ℝ) + H₀ ^ 2 / (Real.sqrt (c : ℝ) * P)))) ∧
      (∑' p : ℕ × ℕ,
        ‖rawPeriodicFourSignedDyadicBlock w ((c : ℝ) * P / H₀) ((c : ℝ) * P / K₀) p G R b‖) ≤
        C * C_b * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          (c : ℝ) ^ (5 * t) * P ^ t * H₀ ^ (7 * t) * K₀ ^ (7 * t) *
          (H₀ / (Real.sqrt (c : ℝ) * Real.sqrt P) +
            (Real.sqrt (c : ℝ) * Real.sqrt H₀ * K₀ ^ 2 / P + Real.sqrt H₀ * K₀ / Real.sqrt P +
              H₀ ^ 2 * K₀ / P ^ (3 / 2 : ℝ) + H₀ ^ 2 / (Real.sqrt (c : ℝ) * P))) := by
  let t : ℝ := min (ε / 20) (1 / 4)
  have ht : 0 < t := (raw_dyadic_epsilon_budget hε).1
  have hbudget : 3 + 14 * t ≤ 7 := (raw_dyadic_epsilon_budget hε).2.2.2.2.2
  obtain ⟨S, C_block, hC_block, hblock⟩ :=
    rawPeriodicOriginalDyadicBlock_epsilon_absorbed_bound hMS c₀ hc₀ divisorPower hε
  obtain ⟨C_env, hC_env, henv⟩ := raw_five_monomial_envelope_summation ht
  refine ⟨S, 4 * C_block * C_env, by positivity, ?_⟩
  intro w P hP c c₁ _ hc hc₁ hcop hsf H₀ K₀ hH₀ hK₀ G hG R hR hRc C_b hC_b b hb
  have hcpos : (0 : ℝ) < c := Nat.cast_pos.mpr (NeZero.pos c)
  have hPpos : 0 < P := by linarith
  have hsem : 0 ≤ (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w := apply_nonneg _ _
  let a : Fin 5 → ℝ := ![1, 1 / 2, 1 / 2, 2, 2]
  let e : Fin 5 → ℝ := ![0, 2, 1, 1, 0]
  let d : Fin 5 → ℝ := ![1 / (Real.sqrt (c : ℝ) * Real.sqrt P),
    Real.sqrt (c : ℝ) / P, 1 / Real.sqrt P, 1 / P ^ (3 / 2 : ℝ),
      1 / (Real.sqrt (c : ℝ) * P)]
  have ha (i : Fin 5) : 0 ≤ a i := by fin_cases i <;> norm_num [a]
  have he (i : Fin 5) : 0 ≤ e i := by fin_cases i <;> norm_num [e]
  have hd (i : Fin 5) : 0 ≤ d i := by fin_cases i <;> dsimp [d] <;> positivity
  have hJ (i : Fin 5) : a i + e i + 14 * t ≤ 7 := by
    fin_cases i <;> norm_num [a, e] <;> linarith
  let q : ℕ × ℕ → ℝ := fun p => ∑ i : Fin 5,
    d i * (RawDyadic.length p.1 ^ (a i + 6 * t) * RawDyadic.length p.2 ^ (e i + 6 * t) /
      (1 + RawDyadic.length p.1 / H₀ + RawDyadic.length p.2 / K₀) ^ 7)
  obtain ⟨hq, hqtotal⟩ := henv a e d ha he hd hJ H₀ K₀ hH₀ hK₀
  have hfive (H K : ℝ) : (∑ i : Fin 5, d i * H ^ (a i) * K ^ (e i)) =
      H / (Real.sqrt (c : ℝ) * Real.sqrt P) +
        (Real.sqrt (c : ℝ) * Real.sqrt H * K ^ 2 / P + Real.sqrt H * K / Real.sqrt P +
          H ^ 2 * K / P ^ (3 / 2 : ℝ) + H ^ 2 / (Real.sqrt (c : ℝ) * P)) := by
    simp [a, e, d, Fin.sum_univ_succ, Real.sqrt_eq_rpow] <;> ring
  have hweighted {H K : ℝ} (hH : 0 < H) (hK : 0 < K) (D : ℝ) :
      (H ^ (6 * t) * K ^ (6 * t)) * (∑ i : Fin 5, d i * H ^ (a i) * K ^ (e i)) / D ^ 7 =
        ∑ i : Fin 5, d i * (H ^ (a i + 6 * t) * K ^ (e i + 6 * t) / D ^ 7) := by
    rw [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.rpow_add hH, Real.rpow_add hK]
    ring
  let W : ℝ → ℝ → ℝ := fun H K =>
    (C_block * C_b * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
      (1 + H / H₀ + K / K₀) ^ 7) *
      ((c : ℝ) ^ (5 * t) * P ^ t * H ^ (6 * t) * K ^ (6 * t)) *
      (H / (Real.sqrt (c : ℝ) * Real.sqrt P) +
        (Real.sqrt (c : ℝ) * Real.sqrt H * K ^ 2 / P + Real.sqrt H * K / Real.sqrt P +
          H ^ 2 * K / P ^ (3 / 2 : ℝ) + H ^ 2 / (Real.sqrt (c : ℝ) * P)))
  let U : ℝ := 4 * C_block * C_b * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
    (c : ℝ) ^ (5 * t) * P ^ t
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hden (H K : ℝ) :
      1 + ((c : ℝ) * P / H₀) * H / ((c : ℝ) * P) +
        ((c : ℝ) * P / K₀) * K / ((c : ℝ) * P) = 1 + H / H₀ + K / K₀ := by
    field_simp [hcpos.ne', hPpos.ne', hH₀.ne', hK₀.ne']
    <;> ring
  have hlength (n : ℕ) : 1 / 2 ≤ RawDyadic.length n := by
    rw [← RawDyadic.length_zero]
    exact RawDyadic.length_mono (Nat.zero_le n)
  have hsign (p : ℕ × ℕ) (σH σK : ℤ)
      (hσH : σH = 1 ∨ σH = -1) (hσK : σK = 1 ∨ σK = -1) :
      ‖rawPeriodicOriginalDyadicBlock w ((c : ℝ) * P / H₀) ((c : ℝ) * P / K₀)
        (RawDyadic.length p.1) (RawDyadic.length p.2) G
        (rawSignedCompleteSupport (RawDyadic.length p.1) σH)
        (rawSignedCompleteSupport (RawDyadic.length p.2) σK) R b‖ ≤
        W (RawDyadic.length p.1) (RawDyadic.length p.2) := by
    have hh := hblock w ((c : ℝ) * P / H₀) ((c : ℝ) * P / K₀)
      (RawDyadic.length p.1) P (RawDyadic.length p.2)
      (by positivity) (by positivity) (hlength p.1) hP (hlength p.2)
      c c₁ hc hc₁ hcop hsf σH σK hσH hσK G hG R hR hRc C_b hC_b b hb
    simpa only [hden, W, t] using hh
  have hpoly (p : ℕ × ℕ) :
      4 * W (RawDyadic.length p.1) (RawDyadic.length p.2) = U * q p := by
    dsimp only [U, q]
    rw [← hweighted (RawDyadic.length_pos p.1) (RawDyadic.length_pos p.2)
      (1 + RawDyadic.length p.1 / H₀ + RawDyadic.length p.2 / K₀)]
    rw [hfive]
    dsimp only [W]
    ring
  have hpoint (p : ℕ × ℕ) :
      ‖rawPeriodicFourSignedDyadicBlock w ((c : ℝ) * P / H₀) ((c : ℝ) * P / K₀) p G R b‖ ≤
        U * q p := by
    let F : ℤ → ℤ → ℂ := fun σH σK =>
      rawPeriodicOriginalDyadicBlock w ((c : ℝ) * P / H₀) ((c : ℝ) * P / K₀)
        (RawDyadic.length p.1) (RawDyadic.length p.2) G
        (rawSignedCompleteSupport (RawDyadic.length p.1) σH)
        (rawSignedCompleteSupport (RawDyadic.length p.2) σK) R b
    calc
      _ = ‖F 1 1 + F (-1) 1 + F 1 (-1) + F (-1) (-1)‖ := rfl
      _ ≤ ‖F 1 1‖ + ‖F (-1) 1‖ + ‖F 1 (-1)‖ + ‖F (-1) (-1)‖ :=
        (norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      _ ≤ W (RawDyadic.length p.1) (RawDyadic.length p.2) +
          W (RawDyadic.length p.1) (RawDyadic.length p.2) +
          W (RawDyadic.length p.1) (RawDyadic.length p.2) +
          W (RawDyadic.length p.1) (RawDyadic.length p.2) :=
        add_le_add (add_le_add
          (add_le_add (hsign p 1 1 (Or.inl rfl) (Or.inl rfl))
            (hsign p (-1) 1 (Or.inr rfl) (Or.inl rfl)))
          (hsign p 1 (-1) (Or.inl rfl) (Or.inr rfl)))
          (hsign p (-1) (-1) (Or.inr rfl) (Or.inr rfl))
      _ = 4 * W (RawDyadic.length p.1) (RawDyadic.length p.2) := by ring
      _ = _ := hpoly p
  have hs : Summable (fun p : ℕ × ℕ =>
      ‖rawPeriodicFourSignedDyadicBlock w ((c : ℝ) * P / H₀) ((c : ℝ) * P / K₀) p G R b‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint (hq.mul_left U)
  have htotal : (∑' p : ℕ × ℕ,
      ‖rawPeriodicFourSignedDyadicBlock w ((c : ℝ) * P / H₀) ((c : ℝ) * P / K₀) p G R b‖) ≤
      (4 * C_block * C_env) * C_b * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
        (c : ℝ) ^ (5 * t) * P ^ t * H₀ ^ (7 * t) * K₀ ^ (7 * t) *
        (H₀ / (Real.sqrt (c : ℝ) * Real.sqrt P) +
          (Real.sqrt (c : ℝ) * Real.sqrt H₀ * K₀ ^ 2 / P + Real.sqrt H₀ * K₀ / Real.sqrt P +
            H₀ ^ 2 * K₀ / P ^ (3 / 2 : ℝ) + H₀ ^ 2 / (Real.sqrt (c : ℝ) * P))) := by
    calc
      _ ≤ ∑' p : ℕ × ℕ, U * q p := hs.tsum_le_tsum hpoint (hq.mul_left U)
      _ = U * ∑' p : ℕ × ℕ, q p := tsum_mul_left
      _ ≤ U * (C_env * H₀ ^ (7 * t) * K₀ ^ (7 * t) *
          (∑ i : Fin 5, d i * H₀ ^ (a i) * K₀ ^ (e i))) :=
        mul_le_mul_of_nonneg_left hqtotal hU
      _ = _ := by rw [hfive]; dsimp only [U]; ring
  exact ⟨hs, fun s => (hs.sum_le_tsum s (fun p _ => norm_nonneg _)).trans htotal, htotal⟩

/-- The full actual four-sign dyadic norm sum satisfies the five
non-axis terms of the raw periodic bound. The only estimate input is
the classical Dirichlet mean square used in the original-block theorem. -/
theorem rawPeriodicFourSignedDyadicBlock_summation_bound
    (hMS : DirichletMeanSquareInput) (c₀ : ℕ) (hc₀ : 0 < c₀)
    (divisorPower : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ A B P : ℝ, 1 ≤ A → 1 ≤ B → 1 ≤ P →
      ∀ (c c₁ : ℕ) [NeZero c], c = c₀ * c₁ → 0 < c₁ →
        c₀.Coprime c₁ → Squarefree c₁ →
      ∀ G : ZMod c → ZMod c → ℂ, (∀ x y, ‖G x y‖ ≤ 1) →
      ∀ R : Finset ℕ,
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ Squarefree r ∧ r.Coprime 6) →
        (∀ r ∈ R, r.Coprime c) →
      ∀ C_b : ℝ, 0 ≤ C_b → ∀ b : ℕ → ℂ,
        (∀ r ∈ R, ‖b r‖ ≤ C_b * (r.divisors.card : ℝ) ^ divisorPower) →
      Summable (fun p : ℕ × ℕ => ‖rawPeriodicFourSignedDyadicBlock w A B p G R b‖) ∧
      (∀ s : Finset (ℕ × ℕ),
        (∑ p ∈ s, ‖rawPeriodicFourSignedDyadicBlock w A B p G R b‖) ≤
          C * C_b * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
            ((c : ℝ) * P * A * B) ^ ε *
            (Real.sqrt (c : ℝ) * Real.sqrt P / A +
              ((c : ℝ) ^ 3 * P ^ (3 / 2 : ℝ) / (Real.sqrt A * B ^ 2) +
                (c : ℝ) ^ (3 / 2 : ℝ) * P / (Real.sqrt A * B) +
                (c : ℝ) ^ 3 * P ^ (3 / 2 : ℝ) / (A ^ 2 * B) +
                (c : ℝ) ^ (3 / 2 : ℝ) * P / A ^ 2))) ∧
      (∑' p : ℕ × ℕ, ‖rawPeriodicFourSignedDyadicBlock w A B p G R b‖) ≤
        C * C_b * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          ((c : ℝ) * P * A * B) ^ ε *
          (Real.sqrt (c : ℝ) * Real.sqrt P / A +
            ((c : ℝ) ^ 3 * P ^ (3 / 2 : ℝ) / (Real.sqrt A * B ^ 2) +
              (c : ℝ) ^ (3 / 2 : ℝ) * P / (Real.sqrt A * B) +
              (c : ℝ) ^ 3 * P ^ (3 / 2 : ℝ) / (A ^ 2 * B) +
              (c : ℝ) ^ (3 / 2 : ℝ) * P / A ^ 2)) := by
  let t : ℝ := min (ε / 20) (1 / 4)
  obtain ⟨S, C, hC, hsum⟩ :=
    rawPeriodicFourSignedDyadicBlock_essential_summation hMS c₀ hc₀ divisorPower hε
  refine ⟨S, C, hC, ?_⟩
  intro w A B P hA hB hP c c₁ _ hc hc₁ hcop hsf G hG R hR hRc C_b hC_b b hb
  have hcpos : (0 : ℝ) < c := Nat.cast_pos.mpr (NeZero.pos c)
  have hcR : 1 ≤ (c : ℝ) := Nat.cast_le.mpr (show 1 ≤ c from NeZero.pos c)
  have hApos : 0 < A := by linarith
  have hBpos : 0 < B := by linarith
  have hPpos : 0 < P := by linarith
  have hsem : 0 ≤ (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w := apply_nonneg _ _
  let H₀ : ℝ := (c : ℝ) * P / A
  let K₀ : ℝ := (c : ℝ) * P / B
  have hH₀ : 0 < H₀ := by dsimp only [H₀]; positivity
  have hK₀ : 0 < K₀ := by dsimp only [K₀]; positivity
  have hAback : (c : ℝ) * P / H₀ = A := by
    dsimp only [H₀]
    field_simp [hcpos.ne', hPpos.ne', hApos.ne']
    <;> ring
  have hBback : (c : ℝ) * P / K₀ = B := by
    dsimp only [K₀]
    field_simp [hcpos.ne', hPpos.ne', hBpos.ne']
    <;> ring
  obtain ⟨hs, hfinite, hinfinite⟩ :=
    hsum w P hP c c₁ hc hc₁ hcop hsf H₀ K₀ hH₀ hK₀ G hG R hR hRc C_b hC_b b hb
  rw [hAback, hBback] at hs hfinite hinfinite
  let F : ℝ := Real.sqrt (c : ℝ) * Real.sqrt P / A +
    ((c : ℝ) ^ 3 * P ^ (3 / 2 : ℝ) / (Real.sqrt A * B ^ 2) +
      (c : ℝ) ^ (3 / 2 : ℝ) * P / (Real.sqrt A * B) +
      (c : ℝ) ^ 3 * P ^ (3 / 2 : ℝ) / (A ^ 2 * B) +
      (c : ℝ) ^ (3 / 2 : ℝ) * P / A ^ 2)
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hfive : H₀ / (Real.sqrt (c : ℝ) * Real.sqrt P) +
      (Real.sqrt (c : ℝ) * Real.sqrt H₀ * K₀ ^ 2 / P + Real.sqrt H₀ * K₀ / Real.sqrt P +
        H₀ ^ 2 * K₀ / P ^ (3 / 2 : ℝ) + H₀ ^ 2 / (Real.sqrt (c : ℝ) * P)) = F := by
    exact raw_dyadic_essential_five_monomials_eq hcpos hPpos hApos hBpos
  have hpower : (c : ℝ) ^ (5 * t) * P ^ t * H₀ ^ (7 * t) * K₀ ^ (7 * t) ≤
      ((c : ℝ) * P * A * B) ^ ε :=
    raw_dyadic_essential_small_power_le hcR hP hA hB hε
  have hfinal :
      C * C_b * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
        (c : ℝ) ^ (5 * t) * P ^ t * H₀ ^ (7 * t) * K₀ ^ (7 * t) *
        (H₀ / (Real.sqrt (c : ℝ) * Real.sqrt P) +
          (Real.sqrt (c : ℝ) * Real.sqrt H₀ * K₀ ^ 2 / P + Real.sqrt H₀ * K₀ / Real.sqrt P +
            H₀ ^ 2 * K₀ / P ^ (3 / 2 : ℝ) + H₀ ^ 2 / (Real.sqrt (c : ℝ) * P))) ≤
        C * C_b * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          ((c : ℝ) * P * A * B) ^ ε * F := by
    rw [hfive]
    calc
      _ = (C * C_b * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w) *
          ((c : ℝ) ^ (5 * t) * P ^ t * H₀ ^ (7 * t) * K₀ ^ (7 * t)) * F := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpower (by positivity)) hF
  exact ⟨hs, fun s => (hfinite s).trans hfinal, hinfinite.trans hfinal⟩

#print axioms raw_five_monomial_envelope_summation
#print axioms raw_dyadic_essential_small_power_le
#print axioms raw_dyadic_three_half_eq
#print axioms raw_dyadic_essential_five_monomials_eq
#print axioms rawPeriodicFourSignedDyadicBlock_essential_summation
#print axioms rawPeriodicFourSignedDyadicBlock_summation_bound

end EllipticFirstMoment
