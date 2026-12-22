import EllipticFirstMoment.RawCubicCharacterBranch
import EllipticFirstMoment.RawPeriodicCharacterBranch
import Mathlib.NumberTheory.DirichletCharacter.Bounds

set_option autoImplicit false

/-!
# The finite character expansion in the original signed frequencies

All branch parameters are computed from c,h,k,r. The two exact
reconstructions h=d₀u and u=ez give h=d₀ez. The positive additive
phase has conjugate character values at d₀³/d and e, and a direct
character value at r. The variable z retains both moduli q and m.

The matching L1 bound retains the Gauss weight ||τ(χ)||/φ(q) and
sqrt(gcd(c,|k|)). No oscillatory integral, large-sieve estimate, contour
shift, or raw moment bound is assumed or proved in this module.

Development source outside batch 008; awaiting successful compilation.
-/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped BigOperators

/-- The actual coefficient when the variable characters are
(χ̄(z)^3 ξ(z)) (χ(r) ψ(r)). Inverse periodic character indices are
required for this positive-character convention. -/
noncomputable def rawOriginalCharacterCoeff {c q m : ℕ}
    [NeZero c] [NeZero q] [NeZero m]
    (G : ZMod c → ZMod c → ℂ) (d0 e a : ℕ) (k : ℤ)
    (χ : DirichletCharacter ℂ q) (ξ : DirichletCharacter ℂ m)
    (ψ : DirichletCharacter ℂ c) : ℂ :=
  (q.totient : ℂ)⁻¹ * gaussSum χ ZMod.stdAddChar *
    star (χ (a : ZMod q)) * (star (χ (e : ZMod q))) ^ 3 *
    unitFourierCoeff (signedSampledPeriodicFourier (m := m) G (d0 * e) k)
      (ξ⁻¹, ψ⁻¹)

/-- The fixed character factors never increase the Gauss weight.
This bound does not require unit assumptions on a or e. -/
theorem raw_original_character_factor_norm_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (a e : ℕ) :
    ‖(q.totient : ℂ)⁻¹ * gaussSum χ ZMod.stdAddChar *
      star (χ (a : ZMod q)) * (star (χ (e : ZMod q))) ^ 3‖ ≤
      ‖gaussSum χ ZMod.stdAddChar‖ / (q.totient : ℝ) := by
  have hbase : 0 ≤ (q.totient : ℝ)⁻¹ * ‖gaussSum χ ZMod.stdAddChar‖ :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (norm_nonneg _)
  have he : ‖χ (e : ZMod q)‖ ^ 3 ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (χ.norm_le_one _)
  simp only [norm_mul, norm_inv, Complex.norm_natCast, norm_star, norm_pow]
  calc
    _ ≤ (q.totient : ℝ)⁻¹ * ‖gaussSum χ ZMod.stdAddChar‖ * 1 * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (χ.norm_le_one _) hbase) he
        (pow_nonneg (norm_nonneg _) _) (mul_nonneg hbase zero_le_one)
    _ = _ := by
      simp only [mul_one, div_eq_mul_inv]
      exact mul_comm _ _

/-- For each χ, the original periodic L1 bound is multiplied by exactly
the available Gauss weight, with no replacement of gcd(c,|k|). -/
theorem rawOriginalCharacterCoeff_l1_le {c q m : ℕ}
    [NeZero c] [NeZero q] [NeZero m]
    (G : ZMod c → ZMod c → ℂ) (hG : ∀ x y, ‖G x y‖ ≤ 1)
    (d0 e a : ℕ) (k : ℤ)
    (he : e ∣ c / c.gcd d0) (hm : m = (c / c.gcd d0) / e)
    (χ : DirichletCharacter ℂ q) :
    (∑ ξ : DirichletCharacter ℂ m, ∑ ψ : DirichletCharacter ℂ c,
      ‖rawOriginalCharacterCoeff G d0 e a k χ ξ ψ‖) ≤
      (‖gaussSum χ ZMod.stdAddChar‖ / (q.totient : ℝ)) *
        Real.sqrt (c.gcd k.natAbs) := by
  let B : ℂ := (q.totient : ℂ)⁻¹ * gaussSum χ ZMod.stdAddChar *
    star (χ (a : ZMod q)) * (star (χ (e : ZMod q))) ^ 3
  have hp : (∑ ξ : DirichletCharacter ℂ m, ∑ ψ : DirichletCharacter ℂ c,
      ‖unitFourierCoeff (signedSampledPeriodicFourier (m := m) G (d0 * e) k)
        (ξ⁻¹, ψ⁻¹)‖) ≤ Real.sqrt (c.gcd k.natAbs) := by
    have hb := signed_periodic_character_coeff_l1_le (q := c) (m := m)
      G hG d0 e k he hm
    have hi := (unitFourierCoeff_inverse_l1
      (signedSampledPeriodicFourier (m := m) G (d0 * e) k)).trans_le hb
    simpa only [Fintype.sum_prod_type, Prod.inv_mk] using hi
  calc
    _ = ‖B‖ * (∑ ξ : DirichletCharacter ℂ m, ∑ ψ : DirichletCharacter ℂ c,
        ‖unitFourierCoeff (signedSampledPeriodicFourier (m := m) G (d0 * e) k)
          (ξ⁻¹, ψ⁻¹)‖) := by
      simp only [rawOriginalCharacterCoeff, B, norm_mul, Finset.mul_sum]
    _ ≤ ‖B‖ * Real.sqrt (c.gcd k.natAbs) :=
      mul_le_mul_of_nonneg_left hp (norm_nonneg B)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (raw_original_character_factor_norm_le χ a e) (Real.sqrt_nonneg _)

/-- The total coefficient L1 cost, before any estimate for the sum of
Gauss weights is introduced. -/
theorem rawOriginalCharacterCoeff_total_l1_le {c q m : ℕ}
    [NeZero c] [NeZero q] [NeZero m]
    (G : ZMod c → ZMod c → ℂ) (hG : ∀ x y, ‖G x y‖ ≤ 1)
    (d0 e a : ℕ) (k : ℤ)
    (he : e ∣ c / c.gcd d0) (hm : m = (c / c.gcd d0) / e) :
    (∑ χ : DirichletCharacter ℂ q,
      ∑ ξ : DirichletCharacter ℂ m, ∑ ψ : DirichletCharacter ℂ c,
        ‖rawOriginalCharacterCoeff G d0 e a k χ ξ ψ‖) ≤
      ((∑ χ : DirichletCharacter ℂ q, ‖gaussSum χ ZMod.stdAddChar‖) /
        (q.totient : ℝ)) * Real.sqrt (c.gcd k.natAbs) := by
  calc
    _ ≤ ∑ χ : DirichletCharacter ℂ q,
        (‖gaussSum χ ZMod.stdAddChar‖ / (q.totient : ℝ)) *
          Real.sqrt (c.gcd k.natAbs) :=
      Finset.sum_le_sum (fun χ _ => rawOriginalCharacterCoeff_l1_le G hG d0 e a k he hm χ)
    _ = _ := by
      simp only [div_eq_mul_inv, Finset.sum_mul, mul_assoc]

/-- The actual original-frequency finite expansion and its coefficient
bounds. Every quotient is computed here; no periodicity, unit, or
reconstruction hypothesis is supplied by the caller. -/
theorem raw_original_character_expansion {c : ℕ} [NeZero c]
    (G : ZMod c → ZMod c → ℂ) (hG : ∀ x y, ‖G x y‖ ≤ 1)
    (h k r : ℤ) (hk : k ≠ 0)
    (hr : r.natAbs.Coprime (c * k.natAbs ^ 2)) :
    let Q := c * k.natAbs ^ 2
    let d := Int.gcd (h ^ 3) (Q : ℤ)
    let q := Q / d
    let d0 := cubeDivisorRoot d
    let u := h / (d0 : ℤ)
    let p := c / c.gcd d0
    let e := Int.gcd u (p : ℤ)
    let m := p / e
    let z := u / (e : ℤ)
    letI : NeZero Q :=
      ⟨(mul_pos (NeZero.pos c) (pow_pos (Int.natAbs_pos.mpr hk) 2)).ne'⟩
    letI : NeZero q :=
      ⟨(raw_cubic_gcd_quotient_pos
        (mul_pos (NeZero.pos c) (pow_pos (Int.natAbs_pos.mpr hk) 2)) h).ne'⟩
    letI : NeZero m :=
      ⟨(raw_periodic_gcd_parameters p (raw_periodic_reduced_period_pos c d0) u).2.2.1.ne'⟩
    h = (d0 : ℤ) * (e : ℤ) * z ∧
    ZMod.stdAddChar ((h : ZMod Q) ^ 3 * (r : ZMod Q)⁻¹) *
        normalizedPeriodicFourier G
          ((h : ZMod c) * (r : ZMod c)⁻¹) ((k : ZMod c) * (r : ZMod c)⁻¹) =
      (∑ χ : DirichletCharacter ℂ q,
        ∑ ξ : DirichletCharacter ℂ m, ∑ ψ : DirichletCharacter ℂ c,
          rawOriginalCharacterCoeff G d0 e (d0 ^ 3 / d) k χ ξ ψ *
            ((star (χ (z : ZMod q))) ^ 3 * ξ (z : ZMod m)) *
            (χ (r : ZMod q) * ψ (r : ZMod c))) ∧
    (∀ χ : DirichletCharacter ℂ q,
      (∑ ξ : DirichletCharacter ℂ m, ∑ ψ : DirichletCharacter ℂ c,
        ‖rawOriginalCharacterCoeff G d0 e (d0 ^ 3 / d) k χ ξ ψ‖) ≤
        (‖gaussSum χ ZMod.stdAddChar‖ / (q.totient : ℝ)) *
          Real.sqrt (c.gcd k.natAbs)) ∧
    (∑ χ : DirichletCharacter ℂ q,
      ∑ ξ : DirichletCharacter ℂ m, ∑ ψ : DirichletCharacter ℂ c,
        ‖rawOriginalCharacterCoeff G d0 e (d0 ^ 3 / d) k χ ξ ψ‖) ≤
      ((∑ χ : DirichletCharacter ℂ q, ‖gaussSum χ ZMod.stdAddChar‖) /
        (q.totient : ℝ)) * Real.sqrt (c.gcd k.natAbs) := by
  dsimp only
  let Q := c * k.natAbs ^ 2
  let d := Int.gcd (h ^ 3) (Q : ℤ)
  let q := Q / d
  let d0 := cubeDivisorRoot d
  let u := h / (d0 : ℤ)
  let p := c / c.gcd d0
  let e := Int.gcd u (p : ℤ)
  let m := p / e
  let z := u / (e : ℤ)
  have hQ : 0 < Q := mul_pos (NeZero.pos c) (pow_pos (Int.natAbs_pos.mpr hk) 2)
  letI : NeZero Q := ⟨hQ.ne'⟩
  letI : NeZero q := ⟨(raw_cubic_gcd_quotient_pos hQ h).ne'⟩
  have hd : 0 < d := by
    simpa only [d, Int.gcd_def, Int.natAbs_natCast] using
      Nat.gcd_pos_of_pos_right (h ^ 3).natAbs hQ
  have hdQ : d ∣ Q := by
    simpa only [d, Int.gcd_def, Int.natAbs_natCast] using
      Nat.gcd_dvd_right (h ^ 3).natAbs Q
  have hh : (d0 : ℤ) * u = h :=
    raw_int_gcd_branch_reconstruct (Q := Q) (d := d) hd h rfl
  obtain ⟨hepos, he, hmpos, hu, hz⟩ :=
    raw_periodic_gcd_parameters p (raw_periodic_reduced_period_pos c d0) u
  letI : NeZero m := ⟨hmpos.ne'⟩
  have hhz : (d0 : ℤ) * (e : ℤ) * z = h := by
    rw [mul_assoc, hu]
    exact hh
  have hrC : r.natAbs.Coprime c :=
    hr.of_dvd_right (Nat.dvd_mul_right c (k.natAbs ^ 2))
  have hcubic :
      ZMod.stdAddChar ((h : ZMod Q) ^ 3 * (r : ZMod Q)⁻¹) =
        (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
          gaussSum χ ZMod.stdAddChar * star (χ ((d0 ^ 3 / d : ℕ) : ZMod q)) *
            (star (χ (u : ZMod q))) ^ 3 * χ (r : ZMod q) :=
    raw_cubic_character_expansion (Q := Q) (d := d) hd hdQ h r rfl hr
  have hperiodic : normalizedPeriodicFourier G
        (((d0 : ZMod c) * (u : ZMod c)) * (r : ZMod c)⁻¹)
        ((k : ZMod c) * (r : ZMod c)⁻¹) =
      ∑ ξ : DirichletCharacter ℂ m, ∑ ψ : DirichletCharacter ℂ c,
        unitFourierCoeff (signedSampledPeriodicFourier (m := m) G (d0 * e) k)
          (ξ⁻¹, ψ⁻¹) * ξ (z : ZMod m) * ψ (r : ZMod c) :=
    raw_periodic_character_expansion G d0 u k r hrC
  have hhcast : (d0 : ZMod c) * (u : ZMod c) = (h : ZMod c) := by
    simpa only [Int.cast_mul, Int.cast_natCast] using
      congrArg (fun t : ℤ => (t : ZMod c)) hh
  rw [hhcast] at hperiodic
  have hchar (χ : DirichletCharacter ℂ q) :
      (star (χ (u : ZMod q))) ^ 3 =
        (star (χ (e : ZMod q))) ^ 3 * (star (χ (z : ZMod q))) ^ 3 := by
    have ht := congrArg (fun t : ℤ => (star (χ (t : ZMod q))) ^ 3) hu
    simp only [Int.cast_mul, Int.cast_natCast, map_mul, star_mul, mul_pow] at ht
    exact ht.symm.trans (mul_comm _ _)
  refine ⟨hhz.symm, ?_, ?_, ?_⟩
  · rw [hcubic, hperiodic]
    simp only [Finset.sum_mul, Finset.mul_sum]
    conv_lhs =>
      arg 2
      ext ξ
      rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro χ hχ
    apply Finset.sum_congr rfl
    intro ξ hξ
    apply Finset.sum_congr rfl
    intro ψ hψ
    rw [hchar χ]
    simp only [rawOriginalCharacterCoeff]
    ring
  · intro χ
    exact rawOriginalCharacterCoeff_l1_le G hG d0 e (d0 ^ 3 / d) k he rfl χ
  · exact rawOriginalCharacterCoeff_total_l1_le G hG d0 e (d0 ^ 3 / d) k he rfl

#print axioms rawOriginalCharacterCoeff
#print axioms raw_original_character_factor_norm_le
#print axioms rawOriginalCharacterCoeff_l1_le
#print axioms rawOriginalCharacterCoeff_total_l1_le
#print axioms raw_original_character_expansion

end EllipticFirstMoment
