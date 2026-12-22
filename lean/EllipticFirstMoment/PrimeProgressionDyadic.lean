import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

set_option autoImplicit false

/-! # Actual primes congruent to one modulo twenty-four in a dyadic interval

The sole upstream input is the fixed-modulus PNT in the normalized form
`pi_24(x) * log(x) / x -> 1/8`. No dyadic counting bound is assumed.

Source: H. L. Montgomery, Topics in Multiplicative Number Theory, LNM 227
(1971), Chapter 15, Theorem 15.1, p. 134, (15.4), with the definitions
(15.1)-(15.2) on p. 133. Its Bombieri--Vinogradov estimate gives the
fixed-modulus PNT for modulus 24; removing prime powers and partial
summation give the pi-form used here. That upstream conversion is not
formalized in this file. The exact archived pages were checked in
UPSTREAM_PRIMES_FAMILY_ZH.md. Neither RH nor a varying-modulus PNT is used.

The actual finite residue-class prime sets, the passage from the limit
to (D,2D], and the threshold after D=Y^delta are proved below.
Development draft awaiting coordinated compilation.
-/

namespace EllipticFirstMoment

open Filter Set
open scoped Topology Classical

noncomputable def primesOneModTwentyFourUpTo (x : ℝ) : Finset ℕ :=
  (Finset.range (⌊x⌋₊ + 1)).filter (fun p => p.Prime ∧ p % 24 = 1)

noncomputable def primeCountOneModTwentyFour (x : ℝ) : ℕ :=
  (primesOneModTwentyFourUpTo x).card

noncomputable def primesOneModTwentyFourDyadic (D : ℝ) : Finset ℕ :=
  (primesOneModTwentyFourUpTo (2 * D)).filter (fun p => D < (p : ℝ))

/-- The normalized fixed-modulus PNT. This is an explicit literature
input, not a theorem of this project and not the desired dyadic bound. -/
def FixedModTwentyFourPNTInput : Prop :=
  Tendsto (fun x : ℝ => (primeCountOneModTwentyFour x : ℝ) * Real.log x / x)
    atTop (𝓝 (1 / 8 : ℝ))

theorem mem_primesOneModTwentyFourUpTo {x : ℝ} (hx : 0 ≤ x) (p : ℕ) :
    p ∈ primesOneModTwentyFourUpTo x ↔
      p.Prime ∧ p % 24 = 1 ∧ (p : ℝ) ≤ x := by
  simp only [primesOneModTwentyFourUpTo, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff, Nat.le_floor_iff hx]
  tauto

theorem mem_primesOneModTwentyFourDyadic {D : ℝ} (hD : 0 ≤ D) (p : ℕ) :
    p ∈ primesOneModTwentyFourDyadic D ↔
      p.Prime ∧ p % 24 = 1 ∧ D < (p : ℝ) ∧ (p : ℝ) ≤ 2 * D := by
  rw [primesOneModTwentyFourDyadic, Finset.mem_filter,
    mem_primesOneModTwentyFourUpTo (by positivity)]
  tauto

theorem primeCountOneModTwentyFour_dyadic_add {D : ℝ} (hD : 0 ≤ D) :
    primeCountOneModTwentyFour D + (primesOneModTwentyFourDyadic D).card =
      primeCountOneModTwentyFour (2 * D) := by
  have he : (primesOneModTwentyFourUpTo (2 * D)).filter
      (fun p : ℕ => (p : ℝ) ≤ D) = primesOneModTwentyFourUpTo D := by
    ext p
    rw [Finset.mem_filter, mem_primesOneModTwentyFourUpTo (by positivity),
      mem_primesOneModTwentyFourUpTo hD]
    constructor
    · rintro ⟨⟨hp, hclass, hp2D⟩, hpD⟩
      exact ⟨hp, hclass, hpD⟩
    · rintro ⟨hp, hclass, hpD⟩
      exact ⟨⟨hp, hclass, hpD.trans (by linarith)⟩, hpD⟩
  have hcard := Finset.card_filter_add_card_filter_not
    (s := primesOneModTwentyFourUpTo (2 * D)) (fun p : ℕ => (p : ℝ) ≤ D)
  rw [he] at hcard
  simpa only [primeCountOneModTwentyFour, primesOneModTwentyFourDyadic, not_le]
    using hcard

theorem log_two_mul_le_five_quarters {D : ℝ} (hD : 16 ≤ D) :
    Real.log (2 * D) ≤ (5 / 4 : ℝ) * Real.log D := by
  have hDpos : 0 < D := by linarith
  have hpow : (2 : ℝ) ^ (4 : ℕ) ≤ D := by
    simpa only [show (2 : ℝ) ^ (4 : ℕ) = 16 by norm_num] using hD
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ (4 : ℕ)) hpow
  rw [Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  rw [Real.log_mul (by norm_num) hDpos.ne']
  linarith

/-- The PNT supplies both bounds for the same genuine counting function.
The constant threshold is chosen before any dyadic scale. -/
theorem primeCountOneModTwentyFour_eventual_sandwich
    (hPNT : FixedModTwentyFourPNTInput) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      (7 / 64 : ℝ) ≤ (primeCountOneModTwentyFour x : ℝ) * Real.log x / x ∧
        (primeCountOneModTwentyFour x : ℝ) * Real.log x / x ≤ 9 / 64 := by
  have he : ∀ᶠ x : ℝ in atTop,
      (primeCountOneModTwentyFour x : ℝ) * Real.log x / x ∈
        Ioo (7 / 64 : ℝ) (9 / 64 : ℝ) :=
    hPNT.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp he
  exact ⟨x₀, fun x hx => ⟨(hx₀ x hx).1.le, (hx₀ x hx).2.le⟩⟩

/-- A numerical absolute constant follows from the normalized PNT.
The count is exactly that of primes p with D<p<=2D and p=1 mod 24. -/
theorem primesOneModTwentyFourDyadic_card_lower
    (hPNT : FixedModTwentyFourPNTInput) :
    ∃ D₀ : ℝ, 16 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
      (1 / 32 : ℝ) * D / Real.log D ≤ (primesOneModTwentyFourDyadic D).card := by
  obtain ⟨x₀, hx₀⟩ := primeCountOneModTwentyFour_eventual_sandwich hPNT
  refine ⟨max 16 x₀, le_max_left _ _, ?_⟩
  intro D hD₀
  have hD : 16 ≤ D := (le_max_left _ _).trans hD₀
  have hDpos : 0 < D := by linarith
  have hxD : x₀ ≤ D := (le_max_right _ _).trans hD₀
  have hx2D : x₀ ≤ 2 * D := hxD.trans (by linarith)
  have hlower := (le_div_iff₀ (show 0 < 2 * D by positivity)).mp (hx₀ (2 * D) hx2D).1
  have hupper := (div_le_iff₀ hDpos).mp (hx₀ D hxD).2
  have hlogscale := mul_le_mul_of_nonneg_left (log_two_mul_le_five_quarters hD)
    (Nat.cast_nonneg (primeCountOneModTwentyFour (2 * D)))
  have hcount : (primeCountOneModTwentyFour D : ℝ) +
      (primesOneModTwentyFourDyadic D).card = primeCountOneModTwentyFour (2 * D) := by
    exact_mod_cast primeCountOneModTwentyFour_dyadic_add hDpos.le
  have hlogpos : 0 < Real.log D := Real.log_pos (by linarith)
  apply (div_le_iff₀ hlogpos).mpr
  rw [← hcount] at hlogscale hlower
  nlinarith

theorem primesOneModTwentyFourDyadic_card_lower_exists
    (hPNT : FixedModTwentyFourPNTInput) :
    ∃ c D₀ : ℝ, 0 < c ∧ 2 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
      c * D / Real.log D ≤ (primesOneModTwentyFourDyadic D).card := by
  obtain ⟨D₀, hD₀, hbound⟩ := primesOneModTwentyFourDyadic_card_lower hPNT
  exact ⟨1 / 32, D₀, by norm_num, by linarith, hbound⟩

/-- D₀ is independent of delta. The starting value of Y is allowed to
depend on the fixed positive delta through max(2,D₀^(1/delta)). -/
theorem primesOneModTwentyFourDyadic_rpow_threshold
    (hPNT : FixedModTwentyFourPNTInput) :
    ∃ D₀ : ℝ, 16 ≤ D₀ ∧ ∀ δ : ℝ, 0 < δ → ∀ Y : ℝ,
      max 2 (D₀ ^ (1 / δ)) ≤ Y →
      (1 / 32 : ℝ) * Y ^ δ / (δ * Real.log Y) ≤
        (primesOneModTwentyFourDyadic (Y ^ δ)).card := by
  obtain ⟨D₀, hD₀, hbound⟩ := primesOneModTwentyFourDyadic_card_lower hPNT
  refine ⟨D₀, hD₀, ?_⟩
  intro δ hδ Y hY
  have hD₀pos : 0 < D₀ := by linarith
  have hYtwo : 2 ≤ Y := (le_max_left _ _).trans hY
  have hYpos : 0 < Y := by linarith
  have hpow : (D₀ ^ (1 / δ)) ^ δ ≤ Y ^ δ :=
    Real.rpow_le_rpow (Real.rpow_nonneg hD₀pos.le _) ((le_max_right _ _).trans hY) hδ.le
  have hexp : (1 / δ) * δ = 1 := by field_simp [hδ.ne']
  rw [← Real.rpow_mul hD₀pos.le, hexp, Real.rpow_one] at hpow
  simpa only [Real.log_rpow hYpos δ] using hbound (Y ^ δ) hpow

#print axioms FixedModTwentyFourPNTInput
#print axioms mem_primesOneModTwentyFourUpTo
#print axioms mem_primesOneModTwentyFourDyadic
#print axioms primeCountOneModTwentyFour_dyadic_add
#print axioms log_two_mul_le_five_quarters
#print axioms primeCountOneModTwentyFour_eventual_sandwich
#print axioms primesOneModTwentyFourDyadic_card_lower
#print axioms primesOneModTwentyFourDyadic_card_lower_exists
#print axioms primesOneModTwentyFourDyadic_rpow_threshold

end EllipticFirstMoment
