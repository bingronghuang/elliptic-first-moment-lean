import EllipticFirstMoment.SmallPrimeSearch
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# From actual p-adic translations to the finite p^7 search

The coordinate-change divisibility conditions are interpreted in ℤ_[p].
The standard reduction ring homomorphisms, and not an assumed periodicity
result, produce the finite integer candidate. Conversely every integer
candidate gives a p-adic candidate.
-/

namespace EllipticFirstMoment.SmallPrime

variable {p : ℕ} [Fact p.Prime]

noncomputable def padicNumerator (a b : ℤ) (u : Fin 3 → ℤ_[p]) : Fin 5 → ℤ_[p] :=
  ![2 * u 1, 3 * u 0 - u 1 ^ 2, 2 * u 2,
    3 * u 0 ^ 2 + a - 2 * u 1 * u 2, u 0 ^ 3 + a * u 0 + b - u 2 ^ 2]

def PadicAdmissible (a b : ℤ) (u : Fin 3 → ℤ_[p]) : Prop :=
  ∀ i, (p : ℤ_[p]) ^ denominatorExponent i ∣ padicNumerator a b u i

noncomputable def padicCandidate (u : Fin 3 → ℤ_[p]) : Candidate p :=
  fun i => ⟨(PadicInt.toZModPow 7 (u i)).val, ZMod.val_lt _⟩

theorem padicCandidate_congr (u : Fin 3 → ℤ_[p]) {k : ℕ} (hk : k ≤ 7) (i : Fin 3) :
    PadicInt.toZModPow k (u i) = ((padicCandidate u i).val : ZMod (p ^ k)) := by
  simpa only [padicCandidate, ZMod.cast_eq_val] using
    (PadicInt.cast_toZModPow k 7 hk (u i)).symm

theorem padicNumerator_mod_candidate (a b : ℤ) (u : Fin 3 → ℤ_[p])
    {k : ℕ} (hk : k ≤ 7) (i : Fin 5) :
    PadicInt.toZModPow k (padicNumerator a b u i) =
      (divisionNumerator a b (candidateTranslation (padicCandidate u)) i : ZMod (p ^ k)) := by
  fin_cases i <;>
    simp [padicNumerator, divisionNumerator, candidateTranslation,
      padicCandidate_congr u hk, map_ofNat]

theorem toZModPow_zero_of_dvd {k : ℕ} {x : ℤ_[p]} (hx : (p : ℤ_[p]) ^ k ∣ x) :
    PadicInt.toZModPow k x = 0 := by
  obtain ⟨y, rfl⟩ := hx
  rw [map_mul, map_pow, map_natCast]
  have hz : (p : ZMod (p ^ k)) ^ k = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [hz, zero_mul]

/-- A p-adically integral division has a finite candidate with all five
integer divisibility conditions. No residue classification is assumed. -/
theorem padicCandidate_admissible (a b : ℤ) (u : Fin 3 → ℤ_[p])
    (hu : PadicAdmissible a b u) : Admissible p a b (candidateTranslation (padicCandidate u)) := by
  intro i
  have hz := toZModPow_zero_of_dvd (hu i)
  rw [padicNumerator_mod_candidate a b u
    (show denominatorExponent i ≤ 7 by have := denominatorExponent_le_six i; omega) i] at hz
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd
    (divisionNumerator a b (candidateTranslation (padicCandidate u)) i)
    (p ^ denominatorExponent i)).mp hz
  simpa only [Nat.cast_pow] using h

noncomputable def castTranslation (u : Translation) : Fin 3 → ℤ_[p] := ![u.r, u.s, u.t]

theorem padicNumerator_cast (a b : ℤ) (u : Translation) (i : Fin 5) :
    padicNumerator a b (castTranslation (p := p) u) i =
      (divisionNumerator a b u i : ℤ_[p]) := by
  fin_cases i <;> simp [padicNumerator, castTranslation, divisionNumerator]

theorem padicAdmissible_of_admissible (a b : ℤ) (u : Translation)
    (hu : Admissible p a b u) : PadicAdmissible a b (castTranslation (p := p) u) := by
  intro i
  rw [padicNumerator_cast]
  obtain ⟨z, hz⟩ := hu i
  refine ⟨(z : ℤ_[p]), ?_⟩
  exact_mod_cast hz

/-- The finite search is equivalent to existence of an actual p-adic
translation satisfying the exact integral-change equations. -/
theorem exists_padic_iff_candidate (a b : ℤ) :
    (∃ u : Fin 3 → ℤ_[p], PadicAdmissible a b u) ↔
      ∃ c : Candidate p, Admissible p a b (candidateTranslation c) := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨padicCandidate u, padicCandidate_admissible a b u hu⟩
  · rintro ⟨c, hc⟩
    exact ⟨castTranslation (candidateTranslation c),
      padicAdmissible_of_admissible a b (candidateTranslation c) hc⟩

theorem canonicalCandidate_none_iff_padic (a b : ℤ) :
    canonicalCandidate p a b = none ↔ ¬∃ u : Fin 3 → ℤ_[p], PadicAdmissible a b u := by
  rw [canonicalCandidate_none_iff (Fact.out : p.Prime).pos,
    ← exists_candidate_iff (Fact.out : p.Prime).pos, ← exists_padic_iff_candidate]

#print axioms padicCandidate_congr
#print axioms padicNumerator_mod_candidate
#print axioms toZModPow_zero_of_dvd
#print axioms padicCandidate_admissible
#print axioms padicNumerator_cast
#print axioms padicAdmissible_of_admissible
#print axioms exists_padic_iff_candidate
#print axioms canonicalCandidate_none_iff_padic

end EllipticFirstMoment.SmallPrime
