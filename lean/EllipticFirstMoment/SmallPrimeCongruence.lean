import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# The p^7 congruence calculation for a division of a short equation

The five numerators and denominator exponents are the exact coordinate
change formulas in Silverman, AEC, second edition, Chapter III, Table 3.1.
This file proves their congruence behavior and quotient congruences. It does
not assume a periodicity theorem or a finite residue computation.
-/

namespace EllipticFirstMoment.SmallPrime

structure Translation where
  r : ℤ
  s : ℤ
  t : ℤ
  deriving DecidableEq

def Translation.Congruent (m : ℤ) (u v : Translation) : Prop :=
  u.r ≡ v.r [ZMOD m] ∧ u.s ≡ v.s [ZMOD m] ∧ u.t ≡ v.t [ZMOD m]

theorem Translation.Congruent.symm {m : ℤ} {u v : Translation}
    (h : u.Congruent m v) : v.Congruent m u := ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

def denominatorExponent : Fin 5 → ℕ := ![1, 2, 3, 4, 6]

def divisionNumerator (a b : ℤ) (u : Translation) : Fin 5 → ℤ :=
  ![2 * u.s, 3 * u.r - u.s ^ 2, 2 * u.t,
    3 * u.r ^ 2 + a - 2 * u.s * u.t, u.r ^ 3 + a * u.r + b - u.t ^ 2]

def Admissible (p : ℕ) (a b : ℤ) (u : Translation) : Prop :=
  ∀ i, (p : ℤ) ^ denominatorExponent i ∣ divisionNumerator a b u i

instance (p : ℕ) (a b : ℤ) (u : Translation) : Decidable (Admissible p a b u) :=
  inferInstanceAs (Decidable (∀ i, (p : ℤ) ^ denominatorExponent i ∣ divisionNumerator a b u i))

def dividedCoefficient (p : ℕ) (a b : ℤ) (u : Translation) (i : Fin 5) : ℤ :=
  divisionNumerator a b u i / (p : ℤ) ^ denominatorExponent i

theorem denominatorExponent_le_six (i : Fin 5) : denominatorExponent i ≤ 6 := by
  fin_cases i <;> decide

theorem divisionNumerator_congr {m a b a' b' : ℤ} {u u' : Translation}
    (ha : a ≡ a' [ZMOD m]) (hb : b ≡ b' [ZMOD m]) (hu : u.Congruent m u')
    (i : Fin 5) : divisionNumerator a b u i ≡ divisionNumerator a' b' u' i [ZMOD m] := by
  rcases hu with ⟨hr, hs, ht⟩
  fin_cases i
  · exact (Int.ModEq.refl 2).mul hs
  · exact ((Int.ModEq.refl 3).mul hr).sub (hs.pow 2)
  · exact (Int.ModEq.refl 2).mul ht
  · exact (((Int.ModEq.refl 3).mul (hr.pow 2)).add ha).sub
      (((Int.ModEq.refl 2).mul hs).mul ht)
  · exact (((hr.pow 3).add (ha.mul hr)).add hb).sub (ht.pow 2)

theorem admissible_congr {p : ℕ} {a b a' b' : ℤ} {u u' : Translation}
    (ha : a ≡ a' [ZMOD (p : ℤ) ^ 7]) (hb : b ≡ b' [ZMOD (p : ℤ) ^ 7])
    (hu : u.Congruent ((p : ℤ) ^ 7) u') :
    Admissible p a b u ↔ Admissible p a' b' u' := by
  have transfer {a b a' b' : ℤ} {u u' : Translation}
      (ha : a ≡ a' [ZMOD (p : ℤ) ^ 7]) (hb : b ≡ b' [ZMOD (p : ℤ) ^ 7])
      (hu : u.Congruent ((p : ℤ) ^ 7) u') (hadm : Admissible p a b u) :
      Admissible p a' b' u' := by
    intro i
    have hm := (divisionNumerator_congr ha hb hu i).of_dvd
      (pow_dvd_pow (p : ℤ) (show denominatorExponent i ≤ 7 by
        have := denominatorExponent_le_six i; omega))
    exact Int.modEq_zero_iff_dvd.mp (hm.symm.trans (hadm i).modEq_zero_int)
  exact ⟨transfer ha hb hu, transfer ha.symm hb.symm hu.symm⟩

theorem quotient_modEq {m d x y : ℤ} (hd : d ≠ 0) (hx : d ∣ x) (hy : d ∣ y)
    (h : x ≡ y [ZMOD d * m]) : x / d ≡ y / d [ZMOD m] := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  rw [Int.mul_ediv_cancel_left _ hd, Int.mul_ediv_cancel_left _ hd]
  apply Int.modEq_of_dvd
  apply (mul_dvd_mul_iff_left hd).mp
  have hh := h.dvd
  simpa only [mul_sub] using hh

theorem dividedCoefficient_congr {p : ℕ} (hp : 0 < p) {a b a' b' : ℤ}
    {u u' : Translation} (ha : a ≡ a' [ZMOD (p : ℤ) ^ 7])
    (hb : b ≡ b' [ZMOD (p : ℤ) ^ 7]) (hu : u.Congruent ((p : ℤ) ^ 7) u')
    (hadm : Admissible p a b u) (i : Fin 5) :
    dividedCoefficient p a b u i ≡ dividedCoefficient p a' b' u' i [ZMOD (p : ℤ)] := by
  have hadm' := (admissible_congr ha hb hu).mp hadm
  have hnum := (divisionNumerator_congr ha hb hu i).of_dvd
    (pow_dvd_pow (p : ℤ) (show denominatorExponent i + 1 ≤ 7 by
      have := denominatorExponent_le_six i; omega))
  rw [pow_succ] at hnum
  exact quotient_modEq (pow_ne_zero _ (by exact_mod_cast hp.ne')) (hadm i) (hadm' i) hnum

def Translation.residue (p : ℕ) (u : Translation) : Translation :=
  ⟨u.r % (p : ℤ) ^ 7, u.s % (p : ℤ) ^ 7, u.t % (p : ℤ) ^ 7⟩

theorem Translation.residue_congr (p : ℕ) (u : Translation) :
    (u.residue p).Congruent ((p : ℤ) ^ 7) u :=
  ⟨Int.mod_modEq _ _, Int.mod_modEq _ _, Int.mod_modEq _ _⟩

theorem admissible_residue_iff (p : ℕ) (a b : ℤ) (u : Translation) :
    Admissible p a b (u.residue p) ↔ Admissible p a b u :=
  admissible_congr (Int.ModEq.refl a) (Int.ModEq.refl b) (u.residue_congr p)

theorem dividedCoefficient_residue_congr {p : ℕ} (hp : 0 < p)
    (a b : ℤ) (u : Translation) (hadm : Admissible p a b u) (i : Fin 5) :
    dividedCoefficient p a b (u.residue p) i ≡ dividedCoefficient p a b u i [ZMOD (p : ℤ)] :=
  dividedCoefficient_congr hp (Int.ModEq.refl a) (Int.ModEq.refl b)
    (u.residue_congr p) ((admissible_residue_iff p a b u).mpr hadm) i

#print axioms Translation.Congruent.symm
#print axioms denominatorExponent_le_six
#print axioms divisionNumerator_congr
#print axioms admissible_congr
#print axioms quotient_modEq
#print axioms dividedCoefficient_congr
#print axioms Translation.residue_congr
#print axioms admissible_residue_iff
#print axioms dividedCoefficient_residue_congr

end EllipticFirstMoment.SmallPrime
