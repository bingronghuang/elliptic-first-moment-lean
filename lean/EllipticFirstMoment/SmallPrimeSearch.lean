import EllipticFirstMoment.SmallPrimeCongruence

/-!
# Finite translation candidates and a canonical reduced equation

All three translation coordinates range over Fin(p^7). The finite search
is equivalent to the explicitly stated integer divisibility conditions.
Choosing a candidate from the reduced input class gives a deterministic
branch, whose output coefficients modulo p are proved to have period p^7.
This file does not claim that the selected equation is a minimal model;
that connection additionally uses local arithmetic and the scaling bound.
-/

namespace EllipticFirstMoment.SmallPrime

abbrev Candidate (p : ℕ) := Fin 3 → Fin (p ^ 7)

def candidateTranslation {p : ℕ} (c : Candidate p) : Translation :=
  ⟨(c 0).val, (c 1).val, (c 2).val⟩

def residueFin (m : ℕ) (hm : m ≠ 0) (z : ℤ) : Fin m :=
  ⟨(z % (m : ℤ)).toNat,
    (Int.toNat_lt_of_ne_zero hm).mpr
      (Int.emod_lt_of_pos z (by exact_mod_cast Nat.pos_of_ne_zero hm))⟩

@[simp] theorem residueFin_coe (m : ℕ) (hm : m ≠ 0) (z : ℤ) :
    ((residueFin m hm z).val : ℤ) = z % (m : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg z (by exact_mod_cast hm))

def residueCandidate (p : ℕ) (hp : 0 < p) (u : Translation) : Candidate p :=
  ![residueFin (p ^ 7) (pow_ne_zero 7 hp.ne') u.r,
    residueFin (p ^ 7) (pow_ne_zero 7 hp.ne') u.s,
    residueFin (p ^ 7) (pow_ne_zero 7 hp.ne') u.t]

theorem candidateTranslation_residue (p : ℕ) (hp : 0 < p) (u : Translation) :
    candidateTranslation (residueCandidate p hp u) = u.residue p := by
  cases u
  simp [candidateTranslation, residueCandidate, Translation.residue, Nat.cast_pow]

/-- The finite candidate space loses no integral translation. This is a
universal proof of the residue reduction, not a sampled finite test. -/
theorem exists_candidate_iff {p : ℕ} (hp : 0 < p) (a b : ℤ) :
    (∃ c : Candidate p, Admissible p a b (candidateTranslation c)) ↔
      ∃ u : Translation, Admissible p a b u := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨candidateTranslation c, hc⟩
  · rintro ⟨u, hu⟩
    refine ⟨residueCandidate p hp u, ?_⟩
    rw [candidateTranslation_residue]
    exact (admissible_residue_iff p a b u).mpr hu

noncomputable def chooseCandidate (p : ℕ) (a b : ℤ) : Option (Candidate p) := by
  classical
  exact if h : ∃ c : Candidate p, Admissible p a b (candidateTranslation c)
    then some h.choose else none

theorem chooseCandidate_none_iff (p : ℕ) (a b : ℤ) :
    chooseCandidate p a b = none ↔
      ¬ ∃ c : Candidate p, Admissible p a b (candidateTranslation c) := by
  classical
  unfold chooseCandidate
  split_ifs <;> simp_all

theorem chooseCandidate_some_admissible {p : ℕ} {a b : ℤ} {c : Candidate p}
    (hc : chooseCandidate p a b = some c) : Admissible p a b (candidateTranslation c) := by
  classical
  unfold chooseCandidate at hc
  split_ifs at hc with h
  · have heq : h.choose = c := Option.some.inj hc
    exact heq ▸ h.choose_spec

noncomputable def canonicalCandidate (p : ℕ) (a b : ℤ) : Option (Candidate p) :=
  chooseCandidate p (a % (p : ℤ) ^ 7) (b % (p : ℤ) ^ 7)

theorem canonicalCandidate_congr {p : ℕ} {a b a' b' : ℤ}
    (ha : a ≡ a' [ZMOD (p : ℤ) ^ 7]) (hb : b ≡ b' [ZMOD (p : ℤ) ^ 7]) :
    canonicalCandidate p a b = canonicalCandidate p a' b' := by
  unfold canonicalCandidate
  rw [ha.eq, hb.eq]

theorem canonicalCandidate_some_admissible {p : ℕ} {a b : ℤ} {c : Candidate p}
    (hc : canonicalCandidate p a b = some c) : Admissible p a b (candidateTranslation c) := by
  have hadm := chooseCandidate_some_admissible hc
  exact (admissible_congr (Int.mod_modEq a _) (Int.mod_modEq b _)
    ⟨Int.ModEq.refl _, Int.ModEq.refl _, Int.ModEq.refl _⟩).mp hadm

theorem canonicalCandidate_none_iff {p : ℕ} (hp : 0 < p) (a b : ℤ) :
    canonicalCandidate p a b = none ↔ ¬∃ u : Translation, Admissible p a b u := by
  rw [canonicalCandidate, chooseCandidate_none_iff, exists_candidate_iff hp]
  apply not_congr
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, (admissible_congr (Int.mod_modEq a _) (Int.mod_modEq b _)
      ⟨Int.ModEq.refl _, Int.ModEq.refl _, Int.ModEq.refl _⟩).mp hu⟩
  · rintro ⟨u, hu⟩
    exact ⟨u, (admissible_congr (Int.mod_modEq a _) (Int.mod_modEq b _)
      ⟨Int.ModEq.refl _, Int.ModEq.refl _, Int.ModEq.refl _⟩).mpr hu⟩

def originalCoefficient (a b : ℤ) : Fin 5 → ℤ := ![0, 0, 0, a, b]

noncomputable def selectedReduction (p : ℕ) (a b : ℤ) : Fin 5 → ZMod p :=
  match canonicalCandidate p a b with
  | none => fun i => (originalCoefficient a b i : ZMod p)
  | some c => fun i => (dividedCoefficient p a b (candidateTranslation c) i : ZMod p)

/-- The no-division branch and every successful-division branch give the
same reduced coefficients on congruent input pairs. -/
theorem selectedReduction_congr {p : ℕ} (hp : 0 < p) {a b a' b' : ℤ}
    (ha : a ≡ a' [ZMOD (p : ℤ) ^ 7]) (hb : b ≡ b' [ZMOD (p : ℤ) ^ 7]) :
    selectedReduction p a b = selectedReduction p a' b' := by
  have hc := canonicalCandidate_congr ha hb
  cases hcan : canonicalCandidate p a b with
  | none =>
      have hcan' : canonicalCandidate p a' b' = none := hc.symm.trans hcan
      simp only [selectedReduction, hcan, hcan']
      have ha0 : a ≡ a' [ZMOD (p : ℤ)] := by
        simpa only [pow_one] using ha.of_dvd (pow_dvd_pow (p : ℤ) (by decide : 1 ≤ 7))
      have hb0 : b ≡ b' [ZMOD (p : ℤ)] := by
        simpa only [pow_one] using hb.of_dvd (pow_dvd_pow (p : ℤ) (by decide : 1 ≤ 7))
      funext i
      fin_cases i <;> simp [originalCoefficient]
      · exact (ZMod.intCast_eq_intCast_iff a a' p).mpr ha0
      · exact (ZMod.intCast_eq_intCast_iff b b' p).mpr hb0
  | some c =>
      have hcan' : canonicalCandidate p a' b' = some c := hc.symm.trans hcan
      simp only [selectedReduction, hcan, hcan']
      funext i
      apply (ZMod.intCast_eq_intCast_iff _ _ p).mpr
      exact dividedCoefficient_congr hp ha hb
        ⟨Int.ModEq.refl _, Int.ModEq.refl _, Int.ModEq.refl _⟩
        (canonicalCandidate_some_admissible hcan) i

#print axioms residueFin_coe
#print axioms candidateTranslation_residue
#print axioms exists_candidate_iff
#print axioms chooseCandidate_none_iff
#print axioms chooseCandidate_some_admissible
#print axioms canonicalCandidate_congr
#print axioms canonicalCandidate_some_admissible
#print axioms canonicalCandidate_none_iff
#print axioms selectedReduction_congr

end EllipticFirstMoment.SmallPrime
