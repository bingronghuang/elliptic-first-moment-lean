import EllipticFirstMoment.Family
import Mathlib.RingTheory.Int.Basic
import Mathlib.Algebra.Prime.Lemmas

/-! The actual prime-twist map in `bridge:primitive-transfer`. These lemmas
concern integral short models, not arbitrary finite families or L-value inputs. -/

namespace EllipticFirstMoment.ShortModel

theorem dvd_discriminant_of_dvd_coefficients (E : ShortModel) (p : ℤ)
    (ha : p ∣ E.a) (hb : p ∣ E.b) : p ∣ E.discriminant := by
  rcases ha with ⟨a', ha⟩
  rcases hb with ⟨b', hb⟩
  refine ⟨-16 * (4 * p ^ 2 * a' ^ 3 + 27 * p * b' ^ 2), ?_⟩
  simp only [discriminant, ha, hb]
  ring

/-- A prime twist at a prime of good short-model discriminant preserves
the precise short-model primitivity condition of the paper. -/
theorem primitive_twist_prime (E : ShortModel) (hE : E.Primitive)
    (d : ℕ) (hd : d.Prime) (hgood : ¬ (d : ℤ) ∣ E.discriminant) :
    (E.twist d).Primitive := by
  intro p hp hbad
  change (p : ℤ) ^ 4 ∣ (d : ℤ) ^ 2 * E.a ∧
    (p : ℤ) ^ 6 ∣ (d : ℤ) ^ 3 * E.b at hbad
  by_cases hpd : p = d
  · subst p
    have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne_zero
    have ha : (d : ℤ) ^ 2 ∣ E.a := by
      apply (mul_dvd_mul_iff_left (pow_ne_zero 2 hd0)).mp
      convert hbad.1 using 1; ring
    have hb : (d : ℤ) ^ 3 ∣ E.b := by
      apply (mul_dvd_mul_iff_left (pow_ne_zero 3 hd0)).mp
      convert hbad.2 using 1; ring
    apply hgood
    exact E.dvd_discriminant_of_dvd_coefficients d
      ((dvd_pow_self (d : ℤ) (by decide : 2 ≠ 0)).trans ha)
      ((dvd_pow_self (d : ℤ) (by decide : 3 ≠ 0)).trans hb)
  · have hpz : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hnd : ¬ (p : ℤ) ∣ (d : ℤ) := by
      intro h
      have h' : p ∣ d := Int.natCast_dvd_natCast.mp h
      rcases (Nat.dvd_prime hd).mp h' with h1 | heq
      · exact hp.ne_one h1
      · exact hpd heq
    apply hE p hp
    exact ⟨hpz.pow_dvd_of_dvd_mul_left 4 (fun h => hnd (hpz.dvd_of_dvd_pow h)) hbad.1,
      hpz.pow_dvd_of_dvd_mul_left 6 (fun h => hnd (hpz.dvd_of_dvd_pow h)) hbad.2⟩

theorem discriminant_twist_ne_zero (E : ShortModel) (hE : E.discriminant ≠ 0)
    (d : ℤ) (hd : d ≠ 0) : (E.twist d).discriminant ≠ 0 := by
  rw [discriminant_twist]
  exact mul_ne_zero (pow_ne_zero 6 hd) hE

/-- Exact height-family membership after an admissible prime twist. -/
theorem inFamily_twist_prime (E : ShortModel) {X : ℝ} (hE : E.InFamily X)
    (d : ℕ) (hd : d.Prime) (hgood : ¬ (d : ℤ) ∣ E.discriminant) :
    (E.twist d).InFamily ((d : ℝ) ^ 6 * X) := by
  refine ⟨E.discriminant_twist_ne_zero hE.1 d (by exact_mod_cast hd.ne_zero),
    E.primitive_twist_prime hE.2.1 d hd hgood, ?_⟩
  have h := mul_le_mul_of_nonneg_left hE.2.2
    (show 0 ≤ (d : ℝ) ^ 6 by positivity)
  simpa only [height_twist, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using h

theorem twistingPrime_dvd_output (E F : ShortModel) (d : ℕ)
    (h : E.twist d = F) : d ∣ F.a.natAbs := by
  apply Int.natCast_dvd.mp
  rw [← h]
  change (d : ℤ) ∣ (d : ℤ) ^ 2 * E.a
  exact (dvd_pow_self (d : ℤ) (by decide : 2 ≠ 0)).mul_right E.a

/-- Actual possible prime twisting parameters for a fixed nonzero output
coefficient are among its positive divisors. -/
noncomputable def primeTwistCandidates (F : ShortModel) : Finset ℕ := by
  classical
  exact F.a.natAbs.divisors.filter (fun d => d.Prime ∧ ∃ E : ShortModel, E.twist d = F)

theorem mem_primeTwistCandidates_iff (F : ShortModel) (ha : F.a ≠ 0) (d : ℕ) :
    d ∈ F.primeTwistCandidates ↔ d.Prime ∧ ∃ E : ShortModel, E.twist d = F := by
  classical
  simp only [primeTwistCandidates, Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨Nat.mem_divisors.mpr ⟨?_, ?_⟩, h⟩
    · obtain ⟨E, hE⟩ := h.2
      exact E.twistingPrime_dvd_output F d hE
    · simpa using ha

theorem card_primeTwistCandidates_le (F : ShortModel) :
    F.primeTwistCandidates.card ≤ F.a.natAbs.divisors.card := by
  classical
  exact Finset.card_filter_le _ _

/-- For each fixed prime parameter there is at most one source short model.
Together with the preceding divisor bound this certifies the arithmetic
part of the prime-parameter multiplicity argument, before scaling v. -/
theorem primeTwist_source_unique (E E' F : ShortModel) (d : ℕ) (hd : d.Prime)
    (h : E.twist d = F) (h' : E'.twist d = F) : E = E' :=
  twist_injective d (by exact_mod_cast hd.ne_zero) (h.trans h'.symm)

end EllipticFirstMoment.ShortModel

namespace EllipticFirstMoment

@[ext] structure TwistRepresentation where
  d : ℕ
  v : ℕ
  model : ShortModel
  deriving DecidableEq

namespace TwistRepresentation

def output (r : TwistRepresentation) : ShortModel := r.model.twist r.d

/-- The actual representation fiber is bounded by the divisor count of the
nonzero output coefficient times the number of permitted scaling parameters.
No estimate for a central L-value is used. -/
theorem fiber_card_le (s : Finset TwistRepresentation) (F : ShortModel)
    (ha : F.a ≠ 0) (V : ℕ)
    (hd : ∀ r ∈ s, r.d.Prime)
    (hv : ∀ r ∈ s, 1 ≤ r.v ∧ r.v ≤ V) :
    (s.filter (fun r => r.output = F)).card ≤ F.a.natAbs.divisors.card * V := by
  classical
  have hcard : (s.filter (fun r => r.output = F)).card ≤
      (F.primeTwistCandidates ×ˢ Finset.Icc 1 V).card := by
    apply Finset.card_le_card_of_injOn (fun r => (r.d, r.v))
    · intro r hr
      have hr' := Finset.mem_filter.mp hr
      apply Finset.mem_product.mpr
      refine ⟨(F.mem_primeTwistCandidates_iff ha r.d).mpr ?_, ?_⟩
      · exact ⟨hd r hr'.1, r.model, hr'.2⟩
      · exact Finset.mem_Icc.mpr (hv r hr'.1)
    · intro r hr r' hr' heq
      have hrs := (Finset.mem_filter.mp hr).1
      have hro := (Finset.mem_filter.mp hr).2
      have hr'o := (Finset.mem_filter.mp hr').2
      have hdd : r.d = r'.d := congrArg Prod.fst heq
      have hvv : r.v = r'.v := congrArg Prod.snd heq
      apply TwistRepresentation.ext hdd hvv
      apply ShortModel.twist_injective r.d (by exact_mod_cast (hd r hrs).ne_zero)
      change r.model.twist r.d = F at hro
      change r'.model.twist r'.d = F at hr'o
      rw [← hdd] at hr'o
      exact hro.trans hr'o.symm
  simp only [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel] at hcard
  exact hcard.trans (Nat.mul_le_mul_right V F.card_primeTwistCandidates_le)

end TwistRepresentation
end EllipticFirstMoment
