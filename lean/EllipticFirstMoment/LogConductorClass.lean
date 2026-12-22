import EllipticFirstMoment.ActualConductorClassMass
import EllipticFirstMoment.TailSmallDivisor

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace EllipticFirstMoment

open scoped BigOperators Classical

/-- The fixed square divisor supplied by the actual conductor square class. -/
theorem log_conductor_away_sq_dvd (hcond : EllipticArithmeticConductorInput)
    (E : ShortModel) (hE : E.discriminant ≠ 0) :
    (squarefreeAwayFromSix (conductorSquarefreePart E) : ℤ) ^ 2 ∣
      4 * E.a ^ 3 + 27 * E.b ^ 2 := by
  have hspec := conductorSquareclass_spec hcond E hE
  have hF : 4 * E.a ^ 3 + 27 * E.b ^ 2 ≠ 0 := by
    intro hz
    exact hE (by simp [ShortModel.discriminant, hz])
  have hΔ : E.discriminant.natAbs = 16 * (4 * E.a ^ 3 + 27 * E.b ^ 2).natAbs := by
    simp [ShortModel.discriminant, Int.natAbs_mul]
  have hratio : 16 * (4 * E.a ^ 3 + 27 * E.b ^ 2).natAbs =
      conductorSquarefreePart E * conductorSquareRootPart E ^ 2 * ellipticFEConductor E.curve :=
    hΔ.symm.trans hspec.2.2.2.2
  apply Int.natAbs_dvd_natAbs.mp
  simpa only [Int.natAbs_pow, Int.natAbs_natCast] using
    squarefreeAwayFromSix_sq_dvd_of_squareclass_ratio
      (Int.natAbs_ne_zero.mpr hF) hspec.1.ne' hspec.2.2.2.1 hratio
      (fun p hp hp3 hv => ellipticFEConductor_local_valuation_one hcond E hE p hp hp3 hv)

/-- The individual square-class bound in arbitrary coefficient boxes.
The divisor factor is exact; no average estimate is an input. -/
theorem log_conductor_class_pair_count (hcond : EllipticArithmeticConductorInput)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (r : ℕ) (hrs : Squarefree r)
    (s : Finset (ℤ × ℤ))
    (ha0 : ∀ ab ∈ s, ab.1 ≠ 0)
    (hΔ : ∀ ab ∈ s, (⟨ab.1, ab.2⟩ : ShortModel).discriminant ≠ 0)
    (ha : ∀ ab ∈ s, |(ab.1 : ℝ)| ≤ A)
    (hb : ∀ ab ∈ s, |(ab.2 : ℝ)| ≤ B)
    (hclass : ∀ ab ∈ s, conductorSquarefreePart (⟨ab.1, ab.2⟩ : ShortModel) = r) :
    (s.card : ℝ) ≤ 144 * (r.divisors.card : ℝ) ^ 2 *
      (A * B / (r : ℝ) ^ 2 + A) := by
  let m := squarefreeAwayFromSix r
  have hms : Squarefree m := squarefreeAwayFromSix_squarefree r
  have hm6 : m.Coprime 6 := squarefreeAwayFromSix_coprime r
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hms.ne_zero
  have hr0 : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hrs.ne_zero
  have htau : (m.divisors.card : ℝ) ≤ r.divisors.card := by
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro k hk
    exact Nat.mem_divisors.mpr
      ⟨(Nat.dvd_of_mem_divisors hk).trans (squarefreeAwayFromSix_dvd r), hrs.ne_zero⟩
  have htau2 : (m.divisors.card : ℝ) ^ 2 ≤ (r.divisors.card : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) htau 2
  have hrm : (r : ℝ) ≤ 6 * (m : ℝ) := by
    exact_mod_cast squarefree_le_six_mul_away hrs
  have hsq : (r : ℝ) ^ 2 ≤ 36 * (m : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ hr0.le hrm 2
    nlinarith only [h]
  have hinv : 1 / (m : ℝ) ^ 2 ≤ 36 / (r : ℝ) ^ 2 := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hm0) (sq_pos_of_pos hr0)).mpr
    nlinarith only [hsq]
  have hlength : 2 * B / (m : ℝ) ^ 2 + 1 ≤ 72 * (B / (r : ℝ) ^ 2 + 1) := by
    have hh := mul_le_mul_of_nonneg_left hinv (show 0 ≤ 2 * B by positivity)
    have hh' : 2 * B / (m : ℝ) ^ 2 ≤ 72 * B / (r : ℝ) ^ 2 := by
      convert hh using 1 <;> ring
    calc
      2 * B / (m : ℝ) ^ 2 + 1 ≤ 72 * B / (r : ℝ) ^ 2 + 1 := add_le_add hh' le_rfl
      _ ≤ 72 * B / (r : ℝ) ^ 2 + 72 := by linarith
      _ = 72 * (B / (r : ℝ) ^ 2 + 1) := by ring
  have hc := tail_fixed_square_divisor_box_le hA hB m hms hm6 s ha0 ha hb (by
    intro ab hab
    have hd := log_conductor_away_sq_dvd hcond (⟨ab.1, ab.2⟩ : ShortModel) (hΔ ab hab)
    simpa only [hclass ab hab, m] using hd)
  calc
    (s.card : ℝ) ≤ 2 * A * (m.divisors.card : ℝ) ^ 2 *
        (2 * B / (m : ℝ) ^ 2 + 1) := hc
    _ ≤ 2 * A * (r.divisors.card : ℝ) ^ 2 *
        (72 * (B / (r : ℝ) ^ 2 + 1)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left htau2 (by positivity)) hlength
        (by positivity) (by positivity)
    _ = 144 * (r.divisors.card : ℝ) ^ 2 * (A * B / (r : ℝ) ^ 2 + A) := by ring

/-- The actual weighted class mass, including classes which do not occur.
Nonnegativity of the model weights is not needed for this upper bound. -/
theorem log_conductorClassMass_box_bound (hcond : EllipticArithmeticConductorInput)
    (s : Finset ShortModel) (W : ShortModel → ℝ) {A B W₀ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hW₀ : 0 ≤ W₀)
    (hweight : ∀ E ∈ s, W E ≤ W₀)
    (ha0 : ∀ E ∈ s, E.a ≠ 0)
    (hΔ : ∀ E ∈ s, E.discriminant ≠ 0)
    (ha : ∀ E ∈ s, |(E.a : ℝ)| ≤ A)
    (hb : ∀ E ∈ s, |(E.b : ℝ)| ≤ B) (r : ℕ) :
    conductorClassMass s W r ≤ 144 * W₀ * (r.divisors.card : ℝ) ^ 2 *
      (A * B / (r : ℝ) ^ 2 + A) := by
  let t := s.filter (fun E => conductorSquarefreePart E = r)
  by_cases ht : t.Nonempty
  · obtain ⟨E₀, hE₀⟩ := ht
    have hrs : Squarefree r := by
      rw [← (Finset.mem_filter.mp hE₀).2]
      exact (conductorSquareclass_spec hcond E₀
        (hΔ E₀ (Finset.mem_filter.mp hE₀).1)).2.2.2.1
    have hc := log_conductor_class_pair_count hcond hA hB r hrs
      (t.map ActualSmoothedMoment.modelEmbedding)
      (by
        intro ab hab
        obtain ⟨E, hE, rfl⟩ := Finset.mem_map.mp hab
        exact ha0 E (Finset.mem_filter.mp hE).1)
      (by
        intro ab hab
        obtain ⟨E, hE, rfl⟩ := Finset.mem_map.mp hab
        exact hΔ E (Finset.mem_filter.mp hE).1)
      (by
        intro ab hab
        obtain ⟨E, hE, rfl⟩ := Finset.mem_map.mp hab
        exact ha E (Finset.mem_filter.mp hE).1)
      (by
        intro ab hab
        obtain ⟨E, hE, rfl⟩ := Finset.mem_map.mp hab
        exact hb E (Finset.mem_filter.mp hE).1)
      (by
        intro ab hab
        obtain ⟨E, hE, rfl⟩ := Finset.mem_map.mp hab
        exact (Finset.mem_filter.mp hE).2)
    rw [Finset.card_map] at hc
    calc
      conductorClassMass s W r ≤ ∑ _E ∈ t, W₀ :=
        Finset.sum_le_sum (fun E hE => hweight E (Finset.mem_filter.mp hE).1)
      _ = (t.card : ℝ) * W₀ := by simp
      _ ≤ (144 * (r.divisors.card : ℝ) ^ 2 *
          (A * B / (r : ℝ) ^ 2 + A)) * W₀ := mul_le_mul_of_nonneg_right hc hW₀
      _ = _ := by ring
  · have he : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
    have hz : conductorClassMass s W r = 0 := by
      change (∑ E ∈ t, W E) = 0
      rw [he]
      simp
    rw [hz]
    positivity

#print axioms log_conductor_away_sq_dvd
#print axioms log_conductor_class_pair_count
#print axioms log_conductorClassMass_box_bound

end EllipticFirstMoment
