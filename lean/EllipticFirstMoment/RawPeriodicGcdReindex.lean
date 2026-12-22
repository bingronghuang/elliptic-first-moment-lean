import EllipticFirstMoment.RawGcdBranches
import Mathlib.Data.Nat.GCD.Basic

set_option autoImplicit false

/-! # Exact second gcd branches of the signed Fourier frequency

The second branch is e = gcd(u,p), where the original application has
p = c/gcd(c,d₀). Its signed quotient z = u/e is coprime to p/e.
Both directions are proved, and finite images retain the original support.
Combining this with the cubic gcd branch gives every unit condition needed
at q = Q/d and m = p/e, including the cases q=1 or m=1.

Only finite reindexing is asserted. No infinite sum, Mellin inversion,
character estimate, or analytic bound is an input or conclusion.
New source awaiting root-controlled compilation and axiom audit.
-/

namespace EllipticFirstMoment

open scoped BigOperators

/-- Exact cancellation of the second gcd multiplier. Positivity of p is
needed for the full divisor partition below, but not for this equivalence. -/
theorem raw_periodic_int_gcd_branch_iff {p e : ℕ}
    (he : 0 < e) (hep : e ∣ p) (z : ℤ) :
    Int.gcd ((e : ℤ) * z) (p : ℤ) = e ↔
      z.natAbs.Coprime (p / e) := by
  simp only [Int.gcd_def, Int.natAbs_mul, Int.natAbs_natCast]
  have hgcd : Nat.gcd (e * z.natAbs) p =
      e * Nat.gcd z.natAbs (p / e) := by
    calc
      _ = Nat.gcd (e * z.natAbs) (e * (p / e)) := by
        rw [Nat.mul_div_cancel' hep]
      _ = _ := Nat.gcd_mul_left e z.natAbs (p / e)
  rw [hgcd]
  constructor
  · intro h
    apply Nat.coprime_iff_gcd_eq_one.mpr
    exact Nat.eq_of_mul_eq_mul_left he (h.trans (Nat.mul_one e).symm)
  · intro hc
    rw [hc.gcd_eq_one, Nat.mul_one]

theorem raw_periodic_int_gcd_branch_dvd {p e : ℕ} (u : ℤ)
    (hgcd : Int.gcd u (p : ℤ) = e) : (e : ℤ) ∣ u := by
  have hdiv := Int.gcd_dvd_left u (p : ℤ)
  rw [hgcd] at hdiv
  exact hdiv

theorem raw_periodic_int_gcd_branch_reconstruct {p e : ℕ} (u : ℤ)
    (hgcd : Int.gcd u (p : ℤ) = e) :
    (e : ℤ) * (u / (e : ℤ)) = u := by
  rw [mul_comm]
  exact Int.ediv_mul_cancel (raw_periodic_int_gcd_branch_dvd u hgcd)

theorem raw_periodic_int_gcd_branch_quotient_conditions {p e : ℕ}
    (he : 0 < e) (hep : e ∣ p) (u : ℤ)
    (hgcd : Int.gcd u (p : ℤ) = e) :
    (u / (e : ℤ)).natAbs.Coprime (p / e) := by
  apply (raw_periodic_int_gcd_branch_iff he hep _).mp
  rw [raw_periodic_int_gcd_branch_reconstruct u hgcd]
  exact hgcd

theorem raw_periodic_int_gcd_branch_exists_iff {p e : ℕ}
    (he : 0 < e) (hep : e ∣ p) (u : ℤ) :
    Int.gcd u (p : ℤ) = e ↔
      ∃ z : ℤ, u = (e : ℤ) * z ∧ z.natAbs.Coprime (p / e) := by
  constructor
  · intro hgcd
    exact ⟨u / (e : ℤ), (raw_periodic_int_gcd_branch_reconstruct u hgcd).symm,
      raw_periodic_int_gcd_branch_quotient_conditions he hep u hgcd⟩
  · rintro ⟨z, rfl, hz⟩
    exact (raw_periodic_int_gcd_branch_iff he hep z).mpr hz

/-- Every original cutoff and sign restriction is retained in S. -/
theorem raw_periodic_int_gcd_branch_image_mem_iff {p e : ℕ}
    (he : 0 < e) (hep : e ∣ p) (S : Finset ℤ) (z : ℤ) :
    z ∈ (S.filter (fun u => Int.gcd u (p : ℤ) = e)).image
        (fun u => u / (e : ℤ)) ↔
      (e : ℤ) * z ∈ S ∧ z.natAbs.Coprime (p / e) := by
  constructor
  · intro hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hS, hgcd⟩ := Finset.mem_filter.mp hu
    refine ⟨?_, raw_periodic_int_gcd_branch_quotient_conditions he hep u hgcd⟩
    rwa [raw_periodic_int_gcd_branch_reconstruct u hgcd]
  · rintro ⟨hS, hz⟩
    refine Finset.mem_image.mpr ⟨(e : ℤ) * z,
      Finset.mem_filter.mpr ⟨hS, (raw_periodic_int_gcd_branch_iff he hep z).mpr hz⟩, ?_⟩
    exact Int.mul_ediv_cancel_left z (Int.natCast_ne_zero.mpr he.ne')

/-- Division is injective on the actual gcd fiber, so this is an exact
finite sum identity, with no counting factor. -/
theorem raw_periodic_int_gcd_branch_sum {p e : ℕ}
    (S : Finset ℤ) (F : ℤ → ℂ) :
    (∑ u ∈ S.filter (fun u => Int.gcd u (p : ℤ) = e), F u) =
      ∑ z ∈ (S.filter (fun u => Int.gcd u (p : ℤ) = e)).image
          (fun u => u / (e : ℤ)), F ((e : ℤ) * z) := by
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro u hu
    rw [raw_periodic_int_gcd_branch_reconstruct u (Finset.mem_filter.mp hu).2]
  · intro u hu v hv huv
    calc
      u = (e : ℤ) * (u / (e : ℤ)) :=
        (raw_periodic_int_gcd_branch_reconstruct u (Finset.mem_filter.mp hu).2).symm
      _ = (e : ℤ) * (v / (e : ℤ)) := congrArg (fun z : ℤ => (e : ℤ) * z) huv
      _ = v := raw_periodic_int_gcd_branch_reconstruct v (Finset.mem_filter.mp hv).2

/-- Partition the original finite set by its actual gcd with p. -/
theorem raw_periodic_int_sum_gcd_branches {p : ℕ} (hp : 0 < p)
    (S : Finset ℤ) (F : ℤ → ℂ) :
    (∑ u ∈ S, F u) =
      ∑ e ∈ p.divisors,
        ∑ z ∈ (S.filter (fun u => Int.gcd u (p : ℤ) = e)).image
            (fun u => u / (e : ℤ)), F ((e : ℤ) * z) := by
  have hmaps : ∀ u ∈ S, Int.gcd u (p : ℤ) ∈ p.divisors := by
    intro u _
    apply Nat.mem_divisors.mpr
    refine ⟨?_, hp.ne'⟩
    simpa only [Int.gcd_def, Int.natAbs_natCast] using Nat.gcd_dvd_right u.natAbs p
  calc
    _ = ∑ e ∈ p.divisors,
        ∑ u ∈ S.filter (fun u => Int.gcd u (p : ℤ) = e), F u :=
      (Finset.sum_fiberwise_of_maps_to hmaps F).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      exact raw_periodic_int_gcd_branch_sum S F

/-- The two original masks at h=d₀(ez). The second mask is written using
the original quotient h/d₀, not an independently supplied variable. -/
theorem raw_int_two_gcd_branch_iff {Q d p e : ℕ}
    (hd : 0 < d) (hdQ : d ∣ Q) (he : 0 < e) (hep : e ∣ p) (z : ℤ) :
    (Int.gcd (((cubeDivisorRoot d : ℤ) * ((e : ℤ) * z)) ^ 3) (Q : ℤ) = d ∧
      Int.gcd (((cubeDivisorRoot d : ℤ) * ((e : ℤ) * z)) /
        (cubeDivisorRoot d : ℤ)) (p : ℤ) = e) ↔
      (cubeDivisorRoot d ^ 3 / d).Coprime (Q / d) ∧
        e.Coprime (Q / d) ∧ z.natAbs.Coprime (Q / d) ∧ z.natAbs.Coprime (p / e) := by
  rw [raw_int_gcd_branch_iff hd hdQ,
    Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr (cubeDivisorRoot_pos d).ne'),
    raw_periodic_int_gcd_branch_iff he hep]
  simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.coprime_mul_iff_left, and_assoc]

/-- The z conditions combine at the actual least common multiple.
This proof also covers zero z when both quotient moduli equal one. -/
theorem raw_int_two_gcd_branch_lcm_iff {Q d p e : ℕ}
    (hd : 0 < d) (hdQ : d ∣ Q) (he : 0 < e) (hep : e ∣ p) (z : ℤ) :
    (Int.gcd (((cubeDivisorRoot d : ℤ) * ((e : ℤ) * z)) ^ 3) (Q : ℤ) = d ∧
      Int.gcd (((cubeDivisorRoot d : ℤ) * ((e : ℤ) * z)) /
        (cubeDivisorRoot d : ℤ)) (p : ℤ) = e) ↔
      (cubeDivisorRoot d ^ 3 / d).Coprime (Q / d) ∧
        e.Coprime (Q / d) ∧ z.natAbs.Coprime ((Q / d).lcm (p / e)) := by
  rw [raw_int_two_gcd_branch_iff hd hdQ he hep z]
  constructor
  · rintro ⟨ha, heq, hzq, hzm⟩
    refine ⟨ha, heq, ?_⟩
    exact (Nat.coprime_mul_iff_right.mpr ⟨hzq, hzm⟩).of_dvd_right
      (Nat.lcm_dvd_mul (Q / d) (p / e))
  · rintro ⟨ha, heq, hzl⟩
    exact ⟨ha, heq, hzl.of_dvd_right (Nat.dvd_lcm_left (Q / d) (p / e)),
      hzl.of_dvd_right (Nat.dvd_lcm_right (Q / d) (p / e))⟩

/-- Specialization to the original periodic modulus c/gcd(c,d₀). -/
theorem raw_original_two_gcd_branch_iff {Q c d e : ℕ}
    (hd : 0 < d) (hdQ : d ∣ Q) (he : 0 < e)
    (hep : e ∣ c / c.gcd (cubeDivisorRoot d)) (z : ℤ) :
    (Int.gcd (((cubeDivisorRoot d : ℤ) * ((e : ℤ) * z)) ^ 3) (Q : ℤ) = d ∧
      Int.gcd (((cubeDivisorRoot d : ℤ) * ((e : ℤ) * z)) /
        (cubeDivisorRoot d : ℤ)) ((c / c.gcd (cubeDivisorRoot d) : ℕ) : ℤ) = e) ↔
      (cubeDivisorRoot d ^ 3 / d).Coprime (Q / d) ∧
        e.Coprime (Q / d) ∧ z.natAbs.Coprime (Q / d) ∧
          z.natAbs.Coprime ((c / c.gcd (cubeDivisorRoot d)) / e) :=
  raw_int_two_gcd_branch_iff hd hdQ he hep z

/-- Membership after both finite reindexings gives the original support
and all four coprimality conditions in both directions. -/
theorem raw_int_two_gcd_branch_image_mem_iff {Q d p e : ℕ}
    (hd : 0 < d) (hdQ : d ∣ Q) (he : 0 < e) (hep : e ∣ p)
    (S : Finset ℤ) (z : ℤ) :
    z ∈ (((S.filter (fun h => Int.gcd (h ^ 3) (Q : ℤ) = d)).image
        (fun h => h / (cubeDivisorRoot d : ℤ))).filter
          (fun u => Int.gcd u (p : ℤ) = e)).image (fun u => u / (e : ℤ)) ↔
      (cubeDivisorRoot d : ℤ) * ((e : ℤ) * z) ∈ S ∧
        (cubeDivisorRoot d ^ 3 / d).Coprime (Q / d) ∧
          e.Coprime (Q / d) ∧ z.natAbs.Coprime (Q / d) ∧ z.natAbs.Coprime (p / e) := by
  rw [raw_periodic_int_gcd_branch_image_mem_iff he hep,
    raw_int_gcd_branch_image_mem_iff hd hdQ]
  simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.coprime_mul_iff_left, and_assoc]

/-- The original finite sum is partitioned by both actual gcd values.
The periodic modulus depends on the first divisor d exactly as in the
manuscript; no extra multiplicity or change-of-variable factor is present. -/
theorem raw_int_sum_two_gcd_branches {Q c : ℕ} (hQ : 0 < Q) (hc : 0 < c)
    (S : Finset ℤ) (F : ℤ → ℂ) :
    (∑ h ∈ S, F h) =
      ∑ d ∈ Q.divisors, ∑ e ∈ (c / c.gcd (cubeDivisorRoot d)).divisors,
        ∑ z ∈ (((S.filter (fun h => Int.gcd (h ^ 3) (Q : ℤ) = d)).image
            (fun h => h / (cubeDivisorRoot d : ℤ))).filter
              (fun u => Int.gcd u ((c / c.gcd (cubeDivisorRoot d) : ℕ) : ℤ) = e)).image
                (fun u => u / (e : ℤ)), F ((cubeDivisorRoot d : ℤ) * ((e : ℤ) * z)) := by
  rw [raw_int_sum_gcd_branches hQ S F]
  apply Finset.sum_congr rfl
  intro d _
  have hp : 0 < c / c.gcd (cubeDivisorRoot d) :=
    Nat.div_pos (Nat.gcd_le_left (cubeDivisorRoot d) hc)
      (Nat.gcd_pos_of_pos_left (cubeDivisorRoot d) hc)
  exact raw_periodic_int_sum_gcd_branches hp
    ((S.filter (fun h => Int.gcd (h ^ 3) (Q : ℤ) = d)).image
      (fun h => h / (cubeDivisorRoot d : ℤ)))
    (fun u => F ((cubeDivisorRoot d : ℤ) * u))

#print axioms raw_periodic_int_gcd_branch_iff
#print axioms raw_periodic_int_gcd_branch_dvd
#print axioms raw_periodic_int_gcd_branch_reconstruct
#print axioms raw_periodic_int_gcd_branch_quotient_conditions
#print axioms raw_periodic_int_gcd_branch_exists_iff
#print axioms raw_periodic_int_gcd_branch_image_mem_iff
#print axioms raw_periodic_int_gcd_branch_sum
#print axioms raw_periodic_int_sum_gcd_branches
#print axioms raw_int_two_gcd_branch_iff
#print axioms raw_int_two_gcd_branch_lcm_iff
#print axioms raw_original_two_gcd_branch_iff
#print axioms raw_int_two_gcd_branch_image_mem_iff
#print axioms raw_int_sum_two_gcd_branches

end EllipticFirstMoment
