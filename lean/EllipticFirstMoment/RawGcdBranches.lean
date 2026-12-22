import EllipticFirstMoment.CubeDivisorRoot
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Complex.Basic

set_option autoImplicit false

/-!
# Exact gcd branches of the signed cubic Fourier frequency

For Q = c*k^2, the manuscript writes d = gcd(h^3,Q), q = Q/d,
and d₀ = product p^(ceil(vₚ(d)/3)). This file proves both directions
of the resulting coprimality condition, including signed h, and reindexes
an arbitrary finite frequency sum without losing its original support.
No character estimate, moment bound or asymptotic input is assumed.

Development source outside batch 008; awaiting actual compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators

theorem cubeDivisorRoot_cube_dvd (d : ℕ) (hd : 0 < d) :
    d ∣ cubeDivisorRoot d ^ 3 :=
  (dvd_cube_iff_cubeDivisorRoot_dvd hd _).mpr dvd_rfl

/-- The exact gcd condition after h=d₀u; divisibility alone does not
justify the unit-character expansion. -/
theorem raw_nat_gcd_branch_iff {Q d : ℕ} (hd : 0 < d) (hdQ : d ∣ Q)
    (u : ℕ) :
    Nat.gcd ((cubeDivisorRoot d * u) ^ 3) Q = d ↔
      (cubeDivisorRoot d ^ 3 / d).Coprime (Q / d) ∧ u.Coprime (Q / d) := by
  have hroot := cubeDivisorRoot_cube_dvd d hd
  have hcube : (cubeDivisorRoot d * u) ^ 3 =
      d * ((cubeDivisorRoot d ^ 3 / d) * u ^ 3) := by
    calc
      _ = cubeDivisorRoot d ^ 3 * u ^ 3 := mul_pow _ _ _
      _ = (d * (cubeDivisorRoot d ^ 3 / d)) * u ^ 3 := by
        rw [Nat.mul_div_cancel' hroot]
      _ = _ := Nat.mul_assoc _ _ _
  have hgcd : Nat.gcd ((cubeDivisorRoot d * u) ^ 3) Q =
      d * Nat.gcd ((cubeDivisorRoot d ^ 3 / d) * u ^ 3) (Q / d) := by
    calc
      _ = Nat.gcd (d * ((cubeDivisorRoot d ^ 3 / d) * u ^ 3))
          (d * (Q / d)) := by rw [hcube, Nat.mul_div_cancel' hdQ]
      _ = _ := Nat.gcd_mul_left _ _ _
  rw [hgcd]
  have hcancel : d * Nat.gcd ((cubeDivisorRoot d ^ 3 / d) * u ^ 3) (Q / d) = d ↔
      (((cubeDivisorRoot d ^ 3 / d) * u ^ 3).Coprime (Q / d)) := by
    constructor
    · intro he
      apply Nat.coprime_iff_gcd_eq_one.mpr
      exact Nat.eq_of_mul_eq_mul_left hd (he.trans (Nat.mul_one d).symm)
    · intro hc
      rw [hc.gcd_eq_one, Nat.mul_one]
  rw [hcancel, Nat.coprime_mul_iff_left,
    Nat.coprime_pow_left_iff (by decide : 0 < (3 : ℕ))]

/-- Negative and positive Fourier frequencies satisfy the same exact
condition; only the magnitude enters the gcd. -/
theorem raw_int_gcd_branch_iff {Q d : ℕ} (hd : 0 < d) (hdQ : d ∣ Q)
    (u : ℤ) :
    Int.gcd (((cubeDivisorRoot d : ℤ) * u) ^ 3) (Q : ℤ) = d ↔
      (cubeDivisorRoot d ^ 3 / d).Coprime (Q / d) ∧ u.natAbs.Coprime (Q / d) := by
  simpa only [Int.gcd_def, Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast] using
    raw_nat_gcd_branch_iff hd hdQ u.natAbs

theorem raw_int_gcd_branch_root_dvd {Q d : ℕ} (hd : 0 < d) (h : ℤ)
    (hgcd : Int.gcd (h ^ 3) (Q : ℤ) = d) :
    (cubeDivisorRoot d : ℤ) ∣ h := by
  apply (int_dvd_cube_iff_cubeDivisorRoot_dvd hd h).mp
  have hh := Int.gcd_dvd_left (h ^ 3) (Q : ℤ)
  simpa only [hgcd] using hh

theorem raw_int_gcd_branch_reconstruct {Q d : ℕ} (hd : 0 < d) (h : ℤ)
    (hgcd : Int.gcd (h ^ 3) (Q : ℤ) = d) :
    (cubeDivisorRoot d : ℤ) * (h / (cubeDivisorRoot d : ℤ)) = h := by
  rw [mul_comm]
  exact Int.ediv_mul_cancel (raw_int_gcd_branch_root_dvd hd h hgcd)

/-- All hypotheses needed for the exact character branch are obtained
from the original gcd, instead of being supplied by the caller. -/
theorem raw_int_gcd_branch_quotient_conditions {Q d : ℕ}
    (hd : 0 < d) (hdQ : d ∣ Q) (h : ℤ)
    (hgcd : Int.gcd (h ^ 3) (Q : ℤ) = d) :
    (cubeDivisorRoot d ^ 3 / d).Coprime (Q / d) ∧
      (h / (cubeDivisorRoot d : ℤ)).natAbs.Coprime (Q / d) := by
  apply (raw_int_gcd_branch_iff hd hdQ _).mp
  rw [raw_int_gcd_branch_reconstruct hd h hgcd]
  exact hgcd

theorem raw_int_gcd_branch_exists_iff {Q d : ℕ}
    (hd : 0 < d) (hdQ : d ∣ Q) (h : ℤ) :
    Int.gcd (h ^ 3) (Q : ℤ) = d ↔
      ∃ u : ℤ, h = (cubeDivisorRoot d : ℤ) * u ∧
        (cubeDivisorRoot d ^ 3 / d).Coprime (Q / d) ∧ u.natAbs.Coprime (Q / d) := by
  constructor
  · intro hgcd
    exact ⟨h / (cubeDivisorRoot d : ℤ),
      (raw_int_gcd_branch_reconstruct hd h hgcd).symm,
      raw_int_gcd_branch_quotient_conditions hd hdQ h hgcd⟩
  · rintro ⟨u, rfl, ht, hu⟩
    exact (raw_int_gcd_branch_iff hd hdQ u).mpr ⟨ht, hu⟩

/-- Membership in the reindexed finite set is precisely the original
support together with the two required unit conditions. -/
theorem raw_int_gcd_branch_image_mem_iff {Q d : ℕ}
    (hd : 0 < d) (hdQ : d ∣ Q) (S : Finset ℤ) (u : ℤ) :
    u ∈ (S.filter (fun h => Int.gcd (h ^ 3) (Q : ℤ) = d)).image
        (fun h => h / (cubeDivisorRoot d : ℤ)) ↔
      (cubeDivisorRoot d : ℤ) * u ∈ S ∧
        (cubeDivisorRoot d ^ 3 / d).Coprime (Q / d) ∧ u.natAbs.Coprime (Q / d) := by
  constructor
  · intro hu
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hS, hgcd⟩ := Finset.mem_filter.mp hh
    refine ⟨?_, raw_int_gcd_branch_quotient_conditions hd hdQ h hgcd⟩
    rwa [raw_int_gcd_branch_reconstruct hd h hgcd]
  · rintro ⟨hS, ht, hu⟩
    refine Finset.mem_image.mpr ⟨(cubeDivisorRoot d : ℤ) * u,
      Finset.mem_filter.mpr ⟨hS, (raw_int_gcd_branch_iff hd hdQ u).mpr ⟨ht, hu⟩⟩, ?_⟩
    exact Int.mul_ediv_cancel_left u (Int.natCast_ne_zero.mpr (cubeDivisorRoot_pos d).ne')

/-- Exact finite reindexing of one branch. The image retains every
original cutoff or sign restriction in S. -/
theorem raw_int_gcd_branch_sum {Q d : ℕ} (hd : 0 < d)
    (S : Finset ℤ) (F : ℤ → ℂ) :
    (∑ h ∈ S.filter (fun h => Int.gcd (h ^ 3) (Q : ℤ) = d), F h) =
      ∑ u ∈ (S.filter (fun h => Int.gcd (h ^ 3) (Q : ℤ) = d)).image
          (fun h => h / (cubeDivisorRoot d : ℤ)), F ((cubeDivisorRoot d : ℤ) * u) := by
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro h hh
    rw [raw_int_gcd_branch_reconstruct hd h (Finset.mem_filter.mp hh).2]
  · intro h hh k hk he
    calc
      h = (cubeDivisorRoot d : ℤ) * (h / (cubeDivisorRoot d : ℤ)) :=
        (raw_int_gcd_branch_reconstruct hd h (Finset.mem_filter.mp hh).2).symm
      _ = (cubeDivisorRoot d : ℤ) * (k / (cubeDivisorRoot d : ℤ)) := congrArg _ he
      _ = k := raw_int_gcd_branch_reconstruct hd k (Finset.mem_filter.mp hk).2

/-- Partition every original frequency by its actual gcd with Q. -/
theorem raw_int_sum_gcd_branches {Q : ℕ} (hQ : 0 < Q)
    (S : Finset ℤ) (F : ℤ → ℂ) :
    (∑ h ∈ S, F h) =
      ∑ d ∈ Q.divisors,
        ∑ u ∈ (S.filter (fun h => Int.gcd (h ^ 3) (Q : ℤ) = d)).image
            (fun h => h / (cubeDivisorRoot d : ℤ)), F ((cubeDivisorRoot d : ℤ) * u) := by
  have hmaps : ∀ h ∈ S, Int.gcd (h ^ 3) (Q : ℤ) ∈ Q.divisors := by
    intro h _
    apply Nat.mem_divisors.mpr
    refine ⟨?_, hQ.ne'⟩
    simpa only [Int.gcd_def, Int.natAbs_natCast] using
      Nat.gcd_dvd_right (h ^ 3).natAbs Q
  calc
    _ = ∑ d ∈ Q.divisors,
        ∑ h ∈ S.filter (fun h => Int.gcd (h ^ 3) (Q : ℤ) = d), F h :=
      (Finset.sum_fiberwise_of_maps_to hmaps F).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      exact raw_int_gcd_branch_sum (Nat.pos_of_mem_divisors hd) S F

#print axioms cubeDivisorRoot_cube_dvd
#print axioms raw_nat_gcd_branch_iff
#print axioms raw_int_gcd_branch_iff
#print axioms raw_int_gcd_branch_root_dvd
#print axioms raw_int_gcd_branch_reconstruct
#print axioms raw_int_gcd_branch_quotient_conditions
#print axioms raw_int_gcd_branch_exists_iff
#print axioms raw_int_gcd_branch_image_mem_iff
#print axioms raw_int_gcd_branch_sum
#print axioms raw_int_sum_gcd_branches

end EllipticFirstMoment
