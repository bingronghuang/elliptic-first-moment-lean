import EllipticFirstMoment.RawJointFourierBound
import EllipticFirstMoment.CubeDivisorRootSum

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# The actual frequency/gcd interchange for the central contour sum

The gcd set is the finite union of the divisors of c*n^2 over the
original positive frequencies. Each fixed-g support has every actual
character at c*n^2/g and precisely the original divisibility filter.
The exact identity returns the small-g sum to the original order
n,g,e,xi,psi,chi. No new estimate is assumed during this reindexing.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment.RawJoint

open scoped BigOperators Classical SchwartzMap

noncomputable def frequencySupport (c g : ℕ) (N : Finset ℕ+) :
    Finset (Σ n : ℕ, DirichletCharacter ℂ (c * n ^ 2 / g)) :=
  ((N.image (fun n : ℕ+ => (n : ℕ))).filter (fun n : ℕ => g ∣ c * n ^ 2)).sigma
    (fun n => (Finset.univ : Finset (DirichletCharacter ℂ (c * n ^ 2 / g))))

theorem frequencySupport_spec {c g : ℕ} {N : Finset ℕ+}
    {x : Σ n : ℕ, DirichletCharacter ℂ (c * n ^ 2 / g)}
    (hx : x ∈ frequencySupport c g N) :
    0 < x.1 ∧ g ∣ c * x.1 ^ 2 := by
  obtain ⟨hn, hd⟩ := Finset.mem_filter.mp (Finset.mem_sigma.mp hx).1
  obtain ⟨n, hn, heq⟩ := Finset.mem_image.mp hn
  exact ⟨heq ▸ n.pos, hd⟩

noncomputable def gcdSupport (c : ℕ) (N : Finset ℕ+) : Finset ℕ :=
  N.biUnion (fun n => (c * (n : ℕ) ^ 2).divisors)

theorem gcdSupport_pos {c : ℕ} {N : Finset ℕ+} {g : ℕ}
    (hg : g ∈ gcdSupport c N) : 0 < g := by
  obtain ⟨n, hn, hg⟩ := Finset.mem_biUnion.mp hg
  exact Nat.pos_of_mem_divisors hg

theorem sum_frequencySupport (c g : ℕ) (N : Finset ℕ+)
    (F : (Σ n : ℕ, DirichletCharacter ℂ (c * n ^ 2 / g)) → ℂ) :
    (∑ x ∈ frequencySupport c g N, F x) =
      ∑ n ∈ N, if g ∣ c * (n : ℕ) ^ 2 then
        ∑ χ : DirichletCharacter ℂ (c * (n : ℕ) ^ 2 / g), F ⟨(n : ℕ), χ⟩ else 0 := by
  unfold frequencySupport
  rw [Finset.sum_sigma, Finset.sum_filter, Finset.sum_image]
  intro a ha b hb hab
  exact PNat.coe_injective hab

/-- One original n,g branch, with every actual Fourier datum and chi. -/
noncomputable def fixedGFrequencyTerm {c : ℕ} [NeZero c] (g n : ℕ)
    (G : ZMod c → ZMod c → ℂ) (w : 𝓢(ℝ × ℝ, ℂ)) (X Y H P K : ℝ)
    (neg : Bool) (ε : ℤ) (b : ℕ → ℂ) (R : Finset ℕ) : ℂ :=
  ∑ l : FixedGFourierDatum c g, by
    letI : NeZero (c / c.gcd (cubeDivisorRoot g)) :=
      ⟨(raw_periodic_reduced_period_pos c (cubeDivisorRoot g)).ne'⟩
    letI : NeZero (c / c.gcd (cubeDivisorRoot g) / l.1.val) := ⟨(divisorQuotient_pos l.1).ne'⟩
    exact ∑ χ : DirichletCharacter ℂ (c * n ^ 2 / g),
      originalCentralComponent G l.2.1 l.2.2 l.1.val w X Y H P K neg ε b R ⟨n, χ⟩

theorem fixedGCentralBlock_eq_frequency_sum {c : ℕ} [NeZero c] (g : ℕ)
    (G : ZMod c → ZMod c → ℂ) (w : 𝓢(ℝ × ℝ, ℂ)) (X Y H P K : ℝ)
    (neg : Bool) (ε : ℤ) (b : ℕ → ℂ) (R : Finset ℕ) (N : Finset ℕ+) :
    fixedGCentralBlock G w X Y H P K neg ε b R (frequencySupport c g N) =
      ∑ n ∈ N, if g ∣ c * (n : ℕ) ^ 2 then
        fixedGFrequencyTerm g n G w X Y H P K neg ε b R else 0 := by
  unfold fixedGCentralBlock
  simp_rw [sum_frequencySupport]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hd : g ∣ c * (n : ℕ) ^ 2
  · simp only [hd, if_true, fixedGFrequencyTerm]
  · simp only [hd, if_false, Finset.sum_const_zero]

/-- The actual small-g central block, after grouping its finite sum by g. -/
noncomputable def smallGCentralBlock {c : ℕ} [NeZero c]
    (G : ZMod c → ZMod c → ℂ) (w : 𝓢(ℝ × ℝ, ℂ)) (X Y H P K J : ℝ)
    (neg : Bool) (ε : ℤ) (b : ℕ → ℂ) (R : Finset ℕ) (N : Finset ℕ+) : ℂ :=
  ∑ g ∈ (gcdSupport c N).filter (fun g => (cubeDivisorRoot g : ℝ) ≤ J),
    fixedGCentralBlock G w X Y H P K neg ε b R (frequencySupport c g N)

/-- Exact return to the original n,g order, with its actual divisor set
and cutoff. Every central term retains e,xi,psi,chi unchanged. -/
theorem smallGCentralBlock_eq_original_order {c : ℕ} [NeZero c]
    (G : ZMod c → ZMod c → ℂ) (w : 𝓢(ℝ × ℝ, ℂ)) (X Y H P K J : ℝ)
    (neg : Bool) (ε : ℤ) (b : ℕ → ℂ) (R : Finset ℕ) (N : Finset ℕ+) :
    smallGCentralBlock G w X Y H P K J neg ε b R N =
      ∑ n ∈ N, ∑ g ∈ (c * (n : ℕ) ^ 2).divisors with (cubeDivisorRoot g : ℝ) ≤ J,
        fixedGFrequencyTerm g n G w X Y H P K neg ε b R := by
  unfold smallGCentralBlock
  simp_rw [fixedGCentralBlock_eq_frequency_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  rw [← Finset.sum_filter]
  have hsets :
      ((gcdSupport c N).filter (fun g => (cubeDivisorRoot g : ℝ) ≤ J)).filter
        (fun g => g ∣ c * (n : ℕ) ^ 2) =
      (c * (n : ℕ) ^ 2).divisors.filter (fun g => (cubeDivisorRoot g : ℝ) ≤ J) := by
    ext g
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hg, hJ⟩, hdiv⟩
      exact ⟨Nat.mem_divisors.mpr ⟨hdiv, (Nat.mul_pos (NeZero.pos c) (pow_pos n.pos 2)).ne'⟩, hJ⟩
    · rintro ⟨hg, hJ⟩
      exact ⟨⟨Finset.mem_biUnion.mpr ⟨n, hn, hg⟩, hJ⟩, Nat.dvd_of_mem_divisors hg⟩
  rw [hsets]

#print axioms frequencySupport
#print axioms frequencySupport_spec
#print axioms gcdSupport
#print axioms gcdSupport_pos
#print axioms sum_frequencySupport
#print axioms fixedGFrequencyTerm
#print axioms fixedGCentralBlock_eq_frequency_sum
#print axioms smallGCentralBlock
#print axioms smallGCentralBlock_eq_original_order

end EllipticFirstMoment.RawJoint
