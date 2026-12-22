import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.UniqueFactorizationDomain.Finite
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Counting actual ideal divisors

The finite sets below consist of ideals of a Dedekind domain which divide
the indicated nonzero ideal.  The estimates use actual ideal divisibility
and prime ideal factorization, rather than an abstract family of labels.
-/

namespace EllipticFirstMoment

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

noncomputable def idealDivisors (I : Ideal R) (hI : I ≠ 0) : Finset (Ideal R) := by
  classical
  letI := UniqueFactorizationMonoid.fintypeSubtypeDvd I hI
  exact Finset.univ.image (fun J : {J : Ideal R // J ∣ I} => J.val)

theorem mem_idealDivisors {I J : Ideal R} (hI : I ≠ 0) :
    J ∈ idealDivisors I hI ↔ J ∣ I := by
  classical
  simp [idealDivisors]

noncomputable def idealDivisorCount (I : Ideal R) : ℕ := Nat.card {J : Ideal R // J ∣ I}

theorem idealDivisors_card (I : Ideal R) (hI : I ≠ 0) :
    (idealDivisors I hI).card = idealDivisorCount I := by
  classical
  let := UniqueFactorizationMonoid.fintypeSubtypeDvd I hI
  simp only [idealDivisors, Finset.card_image_of_injective _ Subtype.val_injective,
    Finset.card_univ, idealDivisorCount, Nat.card_eq_fintype_card]

theorem idealDivisors_one : idealDivisors (1 : Ideal R) one_ne_zero = {1} := by
  classical
  ext J
  simp only [mem_idealDivisors, Finset.mem_singleton, Ideal.dvd_iff_le, Ideal.one_eq_top]
  exact top_le_iff

theorem idealDivisors_mul_card_le (I J : Ideal R) (hI : I ≠ 0) (hJ : J ≠ 0) :
    (idealDivisors (I * J) (mul_ne_zero hI hJ)).card ≤
      (idealDivisors I hI).card * (idealDivisors J hJ).card := by
  classical
  have hsub : idealDivisors (I * J) (mul_ne_zero hI hJ) ⊆
      ((idealDivisors I hI) ×ˢ (idealDivisors J hJ)).image (fun K => K.1 * K.2) := by
    intro K hK
    obtain ⟨K₁, K₂, h₁, h₂, hK⟩ :=
      exists_dvd_and_dvd_of_dvd_mul ((mem_idealDivisors _).mp hK)
    apply Finset.mem_image.mpr
    exact ⟨(K₁, K₂), Finset.mem_product.mpr
      ⟨(mem_idealDivisors hI).mpr h₁, (mem_idealDivisors hJ).mpr h₂⟩, hK.symm⟩
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ((idealDivisors I hI) ×ˢ (idealDivisors J hJ)).card := Finset.card_image_le
    _ = _ := Finset.card_product _ _

theorem idealDivisors_prime_pow_card_le (P : Ideal R) (hP : Prime P) (e : ℕ) :
    (idealDivisors (P ^ e) (pow_ne_zero e hP.ne_zero)).card ≤ e + 1 := by
  classical
  have hsub : idealDivisors (P ^ e) (pow_ne_zero e hP.ne_zero) ⊆
      (Finset.range (e + 1)).image (fun k => P ^ k) := by
    intro I hI
    obtain ⟨k, hk, hIK⟩ := (dvd_prime_pow hP e).mp ((mem_idealDivisors _).mp hI)
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega),
      (associated_iff_eq.mp hIK).symm⟩
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (Finset.range (e + 1)).card := Finset.card_image_le
    _ = _ := Finset.card_range _

theorem idealDivisors_prod_card_le {ι : Type*} (s : Finset ι) (f : ι → Ideal R)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    idealDivisorCount (∏ i ∈ s, f i) ≤ ∏ i ∈ s, idealDivisorCount (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    rw [← idealDivisors_card 1 one_ne_zero, idealDivisors_one]
    simp
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha]
    calc
      _ ≤ idealDivisorCount (f a) * idealDivisorCount (∏ i ∈ s, f i) := by
        simpa only [idealDivisors_card] using
          idealDivisors_mul_card_le (f a) (∏ i ∈ s, f i) hfa (Finset.prod_ne_zero_iff.mpr hfs)
      _ ≤ idealDivisorCount (f a) * ∏ i ∈ s, idealDivisorCount (f i) :=
        Nat.mul_le_mul_left _ (ih hfs)
      _ = _ := by rw [Finset.prod_insert ha]

theorem nat_mul_add_one_le_pow (e k : ℕ) : e * k + 1 ≤ (k + 1) ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    calc
      (e + 1) * k + 1 ≤ (e + 1) * k + 1 + e * k * k := Nat.le_add_right _ _
      _ = (e * k + 1) * (k + 1) := by ring
      _ ≤ (k + 1) ^ e * (k + 1) := Nat.mul_le_mul_right _ ih
      _ = (k + 1) ^ (e + 1) := (pow_succ _ _).symm

/-- A product of prime ideals with total ramification at most `d` has at most
`(k+1)^d` ideal divisors after taking the `k`th power. -/
theorem idealDivisorCount_pow_prime_prod_le (s : Finset (Ideal R)) (e : Ideal R → ℕ)
    (hprime : ∀ P ∈ s, Prime P) (k : ℕ) :
    idealDivisorCount ((∏ P ∈ s, P ^ e P) ^ k) ≤ (k + 1) ^ (∑ P ∈ s, e P) := by
  classical
  have hne (P : Ideal R) (hP : P ∈ s) : P ^ (e P * k) ≠ 0 :=
    pow_ne_zero _ (hprime P hP).ne_zero
  rw [← Finset.prod_pow]
  simp_rw [← pow_mul]
  calc
    _ ≤ ∏ P ∈ s, idealDivisorCount (P ^ (e P * k)) :=
      idealDivisors_prod_card_le s (fun P => P ^ (e P * k)) hne
    _ ≤ ∏ P ∈ s, (e P * k + 1) := by
      apply Finset.prod_le_prod
      intro P hP
      simpa only [idealDivisors_card] using
        idealDivisors_prime_pow_card_le P (hprime P hP) (e P * k)
    _ ≤ ∏ P ∈ s, (k + 1) ^ e P :=
      Finset.prod_le_prod (fun P _ => nat_mul_add_one_le_pow (e P) k)
    _ = (k + 1) ^ (∑ P ∈ s, e P) := Finset.prod_pow_eq_pow_sum s (fun P => e P) (k + 1)

omit [IsDedekindDomain R] in
theorem span_natCast_prime_factorization (n : ℕ) (hn : n ≠ 0) :
    Ideal.span {(n : R)} =
      ∏ p ∈ n.primeFactors, (Ideal.span {(p : R)}) ^ n.factorization p := by
  have h := congrArg (fun m : ℕ => Ideal.span {(m : R)})
    (Nat.prod_primeFactors_pow_factorization hn)
  simpa only [Nat.cast_prod, Nat.cast_pow, ← Ideal.prod_span_singleton,
    ← Ideal.span_singleton_pow] using h

/-- Local bounds for rational prime powers multiply into the ordinary divisor function.
The hypothesis is proved from ramification in the next module. -/
theorem idealDivisorCount_natCast_le_of_prime_pow [CharZero R] (d : ℕ)
    (hlocal : ∀ p : ℕ, p.Prime → ∀ k : ℕ,
      idealDivisorCount ((Ideal.span {(p : R)}) ^ k) ≤ (k + 1) ^ d)
    (n : ℕ) (hn : n ≠ 0) :
    idealDivisorCount (Ideal.span {(n : R)}) ≤ n.divisors.card ^ d := by
  classical
  have hne (p : ℕ) (hp : p ∈ n.primeFactors) :
      (Ideal.span {(p : R)}) ^ n.factorization p ≠ 0 := by
    apply pow_ne_zero
    change Ideal.span {(p : R)} ≠ ⊥
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [span_natCast_prime_factorization n hn]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, idealDivisorCount ((Ideal.span {(p : R)}) ^ n.factorization p) :=
      idealDivisors_prod_card_le _ _ hne
    _ ≤ ∏ p ∈ n.primeFactors, (n.factorization p + 1) ^ d :=
      Finset.prod_le_prod (fun p hp => hlocal p (Nat.prime_of_mem_primeFactors hp) _)
    _ = (∏ p ∈ n.primeFactors, (n.factorization p + 1)) ^ d := Finset.prod_pow _ _ _
    _ = n.divisors.card ^ d := by rw [Nat.card_divisors hn]

end EllipticFirstMoment
