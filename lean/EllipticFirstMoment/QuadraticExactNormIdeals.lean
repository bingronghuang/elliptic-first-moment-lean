import EllipticFirstMoment.QuadraticIdealCounting
import EllipticFirstMoment.QuadraticIdealNorm
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Set.Card

set_option autoImplicit false

/-! # The sharp count of actual ideals of prescribed norm in degree at most two

The finite set consists of ideals with the specified absolute norm. The proof
uses the actual primes above a rational prime and their positive inertia
degrees, followed by coprime splitting of actual ideals. No ideal-counting
estimate is an input. This new module is excluded from the current audit and
has not yet passed verification.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

section FiniteNormSet

variable (S : Type*) [CommRing S] [IsDedekindDomain S] [Ring.HasFiniteQuotients S]

noncomputable def idealsOfAbsNorm (n : ℕ) : Finset (Ideal S) :=
  (Ring.HasFiniteQuotients.finite_absNorm_eq (S := S) n).toFinset

@[simp]
theorem mem_idealsOfAbsNorm (n : ℕ) (I : Ideal S) :
    I ∈ idealsOfAbsNorm S n ↔ I.absNorm = n := by
  simp only [idealsOfAbsNorm, Set.Finite.mem_toFinset, Set.mem_setOf_eq]

theorem idealsOfAbsNorm_card (n : ℕ) :
    (idealsOfAbsNorm S n).card = Nat.card {I : Ideal S // I.absNorm = n} := by
  change (Ring.HasFiniteQuotients.finite_absNorm_eq (S := S) n).toFinset.card =
    ({I : Ideal S | I.absNorm = n} : Set (Ideal S)).ncard
  exact (Set.ncard_eq_toFinset_card _ _).symm

theorem idealsOfAbsNorm_one : idealsOfAbsNorm S 1 = {⊤} := by
  ext I
  simp only [mem_idealsOfAbsNorm, Finset.mem_singleton, Ideal.absNorm_eq_one_iff]

theorem ideal_dvd_span_of_absNorm_eq {n : ℕ} {I : Ideal S} (hI : I.absNorm = n) :
    I ∣ Ideal.span {(n : S)} := by
  apply Ideal.dvd_iff_le.mpr
  simpa only [hI] using Ideal.span_singleton_absNorm_le I

end FiniteNormSet

section FiniteFreeOrder

variable {S : Type*} [CommRing S] [IsDedekindDomain S]
  [Module.Finite ℤ S] [Module.Free ℤ S] [CharZero S]

local instance : Ring.HasFiniteQuotients S := Ring.HasFiniteQuotients.of_module_finite ℤ S

/-- For coprime prescribed factors, divisibility by the corresponding powers
and the product of the norms determine both norms exactly. -/
private theorem norm_factors_eq_of_coprime {m n a b d : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hmn : m.Coprime n)
    (hab : a * b = m * n) (ha : a ∣ m ^ d) (hb : b ∣ n ^ d) :
    a = m ∧ b = n := by
  have ham : a ∣ m := ((hmn.pow_left d).of_dvd_left ha).dvd_of_dvd_mul_right
    (by rw [← hab]; exact dvd_mul_right a b)
  have hbn : b ∣ n := ((hmn.symm.pow_left d).of_dvd_left hb).dvd_of_dvd_mul_left
    (by rw [← hab]; exact dvd_mul_left b a)
  have hamle : a ≤ m := Nat.le_of_dvd hm ham
  have hbnle : b ≤ n := Nat.le_of_dvd hn hbn
  have ham' : a = m := by
    apply le_antisymm hamle
    by_contra h
    have hlt : a * b < m * n :=
      (Nat.mul_le_mul_left a hbnle).trans_lt
        (Nat.mul_lt_mul_of_pos_right (lt_of_not_ge h) hn)
    omega
  refine ⟨ham', ?_⟩
  rw [ham'] at hab
  exact mul_left_cancel₀ hm.ne' hab

/-- Every actual ideal of norm `m*n`, with `m,n` coprime and positive,
is a product of actual ideals of norms `m` and `n`. -/
theorem ideal_absNorm_coprime_split {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmn : m.Coprime n) (I : Ideal S) (hI : I.absNorm = m * n) :
    ∃ J K : Ideal S, J.absNorm = m ∧ K.absNorm = n ∧ I = J * K := by
  have hdiv : I ∣ Ideal.span {(m : S)} * Ideal.span {(n : S)} := by
    simpa only [Nat.cast_mul, Ideal.span_singleton_mul_span_singleton] using
      ideal_dvd_span_of_absNorm_eq S hI
  obtain ⟨J, K, hJ, hK, hJK⟩ := exists_dvd_and_dvd_of_dvd_mul hdiv
  have hJnorm : J.absNorm ∣ m ^ Module.finrank ℤ S := by
    simpa only [Ideal.absNorm_span_natCast] using map_dvd Ideal.absNorm hJ
  have hKnorm : K.absNorm ∣ n ^ Module.finrank ℤ S := by
    simpa only [Ideal.absNorm_span_natCast] using map_dvd Ideal.absNorm hK
  have hprod : J.absNorm * K.absNorm = m * n := by
    rw [← map_mul, ← hJK]
    exact hI
  obtain ⟨hJ', hK'⟩ := norm_factors_eq_of_coprime hm hn hmn hprod hJnorm hKnorm
  exact ⟨J, K, hJ', hK', hJK⟩

theorem idealsOfAbsNorm_mul_card_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmn : m.Coprime n) :
    (idealsOfAbsNorm S (m * n)).card ≤
      (idealsOfAbsNorm S m).card * (idealsOfAbsNorm S n).card := by
  classical
  have hsub : idealsOfAbsNorm S (m * n) ⊆
      ((idealsOfAbsNorm S m) ×ˢ (idealsOfAbsNorm S n)).image
        (fun JK : Ideal S × Ideal S => JK.1 * JK.2) := by
    intro I hI
    obtain ⟨J, K, hJ, hK, hJK⟩ := ideal_absNorm_coprime_split hm hn hmn I
      ((mem_idealsOfAbsNorm S _ _).mp hI)
    exact Finset.mem_image.mpr ⟨(J, K), Finset.mem_product.mpr
      ⟨(mem_idealsOfAbsNorm S _ _).mpr hJ,
        (mem_idealsOfAbsNorm S _ _).mpr hK⟩, hJK.symm⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans_eq (Finset.card_product _ _))

/-- A rational prime has at most two prime ideals above it in an order
whose actual integral-module rank is at most two. -/
theorem primesOver_natPrime_card_le_two
    (hdegree : Module.finrank ℤ S ≤ 2) (p : ℕ) (hp : p.Prime) :
    ((Ideal.span {(p : ℤ)}).primesOver S).ncard ≤ 2 := by
  classical
  let pZ : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  letI : pZ.IsMaximal :=
    (Ideal.irreducible_iff_isMaximal_span_singleton hpZ.ne_zero).mp hpZ.irreducible
  have hsum := Ideal.sum_ramification_inertia_eq_finrank pZ S
  have hpos (P : pZ.primesOver S) :
      1 ≤ P.val.ramificationIdx ℤ * P.val.inertiaDeg ℤ := by
    exact Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_pos (Ideal.ramificationIdx_pos (R := ℤ) (q := P.val))
        (Ideal.inertiaDeg_pos P.val ℤ)).ne'
  change (pZ.primesOver S).ncard ≤ 2
  calc
    _ = Fintype.card (pZ.primesOver S) := by
      exact (Set.fintypeCard_eq_ncard _).symm
    _ = ∑ P : pZ.primesOver S, 1 := by simp
    _ ≤ ∑ P : pZ.primesOver S, P.val.ramificationIdx ℤ * P.val.inertiaDeg ℤ :=
      Finset.sum_le_sum (fun P _ => hpos P)
    _ = Module.finrank ℤ S := hsum
    _ ≤ 2 := hdegree

set_option maxHeartbeats 800000 in
/-- The norm constraint removes one exponent from the two-prime allocation.
The ideals counted here are the actual norm fiber, not an auxiliary set of labels. -/
theorem idealsOfAbsNorm_prime_pow_card_le
    (hdegree : Module.finrank ℤ S ≤ 2) (p : ℕ) (hp : p.Prime) (k : ℕ) :
    (idealsOfAbsNorm S (p ^ k)).card ≤ k + 1 := by
  classical
  let pZ : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  letI : pZ.IsMaximal :=
    (Ideal.irreducible_iff_isMaximal_span_singleton hpZ.ne_zero).mp hpZ.irreducible
  have hpZ0 : pZ ≠ 0 := by
    change Ideal.span {(p : ℤ)} ≠ ⊥
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact hpZ.ne_zero
  let t : Finset (Ideal S) := (pZ.primesOver S).toFinset
  have htcard : t.card ≤ 2 := by
    change (pZ.primesOver S).toFinset.card ≤ 2
    rw [← Set.ncard_eq_toFinset_card']
    exact primesOver_natPrime_card_le_two hdegree p hp
  have hprime (P : Ideal S) (hP : P ∈ t) : Prime P :=
    Ideal.prime_of_mem_primesOver hpZ0 (Set.mem_toFinset.mp hP)
  have hnorm (P : Ideal S) (hP : P ∈ t) :
      p ^ P.inertiaDeg ℤ = P.absNorm := by
    have hmem : P ∈ pZ.primesOver S := Set.mem_toFinset.mp hP
    letI : P.IsPrime := hmem.1
    letI : P.LiesOver pZ := hmem.2
    exact Ideal.pow_inertiaDeg p P
  have hfpos (P : Ideal S) (hP : P ∈ t) : 0 < P.inertiaDeg ℤ := by
    letI : P.IsPrime := (Set.mem_toFinset.mp hP).1
    exact Ideal.inertiaDeg_pos P ℤ
  have hfac : Ideal.span {(p : S)} = ∏ P ∈ t, P ^ P.ramificationIdx ℤ := by
    simpa only [pZ, t, Ideal.map_span, Set.image_singleton, map_natCast] using
      (Ideal.map_algebraMap_eq_finsetProd_pow (R := S) hpZ0)
  have hdiv (I : Ideal S) (hI : I ∈ idealsOfAbsNorm S (p ^ k)) :
      I ∣ (Ideal.span {(p : S)}) ^ k := by
    simpa only [Nat.cast_pow, ← Ideal.span_singleton_pow] using
      ideal_dvd_span_of_absNorm_eq S ((mem_idealsOfAbsNorm S _ _).mp hI)
  have hcases : t.card = 0 ∨ t.card = 1 ∨ t.card = 2 := by omega
  rcases hcases with ht | ht | ht
  · have ht0 : t = ∅ := Finset.card_eq_zero.mp ht
    have hspan : Ideal.span {(p : S)} = 1 := by simpa only [ht0, Finset.prod_empty] using hfac
    have hsub : idealsOfAbsNorm S (p ^ k) ⊆ {1} := by
      intro I hI
      have hd : I ∣ 1 := by simpa only [hspan, one_pow] using hdiv I hI
      have hi : I = 1 := by
        rw [Ideal.one_eq_top] at hd ⊢
        apply le_antisymm le_top
        exact Ideal.dvd_iff_le.mp hd
      exact Finset.mem_singleton.mpr hi
    exact (Finset.card_le_card hsub).trans (by simp)
  · obtain ⟨P, htP⟩ := Finset.card_eq_one.mp ht
    have hPt : P ∈ t := by rw [htP]; exact Finset.mem_singleton_self P
    have hspan : Ideal.span {(p : S)} = P ^ P.ramificationIdx ℤ := by
      simpa only [htP, Finset.prod_singleton] using hfac
    have hsub : idealsOfAbsNorm S (p ^ k) ⊆
        (Finset.range (k + 1)).image (fun a : ℕ => P ^ a) := by
      intro I hI
      have hd : I ∣ P ^ (P.ramificationIdx ℤ * k) := by
        simpa only [hspan, ← pow_mul] using hdiv I hI
      obtain ⟨a, _ha, hIa⟩ := (dvd_prime_pow (hprime P hPt) _).mp hd
      have hIe : I = P ^ a := associated_iff_eq.mp hIa
      have he : P.inertiaDeg ℤ * a = k := by
        apply Nat.pow_right_injective hp.two_le
        calc
          p ^ (P.inertiaDeg ℤ * a) = (P ^ a).absNorm := by
            rw [map_pow, ← hnorm P hPt, pow_mul]
          _ = p ^ k := hIe ▸ (mem_idealsOfAbsNorm S _ _).mp hI
      have hak : a ≤ k := by
        have hle := Nat.le_mul_of_pos_left a (hfpos P hPt)
        omega
      exact Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr (by omega), hIe.symm⟩
    exact (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans_eq (Finset.card_range _))
  · obtain ⟨P, Q, hPQ, htPQ⟩ := Finset.card_eq_two.mp ht
    have hPt : P ∈ t := by rw [htPQ]; simp
    have hQt : Q ∈ t := by rw [htPQ]; simp
    have hspan : Ideal.span {(p : S)} =
        P ^ P.ramificationIdx ℤ * Q ^ Q.ramificationIdx ℤ := by
      simpa only [htPQ, Finset.prod_pair hPQ] using hfac
    let F : ℕ → Ideal S := fun a =>
      P ^ a * Q ^ ((k - P.inertiaDeg ℤ * a) / Q.inertiaDeg ℤ)
    have hsub : idealsOfAbsNorm S (p ^ k) ⊆ (Finset.range (k + 1)).image F := by
      intro I hI
      have hd : I ∣ P ^ (P.ramificationIdx ℤ * k) *
          Q ^ (Q.ramificationIdx ℤ * k) := by
        simpa only [hspan, mul_pow, ← pow_mul] using hdiv I hI
      obtain ⟨J, K, hJ, hK, hJK⟩ := exists_dvd_and_dvd_of_dvd_mul hd
      obtain ⟨a, _ha, hJa⟩ := (dvd_prime_pow (hprime P hPt) _).mp hJ
      obtain ⟨b, _hb, hKb⟩ := (dvd_prime_pow (hprime Q hQt) _).mp hK
      have hIe : I = P ^ a * Q ^ b := by
        rw [hJK, associated_iff_eq.mp hJa, associated_iff_eq.mp hKb]
      have he : P.inertiaDeg ℤ * a + Q.inertiaDeg ℤ * b = k := by
        apply Nat.pow_right_injective hp.two_le
        calc
          p ^ (P.inertiaDeg ℤ * a + Q.inertiaDeg ℤ * b) =
              (P ^ a * Q ^ b).absNorm := by
            rw [map_mul, map_pow, map_pow, ← hnorm P hPt, ← hnorm Q hQt,
              pow_add, pow_mul, pow_mul]
          _ = p ^ k := hIe ▸ (mem_idealsOfAbsNorm S _ _).mp hI
      have hak : a ≤ k := by
        have hle := Nat.le_mul_of_pos_left a (hfpos P hPt)
        omega
      have hbexact : (k - P.inertiaDeg ℤ * a) / Q.inertiaDeg ℤ = b := by
        have hsub' : k - P.inertiaDeg ℤ * a = Q.inertiaDeg ℤ * b := by omega
        rw [hsub', Nat.mul_div_cancel_left b (hfpos Q hQt)]
      exact Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr (by omega), by
        dsimp only [F]
        rw [hbexact]
        exact hIe.symm⟩
    exact (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans_eq (Finset.card_range _))

/-- The sharp divisor bound for the complete prescribed-norm fiber in any
finite free Dedekind order of integral rank at most two. -/
theorem idealsOfAbsNorm_card_le_divisors
    (hdegree : Module.finrank ℤ S ≤ 2) (n : ℕ) (hn : 0 < n) :
    (idealsOfAbsNorm S n).card ≤ n.divisors.card := by
  have hall : ∀ n : ℕ, 0 < n → (idealsOfAbsNorm S n).card ≤ n.divisors.card := by
    apply Nat.recOnPrimeCoprime
    · intro hzero
      omega
    · intro p k hp _hpk
      have hτ : (p ^ k).divisors.card = k + 1 := by
        rw [← ArithmeticFunction.sigma_zero_apply]
        exact ArithmeticFunction.sigma_zero_apply_prime_pow hp
      rw [hτ]
      exact idealsOfAbsNorm_prime_pow_card_le hdegree p hp k
    · intro m n hm hn hmn hm' hn' _hmn
      calc
        _ ≤ (idealsOfAbsNorm S m).card * (idealsOfAbsNorm S n).card :=
          idealsOfAbsNorm_mul_card_le (by omega) (by omega) hmn
        _ ≤ m.divisors.card * n.divisors.card :=
          Nat.mul_le_mul (hm' (by omega)) (hn' (by omega))
        _ = (m * n).divisors.card := hmn.card_divisors_mul.symm
  exact hall n hn

theorem natCard_ideals_absNorm_eq_le_divisors
    (hdegree : Module.finrank ℤ S ≤ 2) (n : ℕ) (hn : 0 < n) :
    Nat.card {I : Ideal S // I.absNorm = n} ≤ n.divisors.card := by
  rw [← idealsOfAbsNorm_card S n]
  exact idealsOfAbsNorm_card_le_divisors hdegree n hn

theorem finite_ideals_absNorm_eq_card_le_divisors
    (hdegree : Module.finrank ℤ S ≤ 2) (n : ℕ) (hn : 0 < n)
    (s : Finset (Ideal S)) (hs : ∀ I ∈ s, I.absNorm = n) :
    s.card ≤ n.divisors.card := by
  have hsub : s ⊆ idealsOfAbsNorm S n :=
    fun I hI => (mem_idealsOfAbsNorm S n I).mpr (hs I hI)
  exact (Finset.card_le_card hsub).trans (idealsOfAbsNorm_card_le_divisors hdegree n hn)

end FiniteFreeOrder

/-- In particular this counts all actual integral ideals of a number field
of degree at most two. No presentation of the field or splitting law is assumed. -/
theorem numberField_natCard_ideals_absNorm_eq_le_divisors
    (K : Type*) [Field K] [NumberField K] (hdegree : Module.finrank ℚ K ≤ 2)
    (n : ℕ) (hn : 0 < n) :
    Nat.card {I : Ideal (NumberField.RingOfIntegers K) // I.absNorm = n} ≤ n.divisors.card := by
  apply natCard_ideals_absNorm_eq_le_divisors
    (S := NumberField.RingOfIntegers K) _ n hn
  simpa only [NumberField.RingOfIntegers.rank] using hdegree

/-- The ideal image arising from the manuscript's actual norm equation has
at most `tau(108*|a|^3)` elements, with a constant independent of the quadratic order. -/
theorem tail_ideal_image_card_le_sharp {A B : ℤ}
    [IsDedekindDomain (QuadraticAlgebra ℤ A B)]
    (w : QuadraticAlgebra ℤ A B) {a ell : ℤ} (ha : a ≠ 0)
    (ht : w.trace = 0) (hn : w.norm = -3 * ell) (s : Finset (ℤ × ℤ))
    (hF : ∀ bq ∈ s, 4 * a ^ 3 + 27 * bq.1 ^ 2 = ell * bq.2 ^ 2) :
    (s.image (fun bq => Ideal.span {tailElementInOrder w bq.1 bq.2})).card ≤
      (108 * a.natAbs ^ 3).divisors.card := by
  classical
  apply finite_ideals_absNorm_eq_card_le_divisors
    (S := QuadraticAlgebra ℤ A B)
    (by simpa only [QuadraticAlgebra.finrank_eq_two] using (le_rfl : (2 : ℕ) ≤ 2))
    (108 * a.natAbs ^ 3)
    (Nat.mul_pos (by norm_num) (pow_pos (Int.natAbs_pos.mpr ha) _))
  intro I hI
  obtain ⟨bq, hbq, rfl⟩ := Finset.mem_image.mp hI
  exact tail_principal_absNorm w ht hn (hF bq hbq)

#print axioms idealsOfAbsNorm
#print axioms mem_idealsOfAbsNorm
#print axioms idealsOfAbsNorm_card
#print axioms idealsOfAbsNorm_one
#print axioms ideal_dvd_span_of_absNorm_eq
#print axioms ideal_absNorm_coprime_split
#print axioms idealsOfAbsNorm_mul_card_le
#print axioms primesOver_natPrime_card_le_two
#print axioms idealsOfAbsNorm_prime_pow_card_le
#print axioms idealsOfAbsNorm_card_le_divisors
#print axioms natCard_ideals_absNorm_eq_le_divisors
#print axioms finite_ideals_absNorm_eq_card_le_divisors
#print axioms numberField_natCard_ideals_absNorm_eq_le_divisors
#print axioms tail_ideal_image_card_le_sharp

end EllipticFirstMoment
