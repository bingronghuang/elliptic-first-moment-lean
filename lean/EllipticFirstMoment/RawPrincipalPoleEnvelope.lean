import EllipticFirstMoment.RawDyadicSummation

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Summing the actual nonstationary principal-pole envelopes

The cubic decay replaces the H length by (V*K^2)^((1+t)/3).
The small positive t is the permitted epsilon loss. The remaining K
exponents are positive in both terms of the pole bound, so the existing
Schwartz dyadic summation also covers essential K lengths below one.

Both sums are dominated by the already summable pair H^(-t)K^(-t).
There is no principal-pole estimate or H-summation assumption here.
Source awaiting root-controlled compilation and printed-axiom review.
-/

namespace EllipticFirstMoment

open scoped BigOperators

namespace RawPrincipalPole

private theorem le_one_add_cube {z : ℝ} (hz : 0 ≤ z) : z ≤ 1 + z ^ 3 := by
  by_cases h : z ≤ 1
  · nlinarith [pow_nonneg hz 3]
  · have hz1 : 1 ≤ z := (lt_of_not_ge h).le
    nlinarith [mul_nonneg hz (sub_nonneg.mpr hz1),
      mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hz1)]

/-- The proved cubic envelope supplies the effective H scale, with
an arbitrary small dyadic summability loss. -/
theorem h_envelope_le {t H V : ℝ} (ht : 0 < t) (htmax : t ≤ 1 / 4)
    (hH : 0 < H) (hV : 0 < V) :
    H / (1 + H ^ 3 / V) ^ 2 ≤ V ^ ((1 + t) / 3) * H ^ (-t) := by
  let L := V ^ (1 / 3 : ℝ)
  have hL : 0 < L := Real.rpow_pos_of_pos hV _
  have hLcube : L ^ 3 = V := by
    dsimp only [L]
    rw [← Real.rpow_mul_natCast hV.le]
    norm_num
  have hD : 1 ≤ 1 + H ^ 3 / V := by
    have hR : 0 ≤ H ^ 3 / V := by positivity
    linarith
  have hHD : H / L ≤ 1 + H ^ 3 / V := by
    calc
      _ ≤ 1 + (H / L) ^ 3 := le_one_add_cube (div_nonneg hH.le hL.le)
      _ = _ := by rw [div_pow, hLcube]
  have hK : (1 : ℝ) / 1 ≤ 1 + H ^ 3 / V := by simpa using hD
  have hh := RawDyadic.monomial_envelope_le
    (a := 1) (b := 0) (ε := t) (x := H) (y := 1) (H₀ := L) (K₀ := 1)
    (D := 1 + H ^ 3 / V) (J := 2)
    (by norm_num) (by norm_num) ht (by norm_num; linarith)
    hH (by norm_num) hL (by norm_num) hD hHD hK
  have hpower : L ^ (1 + t) = V ^ ((1 + t) / 3) := by
    dsimp only [L]
    rw [← Real.rpow_mul hV.le]
    congr 1
    ring
  simpa only [Real.rpow_one, Real.one_rpow, zero_add, mul_one, one_mul, hpower] using hh

/-- The two-variable pole monomial. V will be c*P and D will be the
original Schwartz denominator 1+A*H/(cP)+B*K/(cP). -/
noncomputable def envelope (a V D H K : ℝ) : ℝ :=
  H * K ^ a / (D ^ 4 * (1 + H ^ 3 / (V * K ^ 2)) ^ 2)

theorem envelope_le {t a V D H K K₀ : ℝ}
    (ht : 0 < t) (htmax : t ≤ 1 / 4)
    (hV : 0 < V) (hH : 0 < H) (hK : 0 < K) (hK₀ : 0 < K₀)
    (hD : 1 ≤ D) (hKD : K / K₀ ≤ D)
    (ha : 0 ≤ a + 2 * ((1 + t) / 3))
    (ha4 : a + 2 * ((1 + t) / 3) + 2 * t ≤ 4) :
    envelope a V D H K ≤
      V ^ ((1 + t) / 3) * K₀ ^ (a + 2 * ((1 + t) / 3) + t) *
        (H ^ (-t) * K ^ (-t)) := by
  let e := (1 + t) / 3
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hHbound := h_envelope_le ht htmax hH (mul_pos hV (pow_pos hK 2))
  have hKbound : K ^ (a + 2 * e) / D ^ 4 ≤
      K₀ ^ (a + 2 * e + t) * K ^ (-t) := by
    have hh := RawDyadic.monomial_envelope_le
      (a := 0) (b := a + 2 * e) (ε := t) (x := 1) (y := K)
      (H₀ := 1) (K₀ := K₀) (D := D) (J := 4)
      (by norm_num) ha ht (by simpa only [zero_add, Nat.cast_ofNat] using ha4)
      (by norm_num) hK (by norm_num) hK₀ hD (by simpa using hD) hKD
    simpa only [Real.one_rpow, zero_add, one_mul] using hh
  have hVpower : (V * K ^ 2) ^ e = V ^ e * K ^ (2 * e) := by
    rw [Real.mul_rpow hV.le (sq_nonneg K), ← Real.rpow_natCast_mul hK.le]
    norm_num
  have hmul : (V * K ^ 2) ^ e * H ^ (-t) * (K ^ a / D ^ 4) =
      (V ^ e * H ^ (-t)) * (K ^ (a + 2 * e) / D ^ 4) := by
    rw [hVpower, Real.rpow_add hK]
    ring
  calc
    _ = (H / (1 + H ^ 3 / (V * K ^ 2)) ^ 2) * (K ^ a / D ^ 4) := by
      unfold envelope
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ ((V * K ^ 2) ^ e * H ^ (-t)) * (K ^ a / D ^ 4) :=
      mul_le_mul_of_nonneg_right hHbound (by positivity)
    _ = (V ^ e * H ^ (-t)) * (K ^ (a + 2 * e) / D ^ 4) := hmul
    _ ≤ (V ^ e * H ^ (-t)) * (K₀ ^ (a + 2 * e + t) * K ^ (-t)) :=
      mul_le_mul_of_nonneg_left hKbound (by positivity)
    _ = _ := by dsimp only [e]; ring

/-- One constant supplies the genuine double summability and the
uniform bound for every finite set of H,K scales. -/
theorem envelope_summation {t : ℝ} (ht : 0 < t) (htmax : t ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ a V K₀ : ℝ, 0 < V → 0 < K₀ →
      0 ≤ a + 2 * ((1 + t) / 3) →
      a + 2 * ((1 + t) / 3) + 2 * t ≤ 4 →
      ∀ D : ℕ × ℕ → ℝ, (∀ p, 1 ≤ D p) →
        (∀ p, RawDyadic.length p.2 / K₀ ≤ D p) →
      Summable (fun p : ℕ × ℕ => envelope a V (D p) (RawDyadic.length p.1) (RawDyadic.length p.2)) ∧
      (∀ S : Finset (ℕ × ℕ),
        (∑ p ∈ S, envelope a V (D p) (RawDyadic.length p.1) (RawDyadic.length p.2)) ≤
          C * V ^ ((1 + t) / 3) * K₀ ^ (a + 2 * ((1 + t) / 3) + t)) ∧
      (∑' p : ℕ × ℕ, envelope a V (D p) (RawDyadic.length p.1) (RawDyadic.length p.2)) ≤
        C * V ^ ((1 + t) / 3) * K₀ ^ (a + 2 * ((1 + t) / 3) + t) := by
  let F : ℕ × ℕ → ℝ := fun p => RawDyadic.length p.1 ^ (-t) * RawDyadic.length p.2 ^ (-t)
  have hF : Summable F := RawDyadic.summable_length_pair ht
  have hF0 : ∀ p, 0 ≤ F p := fun p => by
    dsimp only [F]
    exact mul_nonneg (Real.rpow_nonneg (RawDyadic.length_pos _).le _)
      (Real.rpow_nonneg (RawDyadic.length_pos _).le _)
  have hsum0 : 0 ≤ ∑' p, F p := tsum_nonneg hF0
  refine ⟨1 + ∑' p, F p, by linarith, ?_⟩
  intro a V K₀ hV hK₀ ha ha4 D hD hKD
  let M := V ^ ((1 + t) / 3) * K₀ ^ (a + 2 * ((1 + t) / 3) + t)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hn (p : ℕ × ℕ) : 0 ≤ envelope a V (D p) (RawDyadic.length p.1) (RawDyadic.length p.2) := by
    have hDp : 0 < D p := zero_lt_one.trans_le (hD p)
    have hHp := RawDyadic.length_pos p.1
    have hKp := RawDyadic.length_pos p.2
    unfold envelope
    positivity
  have hp (p : ℕ × ℕ) : envelope a V (D p) (RawDyadic.length p.1) (RawDyadic.length p.2) ≤ M * F p :=
    envelope_le ht htmax hV (RawDyadic.length_pos _) (RawDyadic.length_pos _) hK₀
      (hD p) (hKD p) ha ha4
  have hs := Summable.of_nonneg_of_le hn hp (hF.mul_left M)
  have htotal : (∑' p : ℕ × ℕ, envelope a V (D p) (RawDyadic.length p.1) (RawDyadic.length p.2)) ≤
      (1 + ∑' p, F p) * V ^ ((1 + t) / 3) * K₀ ^ (a + 2 * ((1 + t) / 3) + t) := by
    calc
      _ ≤ ∑' p, M * F p := hs.tsum_le_tsum hp (hF.mul_left M)
      _ = M * ∑' p, F p := tsum_mul_left
      _ ≤ M * (1 + ∑' p, F p) := mul_le_mul_of_nonneg_left (by linarith) hM
      _ = _ := by dsimp only [M]; ring
  exact ⟨hs, fun S => (hs.sum_le_tsum S (fun p _ => hn p)).trans htotal, htotal⟩

#print axioms h_envelope_le
#print axioms envelope
#print axioms envelope_le
#print axioms envelope_summation

end RawPrincipalPole
end EllipticFirstMoment
