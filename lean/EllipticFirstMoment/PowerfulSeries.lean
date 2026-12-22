import EllipticFirstMoment.PowerfulNumbers

/-! Weighted series over actual powerful integers.  A square times cube
parametrization reduces convergence to two ordinary real p-series. -/

namespace EllipticFirstMoment

open Finset

noncomputable def powerfulWeight (u v : ℝ) (n : ℕ) : ℝ :=
  ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) ^ u * (n : ℝ) ^ (-v)

theorem powerfulWeight_nonneg (u v : ℝ) (n : ℕ) : 0 ≤ powerfulWeight u v n := by
  unfold powerfulWeight
  positivity

theorem powerfulWeight_sq_mul_cube_le {u v : ℝ} (hu : 0 ≤ u)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    powerfulWeight u v (a ^ 2 * b ^ 3) ≤
      (a : ℝ) ^ (u - 2 * v) * (b : ℝ) ^ (u - 3 * v) := by
  have haR : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hrad : ((∏ p ∈ (a ^ 2 * b ^ 3).primeFactors, p : ℕ) : ℝ) ≤
      (a : ℝ) * b := by exact_mod_cast radical_sq_mul_cube_le ha hb
  calc
    powerfulWeight u v (a ^ 2 * b ^ 3) ≤
        ((a : ℝ) * b) ^ u * ((a ^ 2 * b ^ 3 : ℕ) : ℝ) ^ (-v) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hrad hu)
        (by positivity)
    _ = (a : ℝ) ^ (u - 2 * v) * (b : ℝ) ^ (u - 3 * v) := by
      push_cast
      rw [Real.mul_rpow haR.le hbR.le,
        Real.mul_rpow (by positivity : 0 ≤ (a : ℝ) ^ 2)
          (by positivity : 0 ≤ (b : ℝ) ^ 3),
        ← Real.rpow_natCast_mul haR.le, ← Real.rpow_natCast_mul hbR.le]
      rw [show u - 2 * v = u + 2 * (-v) by ring,
        show u - 3 * v = u + 3 * (-v) by ring,
        Real.rpow_add haR, Real.rpow_add hbR]
      ring

set_option maxHeartbeats 800000 in
theorem powerfulWeight_summable {u v : ℝ} (hu : 0 ≤ u) (hv : u + 1 < 2 * v) :
    Summable (fun n : {n : ℕ // Powerful n} => powerfulWeight u v n.val) := by
  have h2 : u - 2 * v < -1 := by linarith
  have h3 : u - 3 * v < -1 := by linarith
  have hs : Summable (fun ab : ℕ × ℕ =>
      (ab.1 : ℝ) ^ (u - 2 * v) * (ab.2 : ℝ) ^ (u - 3 * v)) :=
    (Real.summable_nat_rpow.mpr h2).mul_of_nonneg
    (Real.summable_nat_rpow.mpr h3)
    (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _)
    (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hs' : Summable (fun n : {n : ℕ // Powerful n} =>
      ((powerfulParameters n).1 : ℝ) ^ (u - 2 * v) *
        ((powerfulParameters n).2 : ℝ) ^ (u - 3 * v)) :=
    hs.comp_injective powerfulParameters_injective
  refine Summable.of_nonneg_of_le (fun n => powerfulWeight_nonneg u v n.val) ?_ hs'
  intro n
  obtain ⟨ha, hb, _, heq⟩ := powerfulParameters_spec n
  calc
    powerfulWeight u v n.val = powerfulWeight u v
        ((powerfulParameters n).1 ^ 2 * (powerfulParameters n).2 ^ 3) :=
      congrArg (powerfulWeight u v) heq.symm
    _ ≤ _ := powerfulWeight_sq_mul_cube_le hu ha hb

theorem powerfulWeight_uniform_sum {u v : ℝ} (hu : 0 ≤ u) (hv : u + 1 < 2 * v) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Finset {n : ℕ // Powerful n},
      (∑ n ∈ s, powerfulWeight u v n.val) ≤ C := by
  refine ⟨1 + ∑' n : {n : ℕ // Powerful n}, powerfulWeight u v n.val, ?_, ?_⟩
  · have h : 0 ≤ ∑' n : {n : ℕ // Powerful n}, powerfulWeight u v n.val :=
      tsum_nonneg (fun n : {n : ℕ // Powerful n} =>
        powerfulWeight_nonneg u v n.val)
    linarith
  · intro s
    have h := (powerfulWeight_summable hu hv).sum_le_tsum s
      (fun n _ => powerfulWeight_nonneg u v n.val)
    linarith

theorem powerfulWeight_rankin {u v δ : ℝ} (hδ : 0 ≤ δ) {M : ℝ} (_hM : 0 < M)
    {n : ℕ} (hn : 0 < n) (hnM : (n : ℝ) ≤ M) :
    powerfulWeight u v n ≤ M ^ δ * powerfulWeight u (v + δ) n := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have he : powerfulWeight u v n = (n : ℝ) ^ δ * powerfulWeight u (v + δ) n := by
    unfold powerfulWeight
    rw [mul_left_comm, ← Real.rpow_add hnR]
    congr 2
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hnR.le hnM hδ) (powerfulWeight_nonneg _ _ _)

theorem powerfulWeight_tail_rankin {u v δ : ℝ} (hδ : 0 ≤ δ) {S : ℝ} (hS : 0 < S)
    {n : ℕ} (hn : 0 < n) (hSn : S ≤ (n : ℝ)) :
    powerfulWeight u v n ≤ S ^ (-δ) * powerfulWeight u (v - δ) n := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have he : powerfulWeight u v n = (n : ℝ) ^ (-δ) * powerfulWeight u (v - δ) n := by
    unfold powerfulWeight
    rw [mul_left_comm, ← Real.rpow_add hnR]
    congr 2
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos hS hSn (neg_nonpos.mpr hδ))
    (powerfulWeight_nonneg _ _ _)

theorem powerfulWeight_uniform_nat_sum {u v : ℝ} (hu : 0 ≤ u) (hv : u + 1 < 2 * v) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Finset ℕ, (∀ n ∈ s, Powerful n) →
      (∑ n ∈ s, powerfulWeight u v n) ≤ C := by
  classical
  obtain ⟨C, hC, hbound⟩ := powerfulWeight_uniform_sum hu hv
  refine ⟨C, hC, ?_⟩
  intro s hs
  let f : {n // n ∈ s} ↪ {n : ℕ // Powerful n} :=
    ⟨fun n => ⟨n.val, hs n.val n.property⟩, by
      intro a b h
      apply Subtype.ext
      exact congrArg (fun x : {n : ℕ // Powerful n} => x.val) h⟩
  have h := hbound (s.attach.map f)
  rw [Finset.sum_map] at h
  change (∑ n ∈ s.attach, powerfulWeight u v n.val) ≤ C at h
  simpa only [Finset.sum_attach] using h

theorem powerfulWeight_head_bound {u v δ : ℝ} (hu : 0 ≤ u) (hδ : 0 ≤ δ)
    (hv : u + 1 < 2 * (v + δ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ s : Finset ℕ,
      (∀ n ∈ s, Powerful n ∧ (n : ℝ) ≤ M) →
      (∑ n ∈ s, powerfulWeight u v n) ≤ C * M ^ δ := by
  obtain ⟨C, hC, hbound⟩ := powerfulWeight_uniform_nat_sum hu hv
  refine ⟨C, hC, ?_⟩
  intro M hM s hs
  calc
    (∑ n ∈ s, powerfulWeight u v n) ≤
        ∑ n ∈ s, M ^ δ * powerfulWeight u (v + δ) n :=
      sum_le_sum (fun n hn => powerfulWeight_rankin hδ hM (hs n hn).1.1 (hs n hn).2)
    _ = M ^ δ * ∑ n ∈ s, powerfulWeight u (v + δ) n := (mul_sum _ _ _).symm
    _ ≤ M ^ δ * C := mul_le_mul_of_nonneg_left
      (hbound s (fun n hn => (hs n hn).1)) (Real.rpow_nonneg hM.le _)
    _ = C * M ^ δ := mul_comm _ _

theorem powerfulWeight_tail_bound {u v δ : ℝ} (hu : 0 ≤ u) (hδ : 0 ≤ δ)
    (hv : u + 1 < 2 * (v - δ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, 0 < S → ∀ s : Finset ℕ,
      (∀ n ∈ s, Powerful n ∧ S ≤ (n : ℝ)) →
      (∑ n ∈ s, powerfulWeight u v n) ≤ C * S ^ (-δ) := by
  obtain ⟨C, hC, hbound⟩ := powerfulWeight_uniform_nat_sum hu hv
  refine ⟨C, hC, ?_⟩
  intro S hS s hs
  calc
    (∑ n ∈ s, powerfulWeight u v n) ≤
        ∑ n ∈ s, S ^ (-δ) * powerfulWeight u (v - δ) n :=
      sum_le_sum (fun n hn => powerfulWeight_tail_rankin hδ hS (hs n hn).1.1 (hs n hn).2)
    _ = S ^ (-δ) * ∑ n ∈ s, powerfulWeight u (v - δ) n := (mul_sum _ _ _).symm
    _ ≤ S ^ (-δ) * C := mul_le_mul_of_nonneg_left
      (hbound s (fun n hn => (hs n hn).1)) (Real.rpow_nonneg hS.le _)
    _ = C * S ^ (-δ) := mul_comm _ _

theorem powerfulWeight_divisor_summable (k : ℕ) {u v : ℝ}
    (hu : 0 ≤ u) (hv : u + 1 < 2 * v) :
    Summable (fun n : {n : ℕ // Powerful n} =>
      (n.val.divisors.card : ℝ) ^ k * powerfulWeight u v n.val) := by
  let η := (2 * v - u - 1) / 4
  have hη : 0 < η := by dsimp [η]; linarith
  have hvη : u + 1 < 2 * (v - η) := by dsimp [η]; linarith
  obtain ⟨C, hC, hbound⟩ := card_divisors_pow_subpolynomial k hη
  apply Summable.of_nonneg_of_le
    (fun n => mul_nonneg (by positivity) (powerfulWeight_nonneg _ _ _)) _
    ((powerfulWeight_summable hu hvη).mul_left C)
  intro n
  have hn : (0 : ℝ) < n.val := Nat.cast_pos.mpr n.property.1
  calc
    (n.val.divisors.card : ℝ) ^ k * powerfulWeight u v n.val ≤
        (C * (n.val : ℝ) ^ η) * powerfulWeight u v n.val :=
      mul_le_mul_of_nonneg_right (hbound n.val n.property.1)
        (powerfulWeight_nonneg _ _ _)
    _ = C * powerfulWeight u (v - η) n.val := by
      unfold powerfulWeight
      rw [mul_assoc, mul_left_comm ((n.val : ℝ) ^ η),
        ← Real.rpow_add hn]
      congr 2
      congr 1
      ring

end EllipticFirstMoment
