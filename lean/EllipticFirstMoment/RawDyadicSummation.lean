import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Uniform summation of the raw moment's Schwartz dyadic envelopes

The dyadic lengths are 1/2, 1, 2, ... . Both essential lengths are arbitrary
positive reals. Nonnegative monomial exponents include zero: an arbitrarily
small positive power absorbs the logarithmic loss. The same formula supplies
a small power of either essential length when it is below one.

The final theorem controls actual iterated derivatives of a Schwartz map by
a specified finite family of its seminorms. No character sum, Mellin kernel,
polynomial moment, or raw periodic estimate is assumed. The construction of
the smooth dyadic partition and the identification of the project's iterated
Fourier integral with a Schwartz Fourier transform remain separate steps.

New development draft; not yet compiled or imported into the certified root.
-/

namespace EllipticFirstMoment.RawDyadic

open scoped SchwartzMap BigOperators

noncomputable def length (n : ℕ) : ℝ := (2 : ℝ) ^ n / 2

theorem length_pos (n : ℕ) : 0 < length n := by
  unfold length
  positivity

theorem length_neg_rpow (ε : ℝ) (n : ℕ) :
    length n ^ (-ε) = (2 : ℝ) ^ ε * ((2 : ℝ) ^ (-ε)) ^ n := by
  have hinv : ((2 : ℝ) ^ (-ε))⁻¹ = (2 : ℝ) ^ ε := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
  rw [length, Real.div_rpow (by positivity) (by norm_num),
    ← Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2) (-ε) n,
    div_eq_mul_inv, hinv, mul_comm]

theorem summable_length_neg_rpow {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n : ℕ => length n ^ (-ε)) := by
  have hr₀ : 0 ≤ (2 : ℝ) ^ (-ε) := Real.rpow_nonneg (by norm_num) _
  have hr₁ : (2 : ℝ) ^ (-ε) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hε)
  simpa only [length_neg_rpow] using
    (summable_geometric_of_lt_one hr₀ hr₁).mul_left ((2 : ℝ) ^ ε)

set_option maxHeartbeats 800000 in
theorem summable_length_pair {ε : ℝ} (hε : 0 < ε) :
    Summable (fun p : ℕ × ℕ => length p.1 ^ (-ε) * length p.2 ^ (-ε)) := by
  have hs : Summable (fun n : ℕ => length n ^ (-ε)) := summable_length_neg_rpow hε
  have hn : ∀ n : ℕ, 0 ≤ length n ^ (-ε) :=
    fun n => Real.rpow_nonneg (length_pos n).le _
  exact hs.mul_of_nonneg hs hn hn

/-- A pointwise comparison with a summable dyadic majorant. The exponent
conditions do not require either monomial exponent to be strictly positive. -/
theorem monomial_envelope_le {a b ε x y H₀ K₀ D : ℝ} {J : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hε : 0 < ε)
    (hJ : a + b + 2 * ε ≤ (J : ℝ))
    (hx : 0 < x) (hy : 0 < y) (hH₀ : 0 < H₀) (hK₀ : 0 < K₀)
    (hD : 1 ≤ D) (hxD : x / H₀ ≤ D) (hyD : y / K₀ ≤ D) :
    x ^ a * y ^ b / D ^ J ≤
      (H₀ ^ (a + ε) * K₀ ^ (b + ε)) * (x ^ (-ε) * y ^ (-ε)) := by
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hfactor (z L e : ℝ) (hz : 0 < z) (hL : 0 < L) :
      z ^ e = L ^ (e + ε) * z ^ (-ε) * (z / L) ^ (e + ε) := by
    calc
      z ^ e = z ^ (-ε) * z ^ (e + ε) := by
        rw [← Real.rpow_add hz]
        congr 1
        ring
      _ = L ^ (e + ε) * z ^ (-ε) * (z / L) ^ (e + ε) := by
        rw [Real.div_rpow hz.le hL.le]
        have hLp : L ^ (e + ε) ≠ 0 := (Real.rpow_pos_of_pos hL _).ne'
        field_simp [hLp] <;> ring
  have hprod : (x / H₀) ^ (a + ε) * (y / K₀) ^ (b + ε) ≤ D ^ J := by
    calc
      _ ≤ D ^ (a + ε) * D ^ (b + ε) :=
        mul_le_mul
          (Real.rpow_le_rpow (div_nonneg hx.le hH₀.le) hxD (by linarith))
          (Real.rpow_le_rpow (div_nonneg hy.le hK₀.le) hyD (by linarith))
          (Real.rpow_nonneg (div_nonneg hy.le hK₀.le) _)
          (Real.rpow_nonneg hDpos.le _)
      _ = D ^ ((a + ε) + (b + ε)) := (Real.rpow_add hDpos _ _).symm
      _ ≤ D ^ (J : ℝ) := Real.rpow_le_rpow_of_exponent_le hD (by linarith)
      _ = D ^ J := Real.rpow_natCast _ _
  apply (div_le_iff₀ (pow_pos hDpos J)).mpr
  calc
    x ^ a * y ^ b =
        ((H₀ ^ (a + ε) * K₀ ^ (b + ε)) * (x ^ (-ε) * y ^ (-ε))) *
          ((x / H₀) ^ (a + ε) * (y / K₀) ^ (b + ε)) := by
      rw [hfactor x H₀ a hx hH₀, hfactor y K₀ b hy hK₀]
      ring
    _ ≤ ((H₀ ^ (a + ε) * K₀ ^ (b + ε)) * (x ^ (-ε) * y ^ (-ε))) * D ^ J :=
      mul_le_mul_of_nonneg_left hprod
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg hH₀.le _) (Real.rpow_nonneg hK₀.le _))
          (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hy.le _)))

/-- One constant, chosen before every exponent, cutoff, essential length and
finite subset, bounds both the finite and countable envelope sums. -/
theorem envelope_summation {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      ∀ J : ℕ, a + b + 2 * ε ≤ (J : ℝ) →
      ∀ H₀ K₀ : ℝ, 0 < H₀ → 0 < K₀ → ∀ D : ℕ × ℕ → ℝ,
      (∀ p, 1 ≤ D p) →
      (∀ p, length p.1 / H₀ ≤ D p) → (∀ p, length p.2 / K₀ ≤ D p) →
      Summable (fun p : ℕ × ℕ => length p.1 ^ a * length p.2 ^ b / (D p) ^ J) ∧
      (∀ s : Finset (ℕ × ℕ),
        (∑ p ∈ s, length p.1 ^ a * length p.2 ^ b / (D p) ^ J) ≤
          C * H₀ ^ (a + ε) * K₀ ^ (b + ε)) ∧
      (∑' p : ℕ × ℕ, length p.1 ^ a * length p.2 ^ b / (D p) ^ J) ≤
        C * H₀ ^ (a + ε) * K₀ ^ (b + ε) := by
  let B := fun p : ℕ × ℕ => length p.1 ^ (-ε) * length p.2 ^ (-ε)
  have hB : Summable B := summable_length_pair hε
  have hB₀ (p : ℕ × ℕ) : 0 ≤ B p :=
    mul_nonneg (Real.rpow_nonneg (length_pos p.1).le _)
      (Real.rpow_nonneg (length_pos p.2).le _)
  have htotal₀ : 0 ≤ ∑' p, B p := tsum_nonneg hB₀
  refine ⟨1 + ∑' p, B p, by linarith, ?_⟩
  intro a b ha hb J hJ H₀ K₀ hH₀ hK₀ D hD hHD hKD
  let M := H₀ ^ (a + ε) * K₀ ^ (b + ε)
  have hM₀ : 0 ≤ M :=
    mul_nonneg (Real.rpow_nonneg hH₀.le _) (Real.rpow_nonneg hK₀.le _)
  have hpoint (p : ℕ × ℕ) :
      length p.1 ^ a * length p.2 ^ b / (D p) ^ J ≤ M * B p :=
    monomial_envelope_le ha hb hε hJ (length_pos _) (length_pos _)
      hH₀ hK₀ (hD p) (hHD p) (hKD p)
  have hnonneg (p : ℕ × ℕ) :
      0 ≤ length p.1 ^ a * length p.2 ^ b / (D p) ^ J :=
    div_nonneg
      (mul_nonneg (Real.rpow_nonneg (length_pos _).le _) (Real.rpow_nonneg (length_pos _).le _))
      (pow_nonneg (zero_le_one.trans (hD p)) _)
  have hs : Summable (fun p : ℕ × ℕ =>
      length p.1 ^ a * length p.2 ^ b / (D p) ^ J) :=
    Summable.of_nonneg_of_le hnonneg hpoint (hB.mul_left M)
  have htotal : (∑' p : ℕ × ℕ, length p.1 ^ a * length p.2 ^ b / (D p) ^ J) ≤
      (1 + ∑' p, B p) * H₀ ^ (a + ε) * K₀ ^ (b + ε) := by
    calc
      _ ≤ ∑' p, M * B p := hs.tsum_le_tsum hpoint (hB.mul_left M)
      _ = M * ∑' p, B p := tsum_mul_left
      _ ≤ M * (1 + ∑' p, B p) := mul_le_mul_of_nonneg_left (by linarith) hM₀
      _ = _ := by dsimp [M]; ring
  exact ⟨hs, fun s => (hs.sum_le_tsum s (fun p _ => hnonneg p)).trans htotal, htotal⟩

/-- The precise denominator used after `raw:four-monomials`. Lengths below
one and zero powers are covered by the same statement. -/
theorem raw_envelope_summation {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      ∀ J : ℕ, a + b + 2 * ε ≤ (J : ℝ) →
      ∀ H₀ K₀ : ℝ, 0 < H₀ → 0 < K₀ →
      Summable (fun p : ℕ × ℕ => length p.1 ^ a * length p.2 ^ b /
        (1 + length p.1 / H₀ + length p.2 / K₀) ^ J) ∧
      (∀ s : Finset (ℕ × ℕ),
        (∑ p ∈ s, length p.1 ^ a * length p.2 ^ b /
          (1 + length p.1 / H₀ + length p.2 / K₀) ^ J) ≤
            C * H₀ ^ (a + ε) * K₀ ^ (b + ε)) ∧
      (∑' p : ℕ × ℕ, length p.1 ^ a * length p.2 ^ b /
        (1 + length p.1 / H₀ + length p.2 / K₀) ^ J) ≤
          C * H₀ ^ (a + ε) * K₀ ^ (b + ε) := by
  obtain ⟨C, hC, hsum⟩ := envelope_summation hε
  refine ⟨C, hC, ?_⟩
  intro a b ha hb J hJ H₀ K₀ hH₀ hK₀
  apply hsum a b ha hb J hJ H₀ K₀ hH₀ hK₀
  · intro p
    have hH := div_nonneg (length_pos p.1).le hH₀.le
    have hK := div_nonneg (length_pos p.2).le hK₀.le
    linarith
  · intro p
    have hK := div_nonneg (length_pos p.2).le hK₀.le
    linarith
  · intro p
    have hH := div_nonneg (length_pos p.1).le hH₀.le
    linarith

/-- A displayed finite family of Schwartz seminorms; its indices are chosen
before the essential lengths and the locations of the sampled blocks. -/
noncomputable def schwartzBound (J m : ℕ) (f : 𝓢(ℝ × ℝ, ℂ)) : ℝ :=
  (2 : ℝ) ^ J *
    ((Finset.Iic (J, m)).sup (fun q => SchwartzMap.seminorm ℂ q.1 q.2)) f

theorem schwartzBound_nonneg (J m : ℕ) (f : 𝓢(ℝ × ℝ, ℂ)) :
    0 ≤ schwartzBound J m f := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply
    (𝕜 := ℂ) (m := (J, m)) (k := J) (n := m) le_rfl le_rfl f (0 : ℝ × ℝ)
  exact (by positivity :
    0 ≤ (1 + ‖(0 : ℝ × ℝ)‖) ^ J * ‖iteratedFDeriv ℝ m f (0 : ℝ × ℝ)‖).trans h

theorem schwartz_derivative_envelope (J m : ℕ) (f : 𝓢(ℝ × ℝ, ℂ)) (z : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ m f z‖ ≤ schwartzBound J m f / (1 + ‖z‖) ^ J := by
  apply (le_div_iff₀ (pow_pos (by positivity : 0 < 1 + ‖z‖) J)).mpr
  simpa only [schwartzBound, mul_comm] using
    SchwartzMap.one_add_le_sup_seminorm_apply
      (𝕜 := ℂ) (m := (J, m)) (k := J) (n := m) le_rfl le_rfl f z

/-- Absolute summation for actual Schwartz derivatives sampled in arbitrary
signed dyadic blocks. The coordinate lower bounds allow every sample in the
block; no evaluation at a specially selected point is required. -/
theorem schwartz_derivative_dyadic_summation {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      ∀ J : ℕ, a + b + 2 * ε ≤ (J : ℝ) →
      ∀ m : ℕ, ∀ f : 𝓢(ℝ × ℝ, ℂ),
      ∀ H₀ K₀ : ℝ, 0 < H₀ → 0 < K₀ → ∀ z : ℕ × ℕ → ℝ × ℝ,
      (∀ p, length p.1 / H₀ ≤ ‖(z p).1‖) →
      (∀ p, length p.2 / K₀ ≤ ‖(z p).2‖) →
      Summable (fun p : ℕ × ℕ => length p.1 ^ a * length p.2 ^ b *
        ‖iteratedFDeriv ℝ m f (z p)‖) ∧
      (∀ s : Finset (ℕ × ℕ),
        (∑ p ∈ s, length p.1 ^ a * length p.2 ^ b *
          ‖iteratedFDeriv ℝ m f (z p)‖) ≤
            C * schwartzBound J m f * H₀ ^ (a + ε) * K₀ ^ (b + ε)) ∧
      (∑' p : ℕ × ℕ, length p.1 ^ a * length p.2 ^ b *
        ‖iteratedFDeriv ℝ m f (z p)‖) ≤
          C * schwartzBound J m f * H₀ ^ (a + ε) * K₀ ^ (b + ε) := by
  obtain ⟨C, hC, hsum⟩ := envelope_summation hε
  refine ⟨C, hC, ?_⟩
  intro a b ha hb J hJ m f H₀ K₀ hH₀ hK₀ z hz₁ hz₂
  let D := fun p : ℕ × ℕ => 1 + ‖z p‖
  have hD (p : ℕ × ℕ) : 1 ≤ D p := le_add_of_nonneg_right (norm_nonneg (z p))
  have h₁ (p : ℕ × ℕ) : length p.1 / H₀ ≤ D p :=
    (hz₁ p).trans ((norm_fst_le (z p)).trans (by dsimp [D]; linarith))
  have h₂ (p : ℕ × ℕ) : length p.2 / K₀ ≤ D p :=
    (hz₂ p).trans ((norm_snd_le (z p)).trans (by dsimp [D]; linarith))
  obtain ⟨hnum, _, hnumBound⟩ := hsum a b ha hb J hJ H₀ K₀ hH₀ hK₀ D hD h₁ h₂
  have hpoint (p : ℕ × ℕ) :
      length p.1 ^ a * length p.2 ^ b * ‖iteratedFDeriv ℝ m f (z p)‖ ≤
        schwartzBound J m f * (length p.1 ^ a * length p.2 ^ b / (D p) ^ J) := by
    calc
      _ ≤ (length p.1 ^ a * length p.2 ^ b) *
          (schwartzBound J m f / (1 + ‖z p‖) ^ J) :=
        mul_le_mul_of_nonneg_left (schwartz_derivative_envelope J m f (z p))
          (mul_nonneg (Real.rpow_nonneg (length_pos _).le _)
            (Real.rpow_nonneg (length_pos _).le _))
      _ = _ := by dsimp [D]; ring
  have hnonneg (p : ℕ × ℕ) :
      0 ≤ length p.1 ^ a * length p.2 ^ b * ‖iteratedFDeriv ℝ m f (z p)‖ :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (length_pos _).le _)
      (Real.rpow_nonneg (length_pos _).le _)) (norm_nonneg _)
  have hs := Summable.of_nonneg_of_le hnonneg hpoint
    (hnum.mul_left (schwartzBound J m f))
  have htotal : (∑' p : ℕ × ℕ, length p.1 ^ a * length p.2 ^ b *
      ‖iteratedFDeriv ℝ m f (z p)‖) ≤
        C * schwartzBound J m f * H₀ ^ (a + ε) * K₀ ^ (b + ε) := by
    calc
      _ ≤ ∑' p, schwartzBound J m f *
          (length p.1 ^ a * length p.2 ^ b / (D p) ^ J) :=
        hs.tsum_le_tsum hpoint (hnum.mul_left (schwartzBound J m f))
      _ = schwartzBound J m f *
          ∑' p, length p.1 ^ a * length p.2 ^ b / (D p) ^ J := tsum_mul_left
      _ ≤ schwartzBound J m f * (C * H₀ ^ (a + ε) * K₀ ^ (b + ε)) :=
        mul_le_mul_of_nonneg_left hnumBound (schwartzBound_nonneg J m f)
      _ = _ := by ring
  exact ⟨hs, fun s => (hs.sum_le_tsum s (fun p _ => hnonneg p)).trans htotal, htotal⟩

#print axioms length_pos
#print axioms length_neg_rpow
#print axioms summable_length_neg_rpow
#print axioms summable_length_pair
#print axioms monomial_envelope_le
#print axioms envelope_summation
#print axioms raw_envelope_summation
#print axioms schwartzBound_nonneg
#print axioms schwartz_derivative_envelope
#print axioms schwartz_derivative_dyadic_summation

end EllipticFirstMoment.RawDyadic
