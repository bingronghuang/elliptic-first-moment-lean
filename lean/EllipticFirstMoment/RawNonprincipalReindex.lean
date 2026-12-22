import EllipticFirstMoment.RawPeriodicCharacterSplit
import EllipticFirstMoment.RawNonprincipalMaskPhase
import EllipticFirstMoment.RawNonprincipalCommonCoefficients

set_option autoImplicit false

/-!
# The actual nonprincipal block as finite signed natural sums

The original pointwise projection is partitioned by its two actual gcds.
Each fixed-sign branch is then reindexed by h = epsilon d0 e n. Its finite
natural support retains exactly the membership epsilon d0 e n in S; the
definition includes the sign condition even when S contains both signs.

Only the entire original coefficient times character absorbs the gcd masks.
The result retains the inverse periodic Fourier indices, the sign value of
xi, the actual least-common-multiple nonprincipal predicate, the common r
coefficient with its signed Jacobi factor, and the original r,Q filter.
No arbitrary finite S is extended to an infinite sum in this module.
This source awaits root-controlled compilation and the printed axiom audit.
-/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped BigOperators Classical SchwartzMap

/-- The exact natural support of one sign. The sign filter is part of the
definition, so membership is valid for arbitrary original finite S. -/
def rawSignedNatSupport (S : Finset ℤ) (D : ℕ) (ε : ℤ) : Finset ℕ :=
  (S.filter (fun h => (D : ℤ) ∣ h ∧ h = ε * |h|)).image
    (fun h => (h / (D : ℤ)).natAbs)

theorem raw_signed_divisible_reconstruct (D : ℕ) (ε h : ℤ)
    (hdvd : (D : ℤ) ∣ h) (hsign : h = ε * |h|) :
    ε * (D : ℤ) * ((h / (D : ℤ)).natAbs : ℤ) = h := by
  have hrec : (D : ℤ) * (h / (D : ℤ)) = h := by
    rw [mul_comm]
    exact Int.ediv_mul_cancel hdvd
  have habs : (D : ℤ) * ((h / (D : ℤ)).natAbs : ℤ) = |h| := by
    simpa only [abs_mul, abs_of_nonneg (Int.natCast_nonneg D), Int.natCast_natAbs]
      using congrArg (fun z : ℤ => |z|) hrec
  calc
    _ = ε * ((D : ℤ) * ((h / (D : ℤ)).natAbs : ℤ)) := mul_assoc _ _ _
    _ = ε * |h| := congrArg (fun z : ℤ => ε * z) habs
    _ = h := hsign.symm

theorem raw_signed_nat_frequency_sign (D n : ℕ) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) :
    ε * (D : ℤ) * (n : ℤ) = ε * |ε * (D : ℤ) * (n : ℤ)| := by
  rcases hε with rfl | rfl <;>
    simp [abs_mul, abs_of_nonneg (Int.natCast_nonneg D),
      abs_of_nonneg (Int.natCast_nonneg n)]

theorem raw_signed_nat_frequency_quotient (D : ℕ) (hD : 0 < D)
    (ε : ℤ) (n : ℕ) :
    (ε * (D : ℤ) * (n : ℤ)) / (D : ℤ) = ε * (n : ℤ) := by
  have hmove : ε * (D : ℤ) * (n : ℤ) = (D : ℤ) * (ε * (n : ℤ)) := by ring
  rw [hmove]
  exact Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hD.ne')

theorem raw_signed_nat_frequency_quotient_natAbs (D : ℕ) (hD : 0 < D)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (n : ℕ) :
    ((ε * (D : ℤ) * (n : ℤ)) / (D : ℤ)).natAbs = n := by
  rw [raw_signed_nat_frequency_quotient D hD ε n, Int.natAbs_mul, Int.natAbs_natCast]
  rcases hε with rfl | rfl <;> simp

/-- There is no hidden enlargement of the original finite frequency set. -/
theorem rawSignedNatSupport_mem_iff (S : Finset ℤ) (D : ℕ) (hD : 0 < D)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (n : ℕ) :
    n ∈ rawSignedNatSupport S D ε ↔ ε * (D : ℤ) * (n : ℤ) ∈ S := by
  constructor
  · intro hn
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hhS, hdvd, hsign⟩ := Finset.mem_filter.mp hh
    rwa [raw_signed_divisible_reconstruct D ε h hdvd hsign]
  · intro hn
    refine Finset.mem_image.mpr ⟨ε * (D : ℤ) * (n : ℤ),
      Finset.mem_filter.mpr ⟨hn, ?_, raw_signed_nat_frequency_sign D n hε⟩,
      raw_signed_nat_frequency_quotient_natAbs D hD hε n⟩
    exact ⟨ε * (n : ℤ), by ring⟩

/-- The signed quotient has no multiplicity on its actual divisibility
and sign fiber. This statement includes the zero frequency. -/
theorem raw_signed_divisible_sum (S : Finset ℤ) (D : ℕ) (ε : ℤ)
    (F : ℤ → ℂ) :
    (∑ h ∈ S.filter (fun h => (D : ℤ) ∣ h ∧ h = ε * |h|), F h) =
      ∑ n ∈ rawSignedNatSupport S D ε, F (ε * (D : ℤ) * (n : ℤ)) := by
  unfold rawSignedNatSupport
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro h hh
    rw [raw_signed_divisible_reconstruct D ε h
      (Finset.mem_filter.mp hh).2.1 (Finset.mem_filter.mp hh).2.2]
  · intro h hh j hj heq
    calc
      h = ε * (D : ℤ) * ((h / (D : ℤ)).natAbs : ℤ) :=
        (raw_signed_divisible_reconstruct D ε h
          (Finset.mem_filter.mp hh).2.1 (Finset.mem_filter.mp hh).2.2).symm
      _ = ε * (D : ℤ) * ((j / (D : ℤ)).natAbs : ℤ) :=
        congrArg (fun n : ℕ => ε * (D : ℤ) * (n : ℤ)) heq
      _ = j := raw_signed_divisible_reconstruct D ε j
        (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hj).2.2

theorem raw_two_gcd_masks_dvd {Q c d e : ℕ} (hd : 0 < d) (h : ℤ)
    (hmask : Int.gcd (h ^ 3) (Q : ℤ) = d ∧
      Int.gcd (h / (cubeDivisorRoot d : ℤ))
        ((c / c.gcd (cubeDivisorRoot d) : ℕ) : ℤ) = e) :
    ((cubeDivisorRoot d * e : ℕ) : ℤ) ∣ h := by
  refine ⟨(h / (cubeDivisorRoot d : ℤ)) / (e : ℤ), ?_⟩
  rw [Nat.cast_mul, mul_assoc,
    raw_periodic_int_gcd_branch_reconstruct _ hmask.2,
    raw_int_gcd_branch_reconstruct hd h hmask.1]

/-- After restricting to one original sign, only divisibility is needed
for the change of variable. Both actual gcd masks are still displayed. -/
theorem raw_two_gcd_mask_signed_sum {Q c d e : ℕ} (hd : 0 < d)
    (S : Finset ℤ) (ε : ℤ) (hS : ∀ h ∈ S, h = ε * |h|) (F : ℤ → ℂ) :
    (∑ h ∈ rawPrincipalHBranch S Q c d e, F h) =
      ∑ n ∈ rawSignedNatSupport S (cubeDivisorRoot d * e) ε,
        if Int.gcd ((ε * ((cubeDivisorRoot d * e : ℕ) : ℤ) * (n : ℤ)) ^ 3)
              (Q : ℤ) = d ∧
          Int.gcd ((ε * ((cubeDivisorRoot d * e : ℕ) : ℤ) * (n : ℤ)) /
            (cubeDivisorRoot d : ℤ)) ((c / c.gcd (cubeDivisorRoot d) : ℕ) : ℤ) = e
        then F (ε * ((cubeDivisorRoot d * e : ℕ) : ℤ) * (n : ℤ)) else 0 := by
  let M : ℤ → Prop := fun h => Int.gcd (h ^ 3) (Q : ℤ) = d ∧
    Int.gcd (h / (cubeDivisorRoot d : ℤ))
      ((c / c.gcd (cubeDivisorRoot d) : ℕ) : ℤ) = e
  calc
    _ = ∑ h ∈ S.filter (fun h =>
          ((cubeDivisorRoot d * e : ℕ) : ℤ) ∣ h ∧ h = ε * |h|),
        if M h then F h else 0 := by
      unfold rawPrincipalHBranch
      simp only [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro h hh
      change (if M h then F h else 0) = _
      by_cases hm : M h
      · have hcond : ((cubeDivisorRoot d * e : ℕ) : ℤ) ∣ h ∧ h = ε * |h| :=
          ⟨raw_two_gcd_masks_dvd hd h hm, hS h hh⟩
        simp only [if_pos hm, if_pos hcond]
      · simp only [if_neg hm, ite_self]
    _ = _ := raw_signed_divisible_sum S (cubeDivisorRoot d * e) ε
      (fun h => if M h then F h else 0)

/-- The literal nonprincipal fiber at the actual least common multiple. -/
noncomputable def rawNonprincipalMellinCharacters (q m : ℕ) [NeZero q] [NeZero m]
    (ξ : DirichletCharacter ℂ m) : Finset (DirichletCharacter ℂ q) :=
  Finset.univ.filter (fun χ =>
    (changeLevel (Nat.dvd_lcm_left q m) χ)⁻¹ ^ 3 *
      changeLevel (Nat.dvd_lcm_right q m) ξ ≠ 1)

/-- One actual summand after reindexing, absorbing the two gcd masks,
splitting the sign, and retaining the original normalized amplitude. -/
theorem raw_original_signed_masked_summand
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εK H P : ℝ)
    {c d e : ℕ} [NeZero c] (k : ℤ) (hk : k ≠ 0)
    [NeZero (c * k.natAbs ^ 2 / d)]
    [NeZero ((c / c.gcd (cubeDivisorRoot d)) / e)]
    (hd : 0 < d) (hdQ : d ∣ c * k.natAbs ^ 2) (he : 0 < e)
    (hep : e ∣ c / c.gcd (cubeDivisorRoot d))
    (G : ZMod c → ZMod c → ℂ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (χ : DirichletCharacter ℂ (c * k.natAbs ^ 2 / d))
    (ξ : DirichletCharacter ℂ ((c / c.gcd (cubeDivisorRoot d)) / e))
    (ψ : DirichletCharacter ℂ c) (n r : ℕ) (b : ℕ → ℂ) :
    let Q := c * k.natAbs ^ 2
    let q := Q / d
    let m := (c / c.gcd (cubeDivisorRoot d)) / e
    let D := cubeDivisorRoot d * e
    let h := ε * (D : ℤ) * (n : ℤ)
    let ν := (changeLevel (Nat.dvd_lcm_left q m) χ)⁻¹ ^ 3 *
      changeLevel (Nat.dvd_lcm_right q m) ξ
    (if Int.gcd (h ^ 3) (Q : ℤ) = d ∧
        Int.gcd (h / (cubeDivisorRoot d : ℤ))
          ((c / c.gcd (cubeDivisorRoot d) : ℕ) : ℤ) = e then
      rawOriginalCharacterCoeff G (cubeDivisorRoot d) e
        (cubeDivisorRoot d ^ 3 / d) k χ ξ ψ *
        (((P ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
          (rawPrincipalNormalizedCoefficient b r *
            (RawDyadic.amplitude w X Y κ (ε : ℝ) εK (|(h : ℝ)| / H, (r : ℝ) / P) *
              rawPrincipalOscillation χ ξ ψ d e h k r))) else 0) =
      (((P ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
        (unitFourierCoeff (signedSampledPeriodicFourier (m := m) G D k)
          (ξ⁻¹, ψ⁻¹) * ξ (ε : ZMod m))) *
      (RawMellin.signedCharacterWeight χ (cubeDivisorRoot d ^ 3 / d) e ε *
        (gaussSum χ ZMod.stdAddChar / (q.totient : ℂ))) *
      (ν (n : ZMod (q.lcm m)) *
        (RawMellin.commonCoefficient b k ψ r * χ (r : ZMod q)) *
        youngCubicAmplitude (RawDyadic.amplitude w X Y κ (ε : ℝ) εK)
          (H / (D : ℝ)) P (rawSignedPhaseDenominator Q D ε)
          ((n : ℝ), (r : ℝ))) := by
  dsimp only
  let Q := c * k.natAbs ^ 2
  let q := Q / d
  let m := (c / c.gcd (cubeDivisorRoot d)) / e
  let D := cubeDivisorRoot d * e
  let h := ε * (D : ℤ) * (n : ℤ)
  let ν := (changeLevel (Nat.dvd_lcm_left q m) χ)⁻¹ ^ 3 *
    changeLevel (Nat.dvd_lcm_right q m) ξ
  have hD : 0 < D := Nat.mul_pos (cubeDivisorRoot_pos d) he
  have hmove : (cubeDivisorRoot d : ℤ) * ((e : ℤ) * (ε * (n : ℤ))) = h := by
    dsimp only [h, D]
    push_cast
    ring
  have hmask := rawOriginalCharacterCoeff_original_two_gcd_mask
    hd hdQ he hep G k (ε * (n : ℤ)) χ ξ ψ
  dsimp only at hmask
  rw [hmove] at hmask
  have hquot : h / (D : ℤ) = ε * (n : ℤ) :=
    raw_signed_nat_frequency_quotient D hD ε n
  unfold rawPrincipalOscillation
  dsimp only
  change (if Int.gcd (h ^ 3) (Q : ℤ) = d ∧
      Int.gcd (h / (cubeDivisorRoot d : ℤ))
        ((c / c.gcd (cubeDivisorRoot d) : ℕ) : ℤ) = e then _ else 0) = _
  rw [hquot]
  calc
    _ = (if Int.gcd (h ^ 3) (Q : ℤ) = d ∧
          Int.gcd (h / (cubeDivisorRoot d : ℤ))
            ((c / c.gcd (cubeDivisorRoot d) : ℕ) : ℤ) = e then
        rawOriginalCharacterCoeff G (cubeDivisorRoot d) e
          (cubeDivisorRoot d ^ 3 / d) k χ ξ ψ *
          ((star (χ ((ε * (n : ℤ) : ℤ) : ZMod q))) ^ 3 *
            ξ ((ε * (n : ℤ) : ℤ) : ZMod m)) else 0) *
        (((P ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
          ((rawPrincipalNormalizedCoefficient b r *
            (χ (r : ZMod q) * ψ (r : ZMod c)) * rawPrincipalJacobiFactor c k r) *
            (RawDyadic.amplitude w X Y κ (ε : ℝ) εK (|(h : ℝ)| / H, (r : ℝ) / P) *
              rawPrincipalCubicPhase c h k r))) := by
      split_ifs <;> ring
    _ = (rawOriginalCharacterCoeff G (cubeDivisorRoot d) e
        (cubeDivisorRoot d ^ 3 / d) k χ ξ ψ *
          ((star (χ (ε : ZMod q))) ^ 3 * ξ (ε : ZMod m))) *
        (((P ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
          (ν (n : ZMod (q.lcm m)) *
            (RawMellin.commonCoefficient b k ψ r * χ (r : ZMod q)) *
            youngCubicAmplitude (RawDyadic.amplitude w X Y κ (ε : ℝ) εK)
              (H / (D : ℝ)) P (rawSignedPhaseDenominator Q D ε)
              ((n : ℝ), (r : ℝ)))) := by
      rw [hmask, raw_lifted_cubic_character_signed_natCast,
        RawMellin.commonCoefficient_character_factor,
        raw_signed_actual_youngCubicAmplitude w X Y κ εK H P
          (NeZero.pos c) hD k hk hε n r]
      ring
    _ = _ := by
      rw [RawMellin.originalCharacterCoeff_signed_factorization]
      ring

/-- The remaining finite lattice sum. Its support is the exact image of
the original S, and its r set keeps the original Q-coprimality condition. -/
noncomputable def rawSignedCharacterLatticeSum
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εK H P : ℝ)
    {c q m : ℕ} [NeZero c] [NeZero q] [NeZero m]
    (χ : DirichletCharacter ℂ q) (ξ : DirichletCharacter ℂ m)
    (ψ : DirichletCharacter ℂ c) (Q D : ℕ) (k ε : ℤ)
    (S : Finset ℤ) (R : Finset ℕ) (b : ℕ → ℂ) : ℂ :=
  ∑ n ∈ rawSignedNatSupport S D ε, ∑ r ∈ R.filter (fun r => r.Coprime Q),
    (((changeLevel (Nat.dvd_lcm_left q m) χ)⁻¹ ^ 3 *
      changeLevel (Nat.dvd_lcm_right q m) ξ) (n : ZMod (q.lcm m))) *
      (RawMellin.commonCoefficient b k ψ r * χ (r : ZMod q)) *
      youngCubicAmplitude (RawDyadic.amplitude w X Y κ (ε : ℝ) εK)
        (H / (D : ℝ)) P (rawSignedPhaseDenominator Q D ε)
        ((n : ℝ), (r : ℝ))

/-- The actual original coefficient and its finite character sum become
the fixed Fourier/sign factor, the Gauss weight and the exact lattice sum. -/
theorem rawOriginalCharacterCoeff_mul_characterSum_eq_signed
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εK H P : ℝ)
    {c d e : ℕ} [NeZero c] (k : ℤ) (hk : k ≠ 0)
    [NeZero (c * k.natAbs ^ 2 / d)]
    [NeZero ((c / c.gcd (cubeDivisorRoot d)) / e)]
    (hd : 0 < d) (hdQ : d ∣ c * k.natAbs ^ 2) (he : 0 < e)
    (hep : e ∣ c / c.gcd (cubeDivisorRoot d))
    (G : ZMod c → ZMod c → ℂ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (χ : DirichletCharacter ℂ (c * k.natAbs ^ 2 / d))
    (ξ : DirichletCharacter ℂ ((c / c.gcd (cubeDivisorRoot d)) / e))
    (ψ : DirichletCharacter ℂ c) (S : Finset ℤ) (R : Finset ℕ)
    (hS : ∀ h ∈ S, h = ε * |h|) (b : ℕ → ℂ) :
    let Q := c * k.natAbs ^ 2
    let q := Q / d
    let m := (c / c.gcd (cubeDivisorRoot d)) / e
    let D := cubeDivisorRoot d * e
    rawOriginalCharacterCoeff G (cubeDivisorRoot d) e
        (cubeDivisorRoot d ^ 3 / d) k χ ξ ψ *
      rawPrincipalCharacterSum w X Y κ (ε : ℝ) εK H P χ ξ ψ Q d e k S R b =
      (((P ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
        (unitFourierCoeff (signedSampledPeriodicFourier (m := m) G D k)
          (ξ⁻¹, ψ⁻¹) * ξ (ε : ZMod m))) *
      (RawMellin.signedCharacterWeight χ (cubeDivisorRoot d ^ 3 / d) e ε *
        (gaussSum χ ZMod.stdAddChar / (q.totient : ℂ))) *
      rawSignedCharacterLatticeSum w X Y κ εK H P χ ξ ψ Q D k ε S R b := by
  dsimp only
  let Q := c * k.natAbs ^ 2
  let D := cubeDivisorRoot d * e
  let F : ℤ → ℂ := fun h =>
    ∑ r ∈ R.filter (fun r => r.Coprime Q),
      rawOriginalCharacterCoeff G (cubeDivisorRoot d) e
        (cubeDivisorRoot d ^ 3 / d) k χ ξ ψ *
        (((P ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
          (rawPrincipalNormalizedCoefficient b r *
            (RawDyadic.amplitude w X Y κ (ε : ℝ) εK (|(h : ℝ)| / H, (r : ℝ) / P) *
              rawPrincipalOscillation χ ξ ψ d e h k r)))
  calc
    _ = ∑ h ∈ rawPrincipalHBranch S Q c d e, F h := by
      simp only [rawPrincipalCharacterSum, F, Q, Finset.mul_sum]
    _ = ∑ n ∈ rawSignedNatSupport S D ε,
        if Int.gcd ((ε * (D : ℤ) * (n : ℤ)) ^ 3) (Q : ℤ) = d ∧
          Int.gcd ((ε * (D : ℤ) * (n : ℤ)) / (cubeDivisorRoot d : ℤ))
            ((c / c.gcd (cubeDivisorRoot d) : ℕ) : ℤ) = e
        then F (ε * (D : ℤ) * (n : ℤ)) else 0 :=
      raw_two_gcd_mask_signed_sum hd S ε hS F
    _ = ∑ n ∈ rawSignedNatSupport S D ε,
        ∑ r ∈ R.filter (fun r => r.Coprime Q),
          if Int.gcd ((ε * (D : ℤ) * (n : ℤ)) ^ 3) (Q : ℤ) = d ∧
            Int.gcd ((ε * (D : ℤ) * (n : ℤ)) / (cubeDivisorRoot d : ℤ))
              ((c / c.gcd (cubeDivisorRoot d) : ℕ) : ℤ) = e then
            rawOriginalCharacterCoeff G (cubeDivisorRoot d) e
              (cubeDivisorRoot d ^ 3 / d) k χ ξ ψ *
              (((P ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
                (rawPrincipalNormalizedCoefficient b r *
                  (RawDyadic.amplitude w X Y κ (ε : ℝ) εK
                    (|((ε * (D : ℤ) * (n : ℤ) : ℤ) : ℝ)| / H, (r : ℝ) / P) *
                    rawPrincipalOscillation χ ξ ψ d e (ε * (D : ℤ) * (n : ℤ)) k r)))
          else 0 := by
      apply Finset.sum_congr rfl
      intro n _
      dsimp only [F]
      simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
    _ = _ := by
      simp only [rawSignedCharacterLatticeSum, Finset.mul_sum, mul_assoc]
      apply Finset.sum_congr rfl
      intro n _
      apply Finset.sum_congr rfl
      intro r _
      simpa only [Q, D, mul_assoc] using!
        raw_original_signed_masked_summand w X Y κ εK H P
          k hk hd hdQ he hep G hε χ ξ ψ n r b

/-- The original nonprincipal character order is rearranged into the
literal nonprincipal chi fiber for each xi and psi. -/
theorem rawNonprincipalProjectedBranchTerm_eq_fiber
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εH εK H P : ℝ)
    {c Q : ℕ} [NeZero c] [NeZero Q]
    (G : ZMod c → ZMod c → ℂ) (k : ℤ) (g : Q.divisors)
    (e : (c / c.gcd (cubeDivisorRoot g.val)).divisors)
    (h : ℤ) (r : ℕ) (b : ℕ → ℂ) :
    let q := Q / g.val
    let p := c / c.gcd (cubeDivisorRoot g.val)
    let m := p / e.val
    letI : NeZero q := ⟨(divisorQuotient_pos g).ne'⟩
    letI : NeZero p := ⟨(raw_periodic_reduced_period_pos c (cubeDivisorRoot g.val)).ne'⟩
    letI : NeZero m := ⟨(divisorQuotient_pos e).ne'⟩
    rawNonprincipalProjectedBranchTerm w X Y κ εH εK H P G k g e h r b =
      ∑ ξ : DirichletCharacter ℂ m, ∑ ψ : DirichletCharacter ℂ c,
        ∑ χ ∈ rawNonprincipalMellinCharacters q m ξ,
          rawOriginalCharacterCoeff G (cubeDivisorRoot g.val) e.val
            (cubeDivisorRoot g.val ^ 3 / g.val) k χ ξ ψ *
            (((P ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
              (rawPrincipalNormalizedCoefficient b r *
                (RawDyadic.amplitude w X Y κ εH εK (|(h : ℝ)| / H, (r : ℝ) / P) *
                  rawPrincipalOscillation χ ξ ψ g.val e.val h k r))) := by
  dsimp only
  unfold rawNonprincipalProjectedBranchTerm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ξ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ψ _
  simp only [rawNonprincipalMellinCharacters, Finset.sum_filter, ite_not]

/-- The original coefficient is still attached before the masks are
absorbed. The character sum is the existing actual finite h,r sum. -/
noncomputable def rawNonprincipalExpandedBranch
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εH εK H P : ℝ)
    {c Q : ℕ} [NeZero c] [NeZero Q]
    (G : ZMod c → ZMod c → ℂ) (k : ℤ) (g : Q.divisors)
    (e : (c / c.gcd (cubeDivisorRoot g.val)).divisors)
    (S : Finset ℤ) (R : Finset ℕ) (b : ℕ → ℂ) : ℂ := by
  let q := Q / g.val
  let p := c / c.gcd (cubeDivisorRoot g.val)
  let m := p / e.val
  letI : NeZero q := ⟨(divisorQuotient_pos g).ne'⟩
  letI : NeZero p := ⟨(raw_periodic_reduced_period_pos c (cubeDivisorRoot g.val)).ne'⟩
  letI : NeZero m := ⟨(divisorQuotient_pos e).ne'⟩
  exact ∑ ξ : DirichletCharacter ℂ m, ∑ ψ : DirichletCharacter ℂ c,
    ∑ χ ∈ rawNonprincipalMellinCharacters q m ξ,
      rawOriginalCharacterCoeff G (cubeDivisorRoot g.val) e.val
        (cubeDivisorRoot g.val ^ 3 / g.val) k χ ξ ψ *
      rawPrincipalCharacterSum w X Y κ εH εK H P χ ξ ψ
        Q g.val e.val k S R b

theorem rawNonprincipalExpandedBranch_eq_projected_sum
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εH εK H P : ℝ)
    {c Q : ℕ} [NeZero c] [NeZero Q]
    (G : ZMod c → ZMod c → ℂ) (k : ℤ) (g : Q.divisors)
    (e : (c / c.gcd (cubeDivisorRoot g.val)).divisors)
    (S : Finset ℤ) (R : Finset ℕ) (b : ℕ → ℂ) :
    rawNonprincipalExpandedBranch w X Y κ εH εK H P G k g e S R b =
      ∑ h ∈ rawPrincipalHBranch S Q c g.val e.val,
        ∑ r ∈ R.filter (fun r => r.Coprime Q),
          rawNonprincipalProjectedBranchTerm w X Y κ εH εK H P G k g e h r b := by
  let p := c / c.gcd (cubeDivisorRoot g.val)
  letI : NeZero p := ⟨(raw_periodic_reduced_period_pos c (cubeDivisorRoot g.val)).ne'⟩
  letI : NeZero (p / e.val) := ⟨(divisorQuotient_pos e).ne'⟩
  letI : NeZero (Q / g.val) := ⟨(divisorQuotient_pos g).ne'⟩
  unfold rawNonprincipalExpandedBranch
  simp only [rawPrincipalCharacterSum, Finset.mul_sum]
  simp_rw [rawNonprincipalProjectedBranchTerm_eq_fiber]
  rw [rawPrincipal_sum_three_fibers_comm]
  apply Finset.sum_congr rfl
  intro h _
  exact rawPrincipal_sum_three_fibers_comm _ _ _ _ _

theorem rawNonprincipalExpandedBranch_eq_masks
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εH εK H P : ℝ)
    {c Q : ℕ} [NeZero c] [NeZero Q]
    (G : ZMod c → ZMod c → ℂ) (k : ℤ) (g : Q.divisors)
    (e : (c / c.gcd (cubeDivisorRoot g.val)).divisors)
    (S : Finset ℤ) (R : Finset ℕ) (b : ℕ → ℂ) :
    rawNonprincipalExpandedBranch w X Y κ εH εK H P G k g e S R b =
      ∑ h ∈ S, ∑ r ∈ R,
        if Int.gcd (h ^ 3) (Q : ℤ) = g.val ∧
          Int.gcd (h / (cubeDivisorRoot g.val : ℤ))
            ((c / c.gcd (cubeDivisorRoot g.val) : ℕ) : ℤ) = e.val then
          if r.Coprime Q then
            rawNonprincipalProjectedBranchTerm w X Y κ εH εK H P G k g e h r b
          else 0
        else 0 := by
  rw [rawNonprincipalExpandedBranch_eq_projected_sum]
  simp only [rawPrincipalHBranch, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro h _
  by_cases hh : Int.gcd (h ^ 3) (Q : ℤ) = g.val ∧
      Int.gcd (h / (cubeDivisorRoot g.val : ℤ))
        ((c / c.gcd (cubeDivisorRoot g.val) : ℕ) : ℤ) = e.val
  · simp only [hh, true_and, ite_true]
  · simp only [hh, ite_false, Finset.sum_const_zero]

/-- Both divisor indices are computed from the actual signed h on the
left. The right is their complete dependent finite partition. -/
theorem rawNonprincipal_pointwise_sum_eq_expanded
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εH εK H P : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ) (k : ℤ) (hk : k ≠ 0)
    (S : Finset ℤ) (R : Finset ℕ) (b : ℕ → ℂ) :
    letI : NeZero k.natAbs := ⟨(Int.natAbs_pos.mpr hk).ne'⟩
    (∑ h ∈ S, ∑ r ∈ R,
      rawNonprincipalPointwiseTerm w X Y κ εH εK H P G h k r b) =
      ∑ g : (c * k.natAbs ^ 2).divisors,
        ∑ e : (c / c.gcd (cubeDivisorRoot g.val)).divisors,
          rawNonprincipalExpandedBranch w X Y κ εH εK H P G k g e S R b := by
  letI : NeZero k.natAbs := ⟨(Int.natAbs_pos.mpr hk).ne'⟩
  symm
  simp_rw [rawNonprincipalExpandedBranch_eq_masks]
  rw [rawPrincipal_sum_two_fibers_comm]
  apply Finset.sum_congr rfl
  intro h _
  rw [rawPrincipal_sum_two_fibers_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [rawPrincipal_sum_gcd_masks]
  simp only [rawNonprincipalPointwiseTerm, dif_neg hk]

/-- At fixed d,e,xi,psi the only n dependence is the actual lifted
character and the Young amplitude. The Fourier coefficient is independent
of chi; its inverse indices and xi(epsilon) are retained explicitly. -/
noncomputable def rawNonprincipalSignedBranch
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εK H P : ℝ)
    {c Q : ℕ} [NeZero c] [NeZero Q]
    (G : ZMod c → ZMod c → ℂ) (k ε : ℤ) (g : Q.divisors)
    (e : (c / c.gcd (cubeDivisorRoot g.val)).divisors)
    (S : Finset ℤ) (R : Finset ℕ) (b : ℕ → ℂ) : ℂ := by
  let q := Q / g.val
  let p := c / c.gcd (cubeDivisorRoot g.val)
  let m := p / e.val
  let D := cubeDivisorRoot g.val * e.val
  letI : NeZero q := ⟨(divisorQuotient_pos g).ne'⟩
  letI : NeZero p := ⟨(raw_periodic_reduced_period_pos c (cubeDivisorRoot g.val)).ne'⟩
  letI : NeZero m := ⟨(divisorQuotient_pos e).ne'⟩
  exact ∑ ξ : DirichletCharacter ℂ m, ∑ ψ : DirichletCharacter ℂ c,
    (((P ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
      (unitFourierCoeff (signedSampledPeriodicFourier (m := m) G D k)
        (ξ⁻¹, ψ⁻¹) * ξ (ε : ZMod m))) *
      ∑ χ ∈ rawNonprincipalMellinCharacters q m ξ,
        (RawMellin.signedCharacterWeight χ (cubeDivisorRoot g.val ^ 3 / g.val) e.val ε *
          (gaussSum χ ZMod.stdAddChar / (q.totient : ℂ))) *
          rawSignedCharacterLatticeSum w X Y κ εK H P χ ξ ψ Q D k ε S R b

theorem rawNonprincipalExpandedBranch_eq_signed
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εK H P : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ) (k : ℤ) (hk : k ≠ 0)
    [NeZero k.natAbs] {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (g : (c * k.natAbs ^ 2).divisors)
    (e : (c / c.gcd (cubeDivisorRoot g.val)).divisors)
    (S : Finset ℤ) (R : Finset ℕ) (hS : ∀ h ∈ S, h = ε * |h|) (b : ℕ → ℂ) :
    rawNonprincipalExpandedBranch w X Y κ (ε : ℝ) εK H P G k g e S R b =
      rawNonprincipalSignedBranch w X Y κ εK H P G k ε g e S R b := by
  let p := c / c.gcd (cubeDivisorRoot g.val)
  letI : NeZero p := ⟨(raw_periodic_reduced_period_pos c (cubeDivisorRoot g.val)).ne'⟩
  letI : NeZero (p / e.val) := ⟨(divisorQuotient_pos e).ne'⟩
  letI : NeZero (c * k.natAbs ^ 2 / g.val) := ⟨(divisorQuotient_pos g).ne'⟩
  unfold rawNonprincipalExpandedBranch rawNonprincipalSignedBranch
  apply Finset.sum_congr rfl
  intro ξ _
  apply Finset.sum_congr rfl
  intro ψ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro χ _
  simpa only [mul_assoc] using
    rawOriginalCharacterCoeff_mul_characterSum_eq_signed w X Y κ εK H P
      k hk (Nat.pos_of_mem_divisors g.property) (Nat.dvd_of_mem_divisors g.property)
      (Nat.pos_of_mem_divisors e.property) (Nat.dvd_of_mem_divisors e.property)
      G hε χ ξ ψ S R hS b

noncomputable def rawNonprincipalSignedFrequency
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εK H P : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ) (k ε : ℤ)
    (S : Finset ℤ) (R : Finset ℕ) (b : ℕ → ℂ) : ℂ :=
  if hk : k = 0 then 0 else by
    letI : NeZero k.natAbs := ⟨(Int.natAbs_pos.mpr hk).ne'⟩
    exact ∑ g : (c * k.natAbs ^ 2).divisors,
      ∑ e : (c / c.gcd (cubeDivisorRoot g.val)).divisors,
        rawNonprincipalSignedBranch w X Y κ εK H P G k ε g e S R b

/-- The complete pointwise nonprincipal finite h,r sum is now a finite
sum in n at fixed d,e,xi,psi. No analytic input is assumed. -/
theorem rawNonprincipal_pointwise_sum_eq_signed
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εK H P : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ) (k : ℤ)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (S : Finset ℤ) (R : Finset ℕ) (hS : ∀ h ∈ S, h = ε * |h|) (b : ℕ → ℂ) :
    (∑ h ∈ S, ∑ r ∈ R,
      rawNonprincipalPointwiseTerm w X Y κ (ε : ℝ) εK H P G h k r b) =
      rawNonprincipalSignedFrequency w X Y κ εK H P G k ε S R b := by
  by_cases hk : k = 0
  · subst k
    simp [rawNonprincipalPointwiseTerm, rawNonprincipalSignedFrequency]
  · letI : NeZero k.natAbs := ⟨(Int.natAbs_pos.mpr hk).ne'⟩
    rw [rawNonprincipalSignedFrequency, dif_neg hk,
      rawNonprincipal_pointwise_sum_eq_expanded w X Y κ (ε : ℝ) εK H P G k hk]
    apply Finset.sum_congr rfl
    intro g _
    apply Finset.sum_congr rfl
    intro e _
    exact rawNonprincipalExpandedBranch_eq_signed w X Y κ εK H P G k hk hε g e S R hS b

/-- The outside positive k profile is preserved in the complete finite
block, including the defined zero nonprincipal term at k=0. -/
theorem rawNonprincipalPointwiseBlock_eq_signed
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y εK H P K : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (S T : Finset ℤ) (R : Finset ℕ)
    (hS : ∀ h ∈ S, h = ε * |h|) (b : ℕ → ℂ) :
    rawNonprincipalPointwiseBlock w X Y (ε : ℝ) εK H P K G S T R b =
      ∑ k ∈ T, (RawDyadic.positiveProfile (|(k : ℝ)| / K) : ℂ) *
        rawNonprincipalSignedFrequency w X Y (|(k : ℝ)| / K) εK H P G k ε S R b := by
  unfold rawNonprincipalPointwiseBlock
  apply Finset.sum_congr rfl
  intro k _
  rw [rawNonprincipal_pointwise_sum_eq_signed w X Y (|(k : ℝ)| / K) εK H P G k hε S R hS b]

#print axioms rawSignedNatSupport
#print axioms raw_signed_divisible_reconstruct
#print axioms raw_signed_nat_frequency_sign
#print axioms raw_signed_nat_frequency_quotient
#print axioms raw_signed_nat_frequency_quotient_natAbs
#print axioms rawSignedNatSupport_mem_iff
#print axioms raw_signed_divisible_sum
#print axioms raw_two_gcd_masks_dvd
#print axioms raw_two_gcd_mask_signed_sum
#print axioms rawNonprincipalMellinCharacters
#print axioms raw_original_signed_masked_summand
#print axioms rawSignedCharacterLatticeSum
#print axioms rawOriginalCharacterCoeff_mul_characterSum_eq_signed
#print axioms rawNonprincipalProjectedBranchTerm_eq_fiber
#print axioms rawNonprincipalExpandedBranch
#print axioms rawNonprincipalExpandedBranch_eq_projected_sum
#print axioms rawNonprincipalExpandedBranch_eq_masks
#print axioms rawNonprincipal_pointwise_sum_eq_expanded
#print axioms rawNonprincipalSignedBranch
#print axioms rawNonprincipalExpandedBranch_eq_signed
#print axioms rawNonprincipalSignedFrequency
#print axioms rawNonprincipal_pointwise_sum_eq_signed
#print axioms rawNonprincipalPointwiseBlock_eq_signed

end EllipticFirstMoment
