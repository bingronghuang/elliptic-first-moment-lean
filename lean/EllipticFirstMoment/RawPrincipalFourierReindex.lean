import EllipticFirstMoment.RawPrincipalMellinIdentity
import EllipticFirstMoment.RawSignedSupportBridge

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Actual Fourier-label fibers of the principal residue

The original indices are n,g,e,xi,psi,chi. Their Fourier label retains
the actual divisor modulus of xi; xi is never lifted to modulus c.
Each label fiber maps injectively to the existing original arithmetic
branch data. Reconstruction from the label and branch proves that no
complex summand is repeated or lost.

The label type is the existing PeriodicFourierLabels c, whose cardinal
is c*phi(c), at most c^2. This module gives the exact finite reindexing;
the analytic bound is applied to these actual fibers in the next module.
Source awaiting root-controlled compilation and printed-axiom review.
-/

namespace EllipticFirstMoment

open MeasureTheory DirichletCharacter
open scoped BigOperators Classical SchwartzMap

namespace RawPrincipalFourier

abbrev FrequencyDatum (c : ℕ) (n : ℕ+) :=
  Σ g : (c * (n : ℕ) ^ 2).divisors,
    Σ e : (c / c.gcd (cubeDivisorRoot g.val)).divisors,
      Σ ξ : DirichletCharacter ℂ (c / c.gcd (cubeDivisorRoot g.val) / e.val),
        DirichletCharacter ℂ c × DirichletCharacter ℂ (c * (n : ℕ) ^ 2 / g.val)

abbrev Datum (c : ℕ) := Σ n : ℕ+, FrequencyDatum c n

def signedFrequency (neg : Bool) (n : ℕ+) : ℤ :=
  if neg then -((n : ℕ) : ℤ) else ((n : ℕ) : ℤ)

def frequencySign (neg : Bool) : ℤ := if neg then -1 else 1

theorem frequencySign_spec (neg : Bool) :
    frequencySign neg = 1 ∨ frequencySign neg = -1 := by
  cases neg <;> simp [frequencySign]

theorem signedFrequency_natAbs (neg : Bool) (n : ℕ+) :
    (signedFrequency neg n).natAbs = n := by
  cases neg <;> simp [signedFrequency]

theorem signedFrequency_ne_zero (neg : Bool) (n : ℕ+) :
    signedFrequency neg n ≠ 0 := by
  intro h
  have hn := signedFrequency_natAbs neg n
  rw [h, Int.natAbs_zero] at hn
  exact n.pos.ne' hn.symm

theorem signedFrequency_abs_real (neg : Bool) (n : ℕ+) :
    |(signedFrequency neg n : ℝ)| = (n : ℕ) := by
  cases neg <;> simp [signedFrequency]

/-- Exactly the original principal condition, before any norm. -/
def Principal {c : ℕ} (x : Datum c) : Prop :=
  x.2.2.2.2.2 ∈ principalMellinCharacters
    (c * (x.1 : ℕ) ^ 2 / x.2.1.val)
    (c / c.gcd (cubeDivisorRoot x.2.1.val) / x.2.2.1.val) x.2.2.2.1

noncomputable def label {c : ℕ} [NeZero c] (x : Datum c) : PeriodicFourierLabels c :=
  periodicFourierLabel (cubeDivisorRoot x.2.1.val) x.2.2.1.val
    (Nat.dvd_of_mem_divisors x.2.2.1.property) x.2.2.2.1 x.2.2.2.2.1

def arithmeticDatum {c : ℕ} (x : Datum c) : PrincipalGaussFamilyDatum c :=
  ⟨x.1, x.2.1, x.2.2.2.2.2⟩

def branch {c : ℕ} [NeZero c] (x : Datum c) :
    PrincipalGaussBranchDatum c (label x).1.1.val :=
  ⟨(arithmeticDatum x, x.2.2.1.val),
    Nat.dvd_of_mem_divisors x.2.2.1.property, rfl⟩

/-- Reconstruct the complete original datum from a label and an
arithmetic branch. The only transport uses the actual modulus equality. -/
noncomputable def reconstruct {c : ℕ} [NeZero c] (l : PeriodicFourierLabels c)
    (x : PrincipalGaussBranchDatum c l.1.1.val) : Datum c :=
  ⟨x.val.1.1, x.val.1.2.1,
    ⟨x.val.2, Nat.mem_divisors.mpr ⟨x.property.1,
      (raw_periodic_reduced_period_pos c (cubeDivisorRoot x.val.1.2.1.val)).ne'⟩⟩,
    x.property.2.symm ▸ l.1.2, l.2, x.val.1.2.2⟩

theorem reconstruct_label_branch {c : ℕ} [NeZero c] (x : Datum c) :
    reconstruct (label x) (branch x) = x := by
  rcases x with ⟨n, g, e, ξ, ψ, χ⟩
  rfl

/-- The fiber projection retains n,g,chi,e, in exactly the type used
by the fixed-Fourier residue theorem. -/
def fiberBranch {c : ℕ} [NeZero c] (l : PeriodicFourierLabels c)
    (x : {x : Datum c // label x = l}) : PrincipalGaussBranchDatum c l.1.1.val :=
  ⟨(arithmeticDatum x.val, x.val.2.2.1.val),
    Nat.dvd_of_mem_divisors x.val.2.2.1.property,
    congrArg (fun z : PeriodicFourierLabels c => z.1.1.val) x.property⟩

theorem reconstruct_fiberBranch {c : ℕ} [NeZero c] (l : PeriodicFourierLabels c)
    (x : {x : Datum c // label x = l}) : reconstruct l (fiberBranch l x) = x.val := by
  rcases x with ⟨x, h⟩
  subst l
  exact reconstruct_label_branch x

theorem fiberBranch_injective {c : ℕ} [NeZero c] (l : PeriodicFourierLabels c) :
    Function.Injective (fiberBranch l) := by
  intro x y h
  apply Subtype.ext
  calc
    x.val = reconstruct l (fiberBranch l x) := (reconstruct_fiberBranch l x).symm
    _ = reconstruct l (fiberBranch l y) := congrArg (reconstruct l) h
    _ = y.val := reconstruct_fiberBranch l y

noncomputable def branchSet {c : ℕ} [NeZero c] (S : Finset (Datum c))
    (l : PeriodicFourierLabels c) : Finset (PrincipalGaussBranchDatum c l.1.1.val) :=
  (S.subtype (fun x => label x = l)).image (fiberBranch l)

/-- The literal residue component at one original full datum. -/
noncomputable def term {c : ℕ} [NeZero c]
    (G : ZMod c → ZMod c → ℂ) (w : 𝓢(ℝ × ℝ, ℂ))
    (X Y H P K : ℝ) (neg : Bool) (ε : ℤ) (R : Finset ℕ) (b : ℕ → ℂ)
    (x : Datum c) : ℂ := by
  letI : NeZero (c * (x.1 : ℕ) ^ 2 / x.2.1.val) := ⟨(divisorQuotient_pos x.2.1).ne'⟩
  let p := c / c.gcd (cubeDivisorRoot x.2.1.val)
  letI : NeZero p := ⟨(raw_periodic_reduced_period_pos c (cubeDivisorRoot x.2.1.val)).ne'⟩
  letI : NeZero (p / x.2.2.1.val) := ⟨(divisorQuotient_pos x.2.2.1).ne'⟩
  exact (RawDyadic.positiveProfile (((x.1 : ℕ) : ℝ) / K) : ℂ) *
    rawPrincipalSignedCharacterComponent true w X Y (((x.1 : ℕ) : ℝ) / K)
      (frequencySign neg : ℝ) H P G x.2.2.2.2.2 x.2.2.2.1 x.2.2.2.2.1
      (c * (x.1 : ℕ) ^ 2) x.2.1.val x.2.2.1.val (signedFrequency neg x.1) ε R b

theorem term_eq_fiber_integral {c : ℕ} [NeZero c]
    (G : ZMod c → ZMod c → ℂ) (w : 𝓢(ℝ × ℝ, ℂ))
    (X Y H P K : ℝ) (neg : Bool) (ε : ℤ) (R : Finset ℕ) (b : ℕ → ℂ)
    (l : PeriodicFourierLabels c) (x : {x : Datum c // label x = l}) :
    letI : NeZero l.1.1.val := ⟨(Nat.pos_of_mem_divisors l.1.1.property).ne'⟩
    term G w X Y H P K neg ε R b x.val =
      ((P ^ (-(3 / 2 : ℝ)) / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ t : ℝ, rawPrincipalResidueBranchTerm G l.1.2 l.2 w X Y H P K
          neg ε t b R (fiberBranch l x).val.1 (fiberBranch l x).val.2) := by
  rcases x with ⟨x, h⟩
  subst l
  let p := c / c.gcd (cubeDivisorRoot x.2.1.val)
  letI : NeZero p := ⟨(raw_periodic_reduced_period_pos c (cubeDivisorRoot x.2.1.val)).ne'⟩
  letI : NeZero (p / x.2.2.1.val) := ⟨(divisorQuotient_pos x.2.2.1).ne'⟩
  have hs : (frequencySign neg : ℝ) = if neg then -1 else 1 := by
    cases neg <;> simp [frequencySign]
  simpa only [term, label, periodicFourierLabel, fiberBranch, arithmeticDatum,
    signedFrequency, hs] using
    rawPrincipalSignedCharacterComponent_residue_eq_branch_integral
      G x.2.2.2.1 x.2.2.2.2.1 w X Y H P K neg ε b R (arithmeticDatum x) x.2.2.1.val

/-- Exact finite reindexing, valid for arbitrary complex summands of
the actual residue form. The actual Fourier label set is finite. -/
theorem sum_eq_label_branchIntegrals {c : ℕ} [NeZero c]
    (G : ZMod c → ZMod c → ℂ) (w : 𝓢(ℝ × ℝ, ℂ))
    (X Y H P K : ℝ) (neg : Bool) (ε : ℤ) (R : Finset ℕ) (b : ℕ → ℂ)
    (S : Finset (Datum c)) :
    (∑ x ∈ S, term G w X Y H P K neg ε R b x) =
      ∑ l : PeriodicFourierLabels c, by
        letI : NeZero l.1.1.val := ⟨(Nat.pos_of_mem_divisors l.1.1.property).ne'⟩
        exact rawPrincipalResidueBranchIntegral G l.1.2 l.2
          w X Y H P K neg ε b R (branchSet S l) := by
  rw [← Finset.sum_fiberwise S label (term G w X Y H P K neg ε R b)]
  apply Finset.sum_congr rfl
  intro l _
  letI : NeZero l.1.1.val := ⟨(Nat.pos_of_mem_divisors l.1.1.property).ne'⟩
  rw [← Finset.sum_subtype_eq_sum_filter]
  unfold rawPrincipalResidueBranchIntegral branchSet
  rw [Finset.sum_image (fun x _ y _ h => fiberBranch_injective l h), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  exact term_eq_fiber_integral G w X Y H P K neg ε R b l x

/-- The original finite n,g,e,xi,psi,chi range, with precisely its
principal condition. The outer positive support is supplied below. -/
noncomputable def indices (c : ℕ) (N : Finset ℕ+) : Finset (Datum c) :=
  (N.sigma (fun _ => Finset.univ)).filter Principal

theorem branchSet_spec {c : ℕ} [NeZero c] (N : Finset ℕ+) (l : PeriodicFourierLabels c)
    {z : PrincipalGaussBranchDatum c l.1.1.val} (hz : z ∈ branchSet (indices c N) l) :
    z.val.1.1 ∈ N ∧
      (changeLevel (Nat.dvd_lcm_left (c * (z.val.1.1 : ℕ) ^ 2 / z.val.1.2.1.val)
        l.1.1.val) z.val.1.2.2)⁻¹ ^ 3 *
        changeLevel (Nat.dvd_lcm_right (c * (z.val.1.1 : ℕ) ^ 2 / z.val.1.2.1.val)
          l.1.1.val) l.1.2 = 1 := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  have hxS : x.val ∈ indices c N := by simpa only [Finset.mem_subtype] using hx
  obtain ⟨hall, hprincipal⟩ := Finset.mem_filter.mp hxS
  have hn : x.val.1 ∈ N := (Finset.mem_sigma.mp hall).1
  rcases x with ⟨x, hlabel⟩
  subst l
  exact ⟨hn, (Finset.mem_filter.mp hprincipal).2⟩

theorem frequency_eq_sum {c : ℕ} [NeZero c]
    (G : ZMod c → ZMod c → ℂ) (w : 𝓢(ℝ × ℝ, ℂ))
    (X Y H P K : ℝ) (neg : Bool) (ε : ℤ) (R : Finset ℕ) (b : ℕ → ℂ) (n : ℕ+) :
    (RawDyadic.positiveProfile (((n : ℕ) : ℝ) / K) : ℂ) *
      rawPrincipalContourFrequency true w X Y (((n : ℕ) : ℝ) / K)
        (frequencySign neg : ℝ) H P G (signedFrequency neg n) ε R b =
      ∑ z : FrequencyDatum c n,
        if Principal (⟨n, z⟩ : Datum c) then term G w X Y H P K neg ε R b ⟨n, z⟩ else 0 := by
  rcases n with ⟨n, hn⟩
  cases n with
  | zero => omega
  | succ n =>
    cases neg <;>
      simp only [rawPrincipalContourFrequency, if_neg (signedFrequency_ne_zero _ _),
        signedFrequency_natAbs, rawPrincipalContourBranch, FrequencyDatum,
        Fintype.sum_sigma, Fintype.sum_prod_type, Principal, principalMellinCharacters,
        Finset.sum_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mul_sum, term, mul_ite, mul_zero] <;> rfl

/-- Exact original positive-frequency sum, before grouping by Fourier
labels. No estimate or enlargement of its arithmetic range occurs. -/
theorem positive_sum_eq_indices {c : ℕ} [NeZero c]
    (G : ZMod c → ZMod c → ℂ) (w : 𝓢(ℝ × ℝ, ℂ))
    (X Y H P K : ℝ) (neg : Bool) (ε : ℤ) (R : Finset ℕ) (b : ℕ → ℂ)
    (N : Finset ℕ+) :
    (∑ n ∈ N, (RawDyadic.positiveProfile (((n : ℕ) : ℝ) / K) : ℂ) *
      rawPrincipalContourFrequency true w X Y (((n : ℕ) : ℝ) / K)
        (frequencySign neg : ℝ) H P G (signedFrequency neg n) ε R b) =
      ∑ x ∈ indices c N, term G w X Y H P K neg ε R b x := by
  simp only [frequency_eq_sum, indices, Finset.sum_filter, Finset.sum_sigma]

/-- The exact positive support obtained from the original signed T.
Only the zero outside-profile terms are discarded. -/
noncomputable def positiveSupport (T : Finset ℤ) (K : ℝ) (neg : Bool) : Finset ℕ+ :=
  ((rawSignedNatSupport T 1 (frequencySign neg)).filter
    (fun n : ℕ => RawDyadic.positiveProfile ((n : ℝ) / K) ≠ 0)).subtype (fun n => 0 < n)

theorem profile_nonzero_pos {K : ℝ} {n : ℕ}
    (hn : RawDyadic.positiveProfile ((n : ℝ) / K) ≠ 0) : 0 < n := by
  have hh := RawDyadic.positiveProfile_support hn
  by_contra h
  have hz : n = 0 := Nat.eq_zero_of_not_pos h
  subst n
  norm_num at hh

theorem positiveSupport_profile (T : Finset ℤ) (K : ℝ) (neg : Bool)
    {n : ℕ+} (hn : n ∈ positiveSupport T K neg) :
    RawDyadic.positiveProfile (((n : ℕ) : ℝ) / K) ≠ 0 := by
  have h : (n : ℕ) ∈ (rawSignedNatSupport T 1 (frequencySign neg)).filter
      (fun n : ℕ => RawDyadic.positiveProfile ((n : ℝ) / K) ≠ 0) := by
    exact (Finset.mem_subtype (p := fun n : ℕ => 0 < n) (a := n)).mp hn
  exact (Finset.mem_filter.mp h).2

theorem positiveSupport_original_mem (T : Finset ℤ) (K : ℝ) (neg : Bool)
    {n : ℕ+} (hn : n ∈ positiveSupport T K neg) : signedFrequency neg n ∈ T := by
  have h : (n : ℕ) ∈ (rawSignedNatSupport T 1 (frequencySign neg)).filter
      (fun n : ℕ => RawDyadic.positiveProfile ((n : ℝ) / K) ≠ 0) := by
    exact (Finset.mem_subtype (p := fun n : ℕ => 0 < n) (a := n)).mp hn
  have hs := (rawSignedNatSupport_mem_iff T 1 (by decide) (frequencySign_spec neg) (n : ℕ)).mp
    (Finset.mem_filter.mp h).1
  cases neg <;> simpa [frequencySign, signedFrequency] using hs

theorem block_eq_positive_sum {c : ℕ} [NeZero c]
    (G : ZMod c → ZMod c → ℂ) (w : 𝓢(ℝ × ℝ, ℂ))
    (X Y H P K : ℝ) (neg : Bool) (ε : ℤ) (T : Finset ℤ)
    (hT : ∀ k ∈ T, k = frequencySign neg * |k|) (R : Finset ℕ) (b : ℕ → ℂ) :
    rawPrincipalContourDyadicBlock true w X Y (frequencySign neg : ℝ) H P K G ε T R b =
      ∑ n ∈ positiveSupport T K neg,
        (RawDyadic.positiveProfile (((n : ℕ) : ℝ) / K) : ℂ) *
          rawPrincipalContourFrequency true w X Y (((n : ℕ) : ℝ) / K)
            (frequencySign neg : ℝ) H P G (signedFrequency neg n) ε R b := by
  let F : ℤ → ℂ := fun k => (RawDyadic.positiveProfile (|(k : ℝ)| / K) : ℂ) *
    rawPrincipalContourFrequency true w X Y (|(k : ℝ)| / K)
      (frequencySign neg : ℝ) H P G k ε R b
  let A := rawSignedNatSupport T 1 (frequencySign neg)
  have hfilter : T.filter (fun k => ((1 : ℕ) : ℤ) ∣ k ∧
      k = frequencySign neg * |k|) = T := by
    apply Finset.filter_true_of_mem
    intro k hk
    exact ⟨one_dvd k, hT k hk⟩
  have hfirst : (∑ k ∈ T, F k) =
      ∑ n ∈ A, F (frequencySign neg * ((1 : ℕ) : ℤ) * (n : ℤ)) := by
    simpa only [hfilter, A] using raw_signed_divisible_sum T 1 (frequencySign neg) F
  have hzero (n : ℕ) (hn : RawDyadic.positiveProfile ((n : ℝ) / K) = 0) :
      F (frequencySign neg * ((1 : ℕ) : ℤ) * (n : ℤ)) = 0 := by
    cases neg <;> simp [F, frequencySign, hn]
  have hsecond : (∑ n ∈ A, F (frequencySign neg * ((1 : ℕ) : ℤ) * (n : ℤ))) =
      ∑ n ∈ A.filter (fun n : ℕ => RawDyadic.positiveProfile ((n : ℝ) / K) ≠ 0),
        F (frequencySign neg * ((1 : ℕ) : ℤ) * (n : ℤ)) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : RawDyadic.positiveProfile ((n : ℝ) / K) = 0
    · rw [if_neg (not_not_intro hn), hzero n hn]
    · rw [if_pos hn]
  have hthird : (∑ n ∈ A.filter (fun n : ℕ => RawDyadic.positiveProfile ((n : ℝ) / K) ≠ 0),
      F (frequencySign neg * ((1 : ℕ) : ℤ) * (n : ℤ))) =
      ∑ n ∈ positiveSupport T K neg,
        F (frequencySign neg * ((1 : ℕ) : ℤ) * ((n : ℕ) : ℤ)) := by
    symm
    convert (Finset.sum_subtype_of_mem
        (s := A.filter (fun n : ℕ => RawDyadic.positiveProfile ((n : ℝ) / K) ≠ 0))
        (p := fun n : ℕ => 0 < n)
        (fun n : ℕ => F (frequencySign neg * ((1 : ℕ) : ℤ) * (n : ℤ)))
        (fun n hn => profile_nonzero_pos (Finset.mem_filter.mp hn).2)) using 1 <;> rfl
  change (∑ k ∈ T, F k) = _
  rw [hfirst, hsecond, hthird]
  apply Finset.sum_congr rfl
  intro n _
  have hk : frequencySign neg * ((1 : ℕ) : ℤ) * ((n : ℕ) : ℤ) = signedFrequency neg n := by
    cases neg <;> simp [frequencySign, signedFrequency]
  rw [hk]
  dsimp only [F]
  rw [signedFrequency_abs_real]

/-- The complete original residue block is exactly a sum over its
actual Fourier labels of the already bounded branch-integral object. -/
theorem block_eq_label_branchIntegrals {c : ℕ} [NeZero c]
    (G : ZMod c → ZMod c → ℂ) (w : 𝓢(ℝ × ℝ, ℂ))
    (X Y H P K : ℝ) (neg : Bool) (ε : ℤ) (T : Finset ℤ)
    (hT : ∀ k ∈ T, k = frequencySign neg * |k|) (R : Finset ℕ) (b : ℕ → ℂ) :
    rawPrincipalContourDyadicBlock true w X Y (frequencySign neg : ℝ) H P K G ε T R b =
      ∑ l : PeriodicFourierLabels c, by
        letI : NeZero l.1.1.val := ⟨(Nat.pos_of_mem_divisors l.1.1.property).ne'⟩
        exact rawPrincipalResidueBranchIntegral G l.1.2 l.2 w X Y H P K neg ε b R
          (branchSet (indices c (positiveSupport T K neg)) l) := by
  rw [block_eq_positive_sum G w X Y H P K neg ε T hT R b,
    positive_sum_eq_indices, sum_eq_label_branchIntegrals]

#print axioms FrequencyDatum
#print axioms Datum
#print axioms signedFrequency
#print axioms frequencySign
#print axioms frequencySign_spec
#print axioms signedFrequency_natAbs
#print axioms signedFrequency_ne_zero
#print axioms signedFrequency_abs_real
#print axioms Principal
#print axioms label
#print axioms arithmeticDatum
#print axioms branch
#print axioms reconstruct
#print axioms reconstruct_label_branch
#print axioms fiberBranch
#print axioms reconstruct_fiberBranch
#print axioms fiberBranch_injective
#print axioms branchSet
#print axioms term
#print axioms term_eq_fiber_integral
#print axioms sum_eq_label_branchIntegrals
#print axioms indices
#print axioms branchSet_spec
#print axioms frequency_eq_sum
#print axioms positive_sum_eq_indices
#print axioms positiveSupport
#print axioms profile_nonzero_pos
#print axioms positiveSupport_profile
#print axioms positiveSupport_original_mem
#print axioms block_eq_positive_sum
#print axioms block_eq_label_branchIntegrals

end RawPrincipalFourier
end EllipticFirstMoment
