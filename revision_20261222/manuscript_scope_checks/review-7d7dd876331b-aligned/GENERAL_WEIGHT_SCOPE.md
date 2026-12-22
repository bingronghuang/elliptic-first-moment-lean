# General weight scope of the revised dyadic lemma

[Chinese companion](GENERAL_WEIGHT_SCOPE_ZH.md)

Reviewed manuscript SHA256: `7d7dd876331bc9d555a314e7d04054410cf75b7a604cc5e17bd4fec896e26192`. This record explains the relationship between the quantifiers in `lem:raw-fourier-block` and the existing Lean interfaces. The manuscript, Lean proofs, and `revision-main-017` certificate were not changed during this scope review.

## Conclusion

The existing Lean proof chain covers the Poisson/Fourier weight actually used to prove the paper's upper and lower bounds. The revision states the dyadic estimate separately for arbitrary smooth weights `W(h,k,r)` in three variables. A complete Lean endpoint with this additional generality has not been implemented. The certification of the main theorem and its required proof chain can therefore be retained, but the full arbitrary-weight quantifiers of the new lemma are not claimed to be formalized.

This is a difference in the scope of the existing Lean declarations; it does not establish a mathematical error in the paper. Covering general weights requires more than changing documentation or renaming the existing instance. It does not require the classical upstream results to be reproved.

## The weight used in the paper

Line 432 of `raw_section.new.tex` in this directory explicitly gives the weight used in the application:

$$
W(h,k,r)=(P/r)^{3/2}\widehat w(Ah/(cr),Bk/(cr)),
$$

multiplied by smooth dyadic cutoffs. Equation `raw:essential-lengths` gives uniform decay of its rescaled derivatives. After fixing the signs and setting $\kappa=|k|/K$, this has exactly the form handled by `RawDyadic.amplitude`: its parameters are $X=AH/(cP)$ and $Y=BK/(cP)$, and the normalized variables are $(|h|/H,r/P)$. The cutoff in $k$ remains in the outer sum. The original finite sum also retains the Gauss factor and the $r^{-3/2}$ normalization; the formal proof covers these objects and their connections, as well as the final exponent calculations.

The relevant definitions and theorems are:

| Content | Lean location |
|---|---|
| Actual normalized amplitude, including the Fourier transform, the $r^{-3/2}$ normalization, and cutoffs | `RawDyadicAmplitude.lean:136`, `RawDyadic.amplitude` |
| Actual original dyadic summand and finite block | `RawPeriodicCharacterSplit.lean:213` and `:227`, `rawPeriodicOriginalDyadicTerm` and `rawPeriodicOriginalDyadicBlock` |
| Equality of the original finite sum with its principal and nonprincipal character contributions | `RawPeriodicCharacterSplit.lean:257`, `rawPeriodicOriginalDyadicBlock_eq_principal_add_nonprincipal` |
| Bound for the actual complete block | `RawOriginalDyadicBound.lean:30`, `rawPeriodicOriginalDyadicBlock_complete_bound` |
| Summation of the actual blocks, retaining all four sign choices and effective lengths below one | `RawOriginalDyadicSummation.lean:161` and `:315` |

The [build result](../../verification_runs/revision-main-017/result.json) for `revision-main-017` records exit code 0 for both the main target and the endpoint check. The certificate's frozen import graph includes the actual original block and summation chain above. No certified files were changed and no new Lean compilation was run during this scope review.

## Existing general analytic tools

The principal analytic tools for general weights already have corresponding declarations and can be reused in a later extension. These declarations alone do not connect the full finite sum for an arbitrary three-variable weight.

| Existing declaration | Generality and dependencies |
|---|---|
| `YoungCubicGeneralKernel.lean:225`, `youngCubicMellinKernel_compact_bound_any_eta` | Arbitrary smooth compactly supported $F$ in two variables. The finite derivative order and constant are chosen before $F$, scales, phase, and frequencies. |
| `YoungCubicRealPhase.lean:223`, `realCubicMellinKernel_compact_bound` | The corresponding cubic phase integral for arbitrary real phase parameters, matching the revised `lem:raw-cubic-mellin`. |
| `RawWeightedMellinKernel.lean:52`, `raw_weighted_mellin_vertical_bound` | Joint integrability and a character-weighted integral bound for an arbitrary measurable Mellin kernel with the prescribed transverse and longitudinal decay. The Dirichlet mean square is an explicit classical input. |
| `YoungCubicShiftedFormula.lean:63`, `youngCubicDirichlet_nonprincipal_hasSum_shifted_iterated` | An identity between the actual lattice sum and the shifted integral for arbitrary smooth compactly supported $F$ in two variables. Its kernel input can be supplied by `youngCubicMellinKernelInput_proved`. |
| `RawNonprincipalCommonCoefficients.lean:133`, `youngCubic_lattice_range_sum_eq_tsum` | Conversion between finite and infinite lattice sums for general $F$. |
| `RawPrincipalFiniteSums.lean:146`, `raw_principal_finite_absolute_sum` | Arbitrary weights with a pointwise norm bound, retaining the length gain from counting divisible frequencies. |

These declarations have proof bodies in the existing sources. Their respective build coverage is recorded in the original build and coverage records. This scope review did not rerun those modules and does not present a local integral estimate as a new certificate for the complete arbitrary-weight lemma.

## Connections that still need generalization

The existing final endpoints `rawNonprincipalPointwiseBlock_manuscript_bound` (`RawNonprincipalManuscriptBound.lean:115`) and `rawPrincipalDyadicBlock_bound` (`RawPrincipalDyadicBlock.lean:387`) both quantify over `w : 𝓢(ℝ × ℝ, ℂ)` and construct the weight through `RawDyadic.amplitude w ...`. They do not quantify over arbitrary `W`. Their intermediate objects retain this specialized shape:

| Connection | Modules or declarations still using the specialized amplitude |
|---|---|
| Original finite sum and decomposition into character projections | `RawPeriodicCharacterSplit.lean` |
| The substitution $h=Dz$, two gcd decompositions, and rearrangement by sign | `RawNonprincipalReindex.lean:251`, `rawSignedCharacterLatticeSum`, and the subsequent reindexing theorems in that file |
| Compact support and passage from the complete finite sum to an infinite sum | `RawNonprincipalCompleteSupport.lean:112` |
| Passage from the finite sum to the shifted Mellin integral | `RawNonprincipalMellinIdentity.lean:76` |
| Finite character sums, integration order, and common coefficients | `RawNonprincipalMellinIntegrability.lean:133` and `:173` |
| Actual product integral and its weighted bound | `RawNonprincipalMellinBound.lean:53` and `:93` |
| Divisor branches and the outer sum over $k$ | `RawNonprincipalDivisorTotal.lean:205` and `:279` |
| Principal character contribution and recombination of the original block | `RawPrincipalDyadicBlock.lean` and `RawOriginalDyadicBound.lean` |

A future extension can fix $k$ and use the normalized section $F_k(u,v)=W(\varepsilon_HHu,k,Pv)$, taking $U=H/D$ after the substitution $h=Dz$. This section must be connected to the finite sums and character decompositions above. Its uniform finite derivative bounds must be derived from the rescaled derivative hypotheses on $W$, with all constants chosen before $k,D,H,K,P$ and the other varying parameters. The existing general kernel and contour-shift tools can handle such a section; a new theory of three-variable Mellin transforms is not the identified requirement. The remaining work is to generalize several layers of objects and estimates, which is more than an endpoint alias or a documentation change.

This review retains the certified proof chain for the actual weight and records its generality boundary for the public scope description. It added no partial kernel module, assumed no target estimate, and did not narrow the manuscript's lemma. The [latest manuscript scope](../../../docs/LATEST_MANUSCRIPT.md) records the complete project boundaries, including all remarks and the BSD application.

