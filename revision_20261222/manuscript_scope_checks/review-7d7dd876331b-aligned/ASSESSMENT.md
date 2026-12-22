# Latest TeX and the existing Lean certification

[Chinese companion](ASSESSMENT_ZH.md)

The manuscript reviewed here has TeX SHA256 `7d7dd876331bc9d555a314e7d04054410cf75b7a604cc5e17bd4fec896e26192` and is frozen in this directory. The comparison baseline is SHA256 `ecf949d30c51925347ea938d716bca12219f2966903be9ffb73713c17d9e362f`, used by `revision-main-017`. This document records the correspondence assessment. Build results for the supplementary Lean work are recorded separately.

## Main theorem and the original certification

The statements of `thm:first-moment` and `cor:sha-average` are identical after line endings are normalized; see the [statement comparison](theorem_statements.json). The family's primitivity condition, height, analytic normalization of the central value, logarithmic exponents in both bounds, and quantifiers are unchanged. The existing Lean main theorem and the 017 certificate remain valid for their recorded scope.

This revision includes more than changes to GRH discussion and pagination. It reorders the upper and lower bounds, introduces several named lemmas, and expands calculations. The earlier conclusion that “the entire text is identical apart from GRH and pagination” applied only to the earlier `6da996…` manuscript, not to this `7d7dd8…` revision.

## Revisions covered by existing proofs

| Revision | Correspondence |
|---|---|
| `lem:small-prime-period` | The existing local periodicity argument is now a lemma. `SmallPrimeLocalPeriodicity.actual_localEulerFactor_congr` already includes primitivity at the individual prime and the $p^7$ period. |
| `lem:asymmetric-AFE` | The existing approximate functional equation and Euler deletion convolution are expanded. `ActualAFE` and `FullFormalModelDeletion` already handle actual coefficients and scaled models. |
| `lem:raw-character-moments` | `DirichletPolynomialUniformMoment` and `DirichletCubicMomentAllRanges` retain the required quantifiers for common coefficients, moduli, and nonnegative integration heights. The classical $L$-function mean square remains a named input. |
| `lem:raw-cubic-mellin` | `YoungCubicRealPhase.realCubicMellinKernel_compact_bound` already includes arbitrary real phases, positive scales, and the required derivative control. |
| `log:short-second` | Hypotheses and conclusion are unchanged. The earlier general polynomial moment lemma is removed and the required calculation is included in this proof. The existing `LogShortSecond` remains applicable. |
| `lf:main` | Length and error term are unchanged. The exact main term ratio is weakened to $1+O(d^{-1})$, and the additional sharp cutoff statement is removed. The existing formal result retains its stronger scope. |
| `cov:hybrid`, `cov:smoothed-bound` | The common coefficient version and Mellin smoothing were already implemented. The lower cutoff $M=\max(2,\ldots)$ is compatible with Lean's length hypothesis. |
| Conductor tail, signed dual, and primitive transfer | Counts, truncations, parameters, and final exponents are unchanged; see the [lower bound correspondence](LOWER_MAPPING.md). |
| Independent upper bound | The subsection becomes a separate section and substitutes the existing small parameters. It introduces no circular dependence on the lower bound. |

## Two interface boundaries found during the review

1. The revised `lem:deletion-bounds` states the bound for actual Euler deletion coefficients for every integer $v\ge1$. The main theorem only uses $(v,6)=1$, as did the existing actual model interface. General Euler polynomial estimates were already available, but covering all the new lemma's quantifiers required a uniform interface for the actual local factors at 2 and 3.
2. The revised `lem:raw-fourier-block` independently quantifies over arbitrary smooth weights $W(h,k,r)$ in three variables. The existing final block interfaces use the actual Poisson/Fourier amplitude constructed from a Schwartz weight in two variables. The instance used in the main proof is covered; that instance alone does not certify the new lemma for every $W$.

These are differences between the scope of newly separate lemmas and the existing Lean interfaces. They do not establish an error in the main theorem. The first item was subsequently completed in `RevisionGeneralDeletion`; the integrated build and independent audit both passed. See the [supplementary result](../../latest_revision/RESULT.md) and the [general deletion scope](GENERAL_DELETION_SCOPE.md). The original main theorem retains its 16 classical inputs. The additional good reduction/conductor identification is used only to express the local factor in the manuscript's conductor notation; the deletion coefficient bounds do not require it.

The full arbitrary-$W$ generality in the second item remains unformalized; see the [general weight scope](GENERAL_WEIGHT_SCOPE.md). The actual weight required by the main theorem is already certified. The existing main theorem proof can therefore be retained, but not every quantifier of every separately stated lemma in the latest manuscript is claimed to be formalized.

## Recommended description of the scope

> The paper's unconditional first moment upper and lower bounds have been formally proved in Lean relative to explicitly listed classical upstream inputs. The verification records fix the manuscript version and identify the Lean declarations corresponding to the proof steps used. All manuscript remarks are excluded from the formal certification targets, including the conditional GRH bound, the discussion of recent BSD results, and the central derivative remark. The BSD application retains the documented identification boundary for the external Sha objects.

The new `rem:derivative-moment` is a separate mathematical conclusion and is not automatically covered by the earlier first moment certificate. Its exclusion does not affect the original unconditional main theorem. Classical upstream results are not reproved within the agreed scope; their sources and standard adaptations remain explicitly listed.

The supplementary record is `latest-main-001`. The original 017 evidence and labels are retained. The supplement records additional coverage without replacing or rewriting the historical certificate.

