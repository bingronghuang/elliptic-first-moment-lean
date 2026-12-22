# Latest manuscript and verification scope

[Chinese companion](LATEST_MANUSCRIPT.zh-CN.md)

This page concerns TeX SHA256 `7d7dd876331bc9d555a314e7d04054410cf75b7a604cc5e17bd4fec896e26192`. Compared with the manuscript frozen for `revision-main-017`, the statements of the main theorem `thm:first-moment` and the BSD corollary `cor:sha-average` are identical after line endings are normalized. The existing Lean proof of the unconditional upper and lower bounds and its certificate remain valid for their recorded scope.

The revised text reorders sections, expands several estimates, and states some existing arguments as separate lemmas. The comparison checks objects, hypotheses, parameters, logarithmic exponents, and dependencies section by section. The earlier description that “only GRH discussion and pagination changed” applied to the earlier `6da996…` manuscript; it does not describe this revision.

## Correspondence with the main proof

| Revised manuscript content | Correspondence |
|---|---|
| Primitive models, height, analytic central values, and the main theorem's quantifiers | Unchanged; the final declaration remains `actual_first_moment_logarithmic_statement`. |
| Local periodicity at 2 and 3, and the asymmetric approximate functional equation | Existing arguments are now named lemmas; the corresponding proofs include `SmallPrimeLocalPeriodicity` and `ActualAFE`. |
| Dirichlet character moments and the cubic Mellin kernel | Existing declarations retain the required quantifiers; see `DirichletPolynomialUniformMoment`, `DirichletCubicMomentAllRanges`, and `YoungCubicRealPhase`. |
| Short second moment, covariance, conductor tail, signed dual, transfer, and final height substitution | The mathematics and parameters of the main chain are unchanged. The revision displays intermediate formulas; see the [lower bound correspondence](../revision_20261222/manuscript_scope_checks/review-7d7dd876331b-aligned/LOWER_MAPPING.md). |
| Long mean | The exponents and error term are unchanged. The main term ratio is stated in a weaker form, and the additional sharp cutoff statement is removed. The stronger existing Lean results are retained. |
| Moving the upper bound after the lower bound | This changes the order of exposition. The upper bound still depends independently on the long mean and the short second moment; no circular proof is introduced. |

The [revision assessment](../revision_20261222/manuscript_scope_checks/review-7d7dd876331b-aligned/ASSESSMENT.md) and the section diffs in that directory record the comparison. These are mathematical correspondence records: Lean itself does not parse or certify TeX.

## Euler deletion for every positive integer

The revised `lem:deletion-bounds` uses the actual local Euler factors for every $v\ge1$. The original main proof only needs $(v,6)=1$, which was retained in its existing interface. The supplementary module `RevisionGeneralDeletion` directly uses mathlib's actual local polynomials at finite primes, including minimal local models at 2 and 3. It does not replace the actual coefficients at these primes by formal trace functions.

The supplement proves the normalization of the actual local polynomials, the exact expansion as a complex Dirichlet polynomial, coefficient support, a pointwise majorant, and a bound for the weighted sum of absolute coefficients. The separate classical input `EllipticGoodReductionConductorInput` is used to express good reduction as $p\nmid N_E$; its source is Silverman, second edition, Appendix C, §16, pp. 450–451. This is an identification of classical objects used for the manuscript's notation. It contains no deletion estimate, and the deletion coefficient bound does not depend on it. The original unconditional main theorem still has exactly its original 16 classical inputs. See the [general deletion scope](../revision_20261222/manuscript_scope_checks/review-7d7dd876331b-aligned/GENERAL_DELETION_SCOPE.md).

The supplement passed an actual build and an independent audit, recorded as `latest-main-001`: 621 project modules, 636 certified files, 15 endpoints, and 28 definitions. Both the build and the independent Lean check exited with code 0. The endpoint axiom reports list only the three standard foundational axioms; all recorded files and dependencies remained unchanged during the checks. The original 017 certificate and its 629 certified files were not modified.

See the [supplementary result](../revision_20261222/latest_revision/RESULT.md), [supplementary certificate](../revision_20261222/latest_revision/verification_runs/latest-main-001/certificate.json), and [complete declarations and axiom reports](../revision_20261222/latest_revision/verification_runs/latest-main-001/endpoints.log). The original 017 certificate is not presented as covering the new source files.

## Explicit exclusions and remaining boundaries

- The full generality of the new `lem:raw-fourier-block` for arbitrary smooth weights $W(h,k,r)$ in three variables has not been formalized. The actual Poisson/Fourier weight used in the paper's main proof is covered by the existing proof chain. The [general weight scope](../revision_20261222/manuscript_scope_checks/review-7d7dd876331b-aligned/GENERAL_WEIGHT_SCOPE.md) lists the available analytic tools and the interfaces that still need generalization.
- All remarks in the manuscript are excluded from this project's formal certification targets. No verification of those remarks is claimed. The current manuscript includes the logarithm-free upper bound under GRH, `rem:rh-upper`; the discussion of recent BSD results, `rem:recent-bsd`; and the central derivative remark, `rem:derivative-moment`.
- The BSD application retains the recorded boundary concerning identification of the external Sha groups and external BSD proposition with the full actual mathematical objects.

The classical upstream results and their explicitly listed standard adaptations are not reproved in this project. The machine proofs of the main theorem, the machine proofs of the supplementary interfaces, and the mathematical correspondence between manuscript and formal statements should be read with their respective versions and records.
