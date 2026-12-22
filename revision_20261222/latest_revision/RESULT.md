# Latest manuscript supplement: build and independent audit passed

This supplement corresponds to TeX SHA256 `7d7dd876331bc9d555a314e7d04054410cf75b7a604cc5e17bd4fec896e26192`. The main theorem and BSD corollary have the same statements as in the 017 snapshot, and the original unconditional upper- and lower-bound proofs are unchanged. The new `RevisionGeneralDeletion.lean` supplies actual Euler-deletion estimates for general natural-number scaling parameters `v`, including the primes 2 and 3.

The aggregate target is `EllipticFirstMoment.RevisionManuscriptAudit`. Its actual build completed 9665 Lake jobs. A separate Lean process printed 15 endpoints and 28 definitions. Both processes exited with code 0. The scan of 621 project modules found no prohibited constructs, and the audited endpoints used only the foundational axioms `propext`, `Classical.choice`, and `Quot.sound`.

All 636 certified files were unchanged between the checks. This set includes every one of the 629 files in the original 017 certificate and the original certificate itself. The import graph, compiler, and pinned dependencies also remained unchanged.

- [Supplementary certificate](verification_runs/latest-main-001/certificate.json)
- [Build log](verification_runs/latest-main-001/build.log)
- [Full declarations, classical inputs, and axiom output](verification_runs/latest-main-001/endpoints.log)
- [Run result](verification_runs/latest-main-001/result.json)
- [Post-build file checks](verification_runs/latest-main-001/after.json)

The main theorem still has the original 16 classical inputs. The additional `EllipticGoodReductionConductorInput` is used only to express the good-reduction indicator in the actual local polynomial as a conductor-divisibility condition. Its source is Silverman, second edition, Appendix C, §16, pp. 449–451. The deletion-coefficient estimates do not depend on this identification: they follow from the actual coefficients, the original Hasse input, and finite-product arguments. See the detailed [general-deletion note](../manuscript_scope_checks/review-7d7dd876331b-aligned/GENERAL_DELETION_SCOPE.md).

The extra generality of the revised standalone dyadic lemma for an arbitrary three-variable weight `W` has not been formalized in full. The Poisson/Fourier weights actually used in the main theorem are covered. All remarks are excluded, including the GRH bound, recent BSD commentary, and the central-derivative remark. The BSD application retains its external Sha-group and external BSD-proposition identification boundaries. The certificate concerns the explicitly listed Lean declarations; it does not automatically certify all TeX prose. See the [current coverage statement](../../PAPER_COVERAGE.md) and [latest manuscript scope](../../docs/LATEST_MANUSCRIPT.md) for the correspondence and qualifications.

After restoring the pinned dependencies, a complete new audit can be run from the repository root with an unused tag:

```bash
bash scripts/reproduce_latest.sh latest-rerun-001
```

The portable wrapper uses elan to locate the compiler specified by `lean-toolchain`. See the [reproduction guide](../../docs/REPRODUCING.md) for setup, direct build commands, and archive checks. The original 017 certificate and archive remain unchanged. The [Chinese result note](RESULT_ZH.md) is retained as auxiliary documentation.
