# Archive guide

The primary documentation is in English. Start with the [README](../README.md), [proof coverage](../PAPER_COVERAGE.md), [latest manuscript comparison](LATEST_MANUSCRIPT.md), [classical inputs and references](UPSTREAM.md), and [reproduction guide](REPRODUCING.md).

## Frozen mathematical evidence

- [`revision-main-017`](../revision_20261222/verification_runs/revision-main-017/certificate.json) records the original logarithmic theorem audit.
- [`latest-main-001`](../revision_20261222/latest_revision/verification_runs/latest-main-001/certificate.json) records the supplement and preserves the earlier certified files and certificate.
- [`lean/`](../lean/) contains the certified project source closure and dependency lock files.
- The [current TeX snapshot](../revision_20261222/manuscript_scope_checks/review-7d7dd876331b-aligned/elliptic_curve_first_moment.tex) and [earlier manuscript PDF](../revision_20261222/source_snapshot/elliptic_curve_first_moment.pdf) are reading copies associated with the documented versions.

The certificate files identify exactly which bytes were audited. Source comments, log output, and historical machine paths have therefore been preserved, including any original Chinese notes. The English documentation explains the mathematical scope and reproduction procedure independently of these historical notes.

## English manuscript correspondence and summaries

- [Original logarithmic proof map](../revision_20261222/REVISED_PROOF_MAP.md).
- [Original audit result](../revision_20261222/RESULT.md), with its historical version identified.
- [Supplement result](../revision_20261222/latest_revision/RESULT.md).
- [Latest manuscript assessment](../revision_20261222/manuscript_scope_checks/review-7d7dd876331b-aligned/ASSESSMENT.md).
- [Lower-bound correspondence](../revision_20261222/manuscript_scope_checks/review-7d7dd876331b-aligned/LOWER_MAPPING.md).
- [General weights](../revision_20261222/manuscript_scope_checks/review-7d7dd876331b-aligned/GENERAL_WEIGHT_SCOPE.md).
- [Euler deletion](../revision_20261222/manuscript_scope_checks/review-7d7dd876331b-aligned/GENERAL_DELETION_SCOPE.md).

## Secondary Chinese documentation

The [Chinese README](../README.zh-CN.md), [Chinese input guide](UPSTREAM.zh-CN.md), [Chinese manuscript guide](LATEST_MANUSCRIPT.zh-CN.md), and [Chinese reproduction guide](REPRODUCING.zh-CN.md) are supplementary versions. English is the default entry point.

Files whose names end in `_ZH.md` retain the original Chinese source reviews and development notes. Their dates and intermediate statuses refer to the versions reviewed at the time. The [historical coverage index](../PAPER_COVERAGE.zh-CN.md) is also retained. The complete current input list, reference locations, and standard adaptations are available in English in [Classical inputs and references](UPSTREAM.md).

The earlier `revision-main-017` and `manuscript-7d7dd876` Git tags remain fixed. Documentation updates are made on the default branch without changing the repository URL or the frozen mathematical evidence.
