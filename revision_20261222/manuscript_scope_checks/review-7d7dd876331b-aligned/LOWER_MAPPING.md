# Lower bound correspondence for the latest manuscript

[Chinese companion](LOWER_MAPPING_ZH.md)

This record compares the covariance, conductor tail, and final lower bound arguments in the [TeX snapshot in this directory](elliptic_curve_first_moment.tex) with the sources certified by `revision-main-017`. The latest TeX SHA256 is `7d7dd876331bc9d555a314e7d04054410cf75b7a604cc5e17bd4fec896e26192`; the TeX used for 017 has SHA256 `ecf949d30c51925347ea938d716bca12219f2966903be9ffb73713c17d9e362f`. The comparison uses the section diffs in this directory and the corresponding Lean declarations.

Within the lower bound scope examined, no mathematical change was found that requires changing Lean theorems, adding upstream assumptions, or reimplementing proofs. The revision mainly reorders arguments, expands intermediate estimates, and removes auxiliary notation. The original [017 certificate](../../verification_runs/revision-main-017/certificate.json) continues to certify its original sources. This is a manuscript correspondence review: **it did not rerun compilation and is not a new certificate for the entire latest manuscript**.

## Mathematics and parameters

The covariance lemma now directly states the version with common coefficients $a_n$; the earlier manuscript had already described this extension immediately after the lemma. In Lean, `covariancePolynomial_model_subset_prime_logarithmic` already quantifies over common complex coefficients `β,b`, each with norm at most one. The coefficient `β` does not vary with the model or twist. The main term remains $K\log(2M)$, and the error still includes $D^8$.

The smoothing truncation changes from $M=\max(1,VY^\xi)$ to $M=\max(2,VY^\xi)$, which is compatible with the certified interface's hypothesis $N\ge2$. The new displayed estimates `cov:smoothed-bound` and `bridge:dual-second-moments` expand estimates previously given in prose. The corresponding modules retain the Gamma mass on the vertical line, the actual conductor scales, and the logarithmic losses. Lean's general scale theorem explicitly supplies a polynomial bound on the scales and the corresponding constant dependence; the specific parameters used to conclude the paper satisfy those conditions.

The conductor tail lemma's statement, logarithmic power, and absence of a primitivity requirement are unchanged. The revision expands the Hensel/CRT counts and the bounds for ideals and units, and explicitly writes $F(a,b)\ne0$ in `tail:large-divisor`. The certified conductor tail theorem already includes the nonsingularity condition.

The lower bound still uses

$$
\delta=\min(\varepsilon/10,1/100),\qquad
\sigma=1/1000,\qquad
D=(\log Y)^{1+\delta},\qquad
W=(\log Y)^{11/18+\delta/2}.
$$

The removed auxiliary parameters are $T=D$, $L=\log Y$, $\nu=2/3+\sigma$, and $\xi=\sigma/4$. The division into large and small squareclasses, all scaling ranges, twist multiplicities, and the final exponent $101/18+(9/2)\delta$ are unchanged. The actual decomposition in `LogActualRawSignedDual` already uses `D` directly as the squareclass threshold.

## Correspondence with the latest labels

All declarations in the table belong to the namespace `EllipticFirstMoment`. File paths are relative to `lean/EllipticFirstMoment/` in the verification project. The relevant classical results remain explicit inputs; this textual review does not turn them into theorems proved within the project.

| Latest manuscript label or step | Existing Lean declaration and file |
|---|---|
| `cov:hybrid`, `cov:estimate` | `covariancePolynomial_model_subset_prime_logarithmic` and `actual_covariance_model_subset_prime_logarithmic`, in `LogActualPrimeCovarianceHybrid.lean`. |
| `cov:mellin-smoothing`, new `cov:smoothed-bound` | `actualDeletedCovariancePolynomial_moment_prime_logarithmic_of_mass` in `LogActualPrimeSmoothing.lean`; `actualDeletedCovariancePolynomial_sqrt_prime_loglog_bound` in `LogActualPrimeLogLine.lean`. Existing truncation and twist modules connect the finite truncation to the actual dual term. |
| `tail:ratio`, `tail:ratio-bound` | `log_tail_conductor_squareclass_bound` in `LogConductorTail.lean`; the preceding square divisor count is in `LogTailSquareDivisor.lean`. |
| New `bridge:dual-second-moments` | The covariance side uses the smoothing declarations above. The individual twist side uses `actual_twisted_deleted_family_log_mean` and the actual conductor family estimates in `LogActualIndividualDual.lean`. |
| `bridge:individual-squareclass` and summation of square roots | `log_compact_scaledModelWeight_conductor_class_mass` and `log_compact_sum_sqrt_conductorClassMass`, in `LogConductorClassScaled.lean`. |
| `bridge:small-v-dual`, `bridge:large-v-dual` | `actual_smallConductor_small_scaling_logarithmic_negligible`, `actual_largeConductor_all_scaling_logarithmic_negligible`, and `actual_large_scaling_logarithmic_negligible`, in their corresponding modules. |
| Complete actual signed dual | `actual_signed_deleted_dual_logarithmic_negligible` and `actual_rawTwist_dual_logarithmic_negligible`, in `LogActualRawSignedDual.lean`. |
| `bridge:twist-multiplicity` | `prime_square_divisor_card_log_bound`, `card_primeTwistCandidatesFrom_le`, and `weighted_fiber_log_le`, in `LogTwistMultiplicity.lean`. |
| `bridge:large-v-central` | `actual_largeScaling_raw_central_log_negligible`, in `LogCentralTailParameters.lean`. |
| `bridge:primitive-transfer` | `actual_rawTwist_primitive_transfer_logarithmic` in `LogPrimitiveTransfer.lean`. The actual family with small scaling factors is connected through `actual_smallScaling_raw_twist_transfer_logarithmic` in `LogSmallScalingTransfer.lean`. |
| Parameter balance, final height substitution, and lower bound | `LogLowerParameters.central_tail_balance`, `final_exponent`, and related declarations; `actual_first_moment_log_lower_of_small_scaling` in `LogLowerFromSmallScaling.lean`; the final declaration is `actual_first_moment_logarithmic_lower` in `LogActualFirstMomentLower.lean`. |

The former proposition label `bridge:lower` and equation label `bridge:conclusion` have been removed. The last row should now be associated with the lower bound in `eq:first-moment-bounds` of `thm:first-moment`. Moving the upper bound after the lower bound creates a forward reference. The latest text explicitly states its independent dependence on the long mean and the short second moment, without introducing a new circular dependency.

This record establishes correspondence only for the lower bound revisions described above. Unchanged certified source hashes, the continuing validity of existing Lean statements, and formal coverage of every sentence of the latest TeX are distinct claims. The section comparison and the specified declaration checks establish the lower bound correspondence; they do not automatically extend the completed scope to other parts of the new manuscript. See the [latest manuscript scope](../../../docs/LATEST_MANUSCRIPT.md) for the project-wide boundaries.

