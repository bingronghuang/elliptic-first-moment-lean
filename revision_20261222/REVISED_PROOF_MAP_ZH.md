# 优化稿无条件证明的对应表

本表按 017 冻结稿的标签编写。后续 `7d7dd8…` 稿件删除或新增了部分标签；最新对应及一般权引理的范围边界见 [修订审核](manuscript_scope_checks/review-7d7dd876331b-aligned/ASSESSMENT_ZH.md) 和 [下界对应表](manuscript_scope_checks/review-7d7dd876331b-aligned/LOWER_MAPPING_ZH.md)。旧表保留作历史定位。

本表列出优化稿新增或改变的证明。下表无条件主链所列声明均已纳入 revision-log-014 的成功构建（9661 jobs，退出码 0，源码前后无变化）。经典输入按用户范围不重证，见 UPSTREAM_REVISED_ZH.md。未改变的局部系数、函数方程适配及长均值基础步骤，另见旧稿 ../PAPER_COVERAGE.md；旧证书不被用来替代本次新端点的编译。

| 稿件标签或步骤 | Lean 对应及完成范围 |
|---|---|
| thm:first-moment、eq:first-moment-upper | actual_first_moment_logarithmic_upper：实际中央值的完整优化上界。 |
| thm:first-moment、bridge:conclusion | actual_first_moment_logarithmic_lower：对每个 ε>0、每个充分大的实数 X 的完整优化下界。 |
| 联合上下界 | actual_first_moment_logarithmic_statement：最终仅保留 16 项具名经典输入。 |
| log:short-second、log:short-second-bound | formal_short_second_logarithmic、formal_short_second_logarithmic_scaled：精确对数二阶矩及缩放版本。 |
| log:local-second、cov:complete-main | LogPrimeProduct、LogCovarianceComplete：真实局部平均、Mertens 乘积适配及完整协方差主项。 |
| lf:main 的扭转部分、bridge:unsigned | rawTwistFormalMean_long_smoothed_bound、actual_rawTwist_unsigned_logarithmic：实际扭转长均值及真实素数整和，保留 prime cardinality。 |
| lf:main 的未扭转部分 | UntwistedLongFiniteMain、UntwistedLongMain：有限主项、去奇异、指数平滑与 sharp 版本、正常数。 |
| log:upper-unsigned、log:upper-dual-norm | UntwistedLongSmoothedBound、LogUpperFiniteMean、LogUpperDeletion：实际 unsigned 均值、有限/无限平均、Euler 删除和全部缩放求和。 |
| eq:gamma-integral | 通用积分为 ClassicalGammaVerticalLogInput；GammaLogSmoothing 及实际 Mellin 模块证明本文的积分适配。 |
| cov:hybrid、cov:mellin-smoothing | prime_covariance_hybrid_logarithmic、LogActualPrimeCovarianceHybrid、LogActualPrimeSmoothing、LogActualPrimeLogLine：保留 K log N 的协方差和实际模型平滑。 |
| tail:ratio、tail:small-divisor、tail:norm-equation、tail:large-divisor、tail:square-divisor | LogTailNormEquation、LogTailSmallDivisor、LogTailLargeDivisor、LogTailSquareDivisor、LogConductorTail：锐对数尾计数，保留非奇异条件。 |
| bridge:rho | LogDeletionAverage、LogDeletionSeries：实际删除乘积的线性平均、十次尾和和 s>1 级数；通用卷积/Abel 工具为明确经典输入。 |
| bridge:individual-squareclass、bridge:small-v-dual | LogConductorClassScaled、LogActualIndividualDual、LogActualSmallConductorNegligible、LogActualLargeConductorAllScales：逐类质量、小导子 signed 整和、大导子所有缩放范围及最终误差消失。 |
| bridge:large-v-dual、极短长度补集 | LogVeryShortScalingDual、LogShortScaleSupport、LogActualLargeScalingNegligible：实际对偶项的全部缩放范围，含有界高度与极短长度。 |
| 全部实际 signed dual | actual_signed_deleted_dual_logarithmic_negligible、actual_rawTwist_dual_logarithmic_negligible：精确有限分割与 canonical 重排；未把此估计作为最终外部条件。 |
| bridge:twist-multiplicity、bridge:primitive-transfer | LogTwistMultiplicity、actual_rawTwist_primitive_transfer_logarithmic、LogSmallScalingTransfer：真实扭转重数、删除权平均和实际原始曲线转移。 |
| bridge:large-v-central | LogLargeCentralTail、LogCentralTailParameters：使用独立已证上界移去中央值的大缩放尾。 |
| bridge:raw-lower 至小缩放下界 | LogRawLowerAssembly：unsigned 均值、精确 AFE、signed dual 和中央尾合并；其内部条件由最终 LogActualFirstMomentLower 实例化。 |
| 最终高度和指数 | LogLowerParameters.height_change、height_lower_assembly、LogLowerFromSmallScaling：显式 Y=X/[L(log X)^(6(1+δ))]，覆盖每个充分大 X；最终指数 101/18+9δ/2≤101/18+ε。 |
| 原 epsilon 形式、BSD 下 PPVW 应用 | LogConsequences、actual_logarithmic_first_moment_external_sha_application：强对数结论推出原 epsilon 结论，再接具名 PPVW/BSD 输入；外部 Sha 对象识别边界仍明确保留。 |
| GRH remark 及相关公式 | 按用户最新指示排除，不作完成声明，也不进入聚合入口。 |

独立新版聚合入口是 EllipticFirstMoment.LogRevision。verify_log_revision.py 已在 verification_runs/revision-main-017 完成源码扫描、公理打印、完整类型和前后哈希审计，构建及独立端点检查均为退出码 0；certificate.json 已发布。
