# 最新稿件下界部分与 Lean 声明的对应

本记录核对 [本目录冻结的 TeX](elliptic_curve_first_moment.tex) 中的协方差、导子尾及下界收尾，与 `revision-main-017` 认证源码的关系。最新 TeX 的 SHA256 为 `7d7dd876331bc9d555a314e7d04054410cf75b7a604cc5e17bd4fec896e26192`；017 所用 TeX 的 SHA256 为 `ecf949d30c51925347ea938d716bca12219f2966903be9ffb73713c17d9e362f`。比较依据是本目录的分节差异和对应 Lean 声明。

在所检查的下界范围，未发现需要改变 Lean 定理、增加上游假设或重新实现证明的数学变化。最新稿件主要重排证明、展开中间估计并消去辅助记号。原有 [017 证书](../../verification_runs/revision-main-017/certificate.json) 仍认证其原始源码；本记录是稿件对应审核，**没有重新编译，也不是认证最新全文的新证书**。

## 数学内容与参数

协方差引理现在直接陈述共同系数 $a_n$ 的版本，原稿已在引理后明确该推广。Lean 中 `covariancePolynomial_model_subset_prime_logarithmic` 本来就对共同复系数 `β,b` 量化，分别要求范数不超过一；`β` 不随模型或扭转改变。主项仍为 $K\log(2M)$，误差仍含 $D^8$。

平滑段的截断从 $M=\max(1,VY^\xi)$ 改为 $M=\max(2,VY^\xi)$，与已认证接口中的 $N\ge2$ 相容。新增 `cov:smoothed-bound` 和 `bridge:dual-second-moments` 把原来的文字估计展示出来；对应模块保留 Gamma 竖线质量、真实导子尺度以及对数损失。Lean 的通用尺度定理显式给出多项式尺度上界及其常数依赖，论文收尾处的具体参数满足这些条件。

导子尾引理的陈述、对数次数和无原始性要求均未改变。最新稿件补写了 Hensel/CRT 计数、理想数与单位数估计，并在 `tail:large-divisor` 中明写 $F(a,b)\ne0$。认证的导子尾定理本来就带非奇异条件。

下界仍使用

$$
\delta=\min(\varepsilon/10,1/100),\qquad
\sigma=1/1000,\qquad
D=(\log Y)^{1+\delta},\qquad
W=(\log Y)^{11/18+\delta/2}.
$$

删除的辅助参数是 $T=D$、$L=\log Y$、$\nu=2/3+\sigma$ 和 $\xi=\sigma/4$。大小平方类分割、各缩放范围、扭转重数和最终指数 $101/18+(9/2)\delta$ 均保持不变。`LogActualRawSignedDual` 中的实际分割已直接以 `D` 为平方类阈值。

## 最新标签对应

下表声明均在命名空间 `EllipticFirstMoment` 中；文件路径从验证项目根目录的 `lean/EllipticFirstMoment/` 起算。有关经典结果仍是明确输入，不因本次文字审核而变成项目内证明。

| 最新稿件标签或步骤 | 现有 Lean 声明与文件 |
|---|---|
| `cov:hybrid`、`cov:estimate` | `covariancePolynomial_model_subset_prime_logarithmic`、`actual_covariance_model_subset_prime_logarithmic`，`LogActualPrimeCovarianceHybrid.lean`。 |
| `cov:mellin-smoothing`、新增 `cov:smoothed-bound` | `actualDeletedCovariancePolynomial_moment_prime_logarithmic_of_mass`，`LogActualPrimeSmoothing.lean`；`actualDeletedCovariancePolynomial_sqrt_prime_loglog_bound`，`LogActualPrimeLogLine.lean`。有限截断与实际对偶项的连接使用既有截断、扭转模块。 |
| `tail:ratio`、`tail:ratio-bound` | `log_tail_conductor_squareclass_bound`，`LogConductorTail.lean`；其前置平方因子计数在 `LogTailSquareDivisor.lean`。 |
| 新增 `bridge:dual-second-moments` | 协方差侧使用上述平滑声明；单条扭转侧由 `actual_twisted_deleted_family_log_mean` 及 `LogActualIndividualDual.lean` 中的实际导子族估计接入。 |
| `bridge:individual-squareclass` 及平方根求和 | `log_compact_scaledModelWeight_conductor_class_mass`、`log_compact_sum_sqrt_conductorClassMass`，`LogConductorClassScaled.lean`。 |
| `bridge:small-v-dual`、`bridge:large-v-dual` | `actual_smallConductor_small_scaling_logarithmic_negligible`、`actual_largeConductor_all_scaling_logarithmic_negligible`、`actual_large_scaling_logarithmic_negligible`，分别位于同名主题模块。 |
| 全部实际 signed dual | `actual_signed_deleted_dual_logarithmic_negligible`、`actual_rawTwist_dual_logarithmic_negligible`，`LogActualRawSignedDual.lean`。 |
| `bridge:twist-multiplicity` | `prime_square_divisor_card_log_bound`、`card_primeTwistCandidatesFrom_le`、`weighted_fiber_log_le`，`LogTwistMultiplicity.lean`。 |
| `bridge:large-v-central` | `actual_largeScaling_raw_central_log_negligible`，`LogCentralTailParameters.lean`。 |
| `bridge:primitive-transfer` | `actual_rawTwist_primitive_transfer_logarithmic`，`LogPrimitiveTransfer.lean`；实际小缩放族由 `actual_smallScaling_raw_twist_transfer_logarithmic`，`LogSmallScalingTransfer.lean` 接入。 |
| 参数平衡、最终高度替换及下界 | `LogLowerParameters.central_tail_balance`、`final_exponent` 等；`actual_first_moment_log_lower_of_small_scaling`，`LogLowerFromSmallScaling.lean`；最终为 `actual_first_moment_logarithmic_lower`，`LogActualFirstMomentLower.lean`。 |

原来的 `bridge:lower` 命题和 `bridge:conclusion` 公式标签已删除，最后一项应改定位到 `thm:first-moment` 的 `eq:first-moment-bounds` 下界。上界移到下界之后，属于前向引用；最新稿件明确写出其独立依赖长均值和短二阶矩，没有引入新的循环依赖。

本记录只说明上述下界修订的对应。认证源码哈希不变、旧 Lean 声明仍有效，以及最新 TeX 的每句话是否均有形式化对应，是不同层次的结论；本次通过分节比较和指定声明检查建立下界的对应关系，不将新稿其他部分自动纳入完成范围。
