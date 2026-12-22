# 最新 TeX 与既有 Lean 认证的关系

本次审查对象为 TeX SHA256 `7d7dd876331bc9d555a314e7d04054410cf75b7a604cc5e17bd4fec896e26192`，已在本目录冻结。比较基准是 `revision-main-017` 使用的 `ecf949d30c51925347ea938d716bca12219f2966903be9ffb73713c17d9e362f`。本文件首先记录对应审查的结论；新增 Lean 补充的编译结果须以另行保存的记录为准。

## 主定理与原认证

`thm:first-moment` 和 `cor:sha-average` 的陈述在统一换行符后逐字相同，证据见 [声明比较](theorem_statements.json)。族的原始性条件、高度、中央值的解析归一化、上下界对数指数及量词没有改变。原 Lean 主定理及 017 证书可以保留，不因 TeX 的改写失效。

不过，这次不再只是 GRH 文字与分页变化。正文重排了上下界的顺序，补出了若干命名引理并展开了计算。旧记录中“除 GRH 和分页外全文逐字相同”的判断只适用于较早的 `6da996…` 稿件，不能用于本次 `7d7dd8…` 稿件。

## 已有证明可对应的修订

| 修订 | 对应判断 |
|---|---|
| `lem:small-prime-period` | 原有局部周期论证升格为引理；`SmallPrimeLocalPeriodicity.actual_localEulerFactor_congr` 已有在单个素数处原始的假设及 p⁷ 周期。 |
| `lem:asymmetric-AFE` | 原 AFE 和 Euler 删除卷积的展开；`ActualAFE`、`FullFormalModelDeletion` 已处理实际系数与缩放模型。 |
| `lem:raw-character-moments` | `DirichletPolynomialUniformMoment`、`DirichletCubicMomentAllRanges` 已保留共同系数、模数和非负积分高度的所需量词。经典 L 均方仍为具名输入。 |
| `lem:raw-cubic-mellin` | `YoungCubicRealPhase.realCubicMellinKernel_compact_bound` 已包含任意实相位、正尺度和所需导数控制。 |
| `log:short-second` | 假设和结论不变。旧一般多项式矩引理被删去，所需计算移入本证明；现有 `LogShortSecond` 仍可使用。 |
| `lf:main` | 长度和误差不变；精确主项比例弱化为 `1+O(d⁻¹)`，并删除了 sharp cutoff 的附加陈述。原形式化结果可保留其较强范围。 |
| `cov:hybrid`、`cov:smoothed-bound` | 共同系数版本和 Mellin 平滑原已实现；`max(2,…)` 与 Lean 的长度下限相容。 |
| 导子尾、signed dual、原始转移 | 计数、截断、参数和最终指数未变；详见 [下界对应记录](LOWER_MAPPING_ZH.md)。 |
| 独立上界小节 | 改成独立 section，并代入原有的小参数；没有引入对下界的循环依赖。 |

## 审查时发现的两处接口范围

1. 最新 `lem:deletion-bounds` 将实际 Euler 删除系数的估计写成对任意整数 `v≥1` 成立。主定理只使用 `(v,6)=1`，原实际模型封装也保留该条件。通用 Euler 多项式估计已有，但要把新引理的全部量词标作已验证，还应补齐实际 2、3 局部因子的统一接口。
2. 最新 `lem:raw-fourier-block` 独立量化任意三变量光滑权 `W(h,k,r)`。现有块估计的最终接口使用由二维 Schwartz 权构造的实际 Poisson/Fourier 振幅。论文主证明使用的实例已覆盖；新引理任意 W 的完整一般形式，不能仅凭该实例便标作全部形式化。

这两项是新独立引理与现有 Lean 接口的对应范围，不是已经发现主定理错误。第一项随后已由新增 `RevisionGeneralDeletion` 补齐，统一构建和独立审计均通过，见 [补充结果](../../latest_revision/RESULT_ZH.md)。第二项的完整任意 W 一般性仍未形式化，主定理所需实际权实例已有认证。因此原主定理证明可以继续使用，但不能声称新版各独立引理的全部量词都已形式化。

## 验证范围的推荐表述

> 论文无条件第一矩上下界已在明确列明的经典上游输入下由 Lean 形式化证明。验证记录固定稿件版本，并列明本文所用证明步骤与 Lean 声明的对应。条件性 GRH 上界及中央导数 remark 不在本次验证范围；BSD 应用保留记录中明确说明的外部 Sha 对象识别边界。

新增加的 `rem:derivative-moment` 是另一个数学结论，不能由旧第一矩证书自动覆盖。其是否应另行形式化不影响原无条件主定理。经典上游依照用户范围不重证，来源和标准适配须继续明列。

新增记录为 `latest-main-001`；017 原证据和标签均保留，以补充记录说明新增覆盖范围，不覆盖或改写历史证书。
