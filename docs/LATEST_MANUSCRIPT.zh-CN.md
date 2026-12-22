# 最新稿件与验证范围

[English](LATEST_MANUSCRIPT.md)

本页对应 TeX SHA256 `7d7dd876331bc9d555a314e7d04054410cf75b7a604cc5e17bd4fec896e26192`。与 `revision-main-017` 冻结稿比较，主定理 `thm:first-moment` 和 BSD 推论 `cor:sha-average` 的陈述在统一换行符后逐字相同。原无条件上下界 Lean 证明和证书继续保留。

最新正文重排了章节，展开了若干估计并将原有段落独立陈述为引理。本次逐节核对了对象、假设、参数、对数次数和依赖关系；不能继续沿用较早 `6da996…` 稿件“只有 GRH 和分页变化”的描述。

## 主证明的对应

| 最新稿内容 | 对应情况 |
|---|---|
| 原始模型、高度、解析中央值及主定理量词 | 未变；最终声明仍为 `actual_first_moment_logarithmic_statement`。 |
| 2、3 局部周期与非对称 AFE | 原证明升格成命名引理，已有 `SmallPrimeLocalPeriodicity`、`ActualAFE` 等对应。 |
| Dirichlet 字符矩与三次 Mellin kernel | 已有保留相应完整量词的声明；分别见 `DirichletPolynomialUniformMoment`、`DirichletCubicMomentAllRanges`、`YoungCubicRealPhase`。 |
| 短二阶矩、协方差、导子尾、signed dual、转移、最终高度替换 | 主链数学内容和参数未变；新版补出了中间公式，见 [下界对应表](../revision_20261222/manuscript_scope_checks/review-7d7dd876331b-aligned/LOWER_MAPPING_ZH.md)。 |
| 长均值 | 指数和误差不变；主项比例的陈述弱化，并删除 sharp cutoff 的附加陈述。原 Lean 中较强的结果保留。 |
| 上界移到下界后 | 是正文顺序调整；上界仍独立依赖长均值和短二阶矩，没有引入循环证明。 |

完整比较依据见 [对应审查](../revision_20261222/manuscript_scope_checks/review-7d7dd876331b-aligned/ASSESSMENT_ZH.md) 和该目录中的分节 diff。这些是数学对应记录；Lean 本身不解析或认证 TeX。

## 任意整数的 Euler 删除

`lem:deletion-bounds` 的新版陈述对任意 $v\ge1$ 使用实际局部 Euler 因子。原主证明只需 $(v,6)=1$，相应旧接口保留了该条件。补充模块 `RevisionGeneralDeletion` 直接采用 mathlib 的实际有限素位局部多项式，包含 2、3 的最小局部模型，不以形式迹函数替代这些素数的真实系数。

补充目标包括实际局部多项式的归一化、复 Dirichlet 多项式的精确展开、系数支撑、逐项 majorant 和加权绝对系数和界。识别“好约化”等同于“素数不整除算术导子”时，另列 `EllipticGoodReductionConductorInput`，依据 Silverman 第二版 C.§16，pp.450–451。它是经典对象识别，不包含待证删除估计；删除系数界本身不依赖这项输入。原无条件主定理仍只有原来的 16 项经典输入。

本补充已通过实际构建与独立审计，记录为 `latest-main-001`：621 个项目模块、636 个认证文件、15 个端点和 28 个定义，构建和独立 Lean 检查均退出 0。端点公理仅有标准三项，全部文件和依赖在检查前后保持一致。原 017 的 629 个认证文件和证书本体未被改动。

证据见 [补充结果](../revision_20261222/latest_revision/RESULT_ZH.md)、[补充证书](../revision_20261222/latest_revision/verification_runs/latest-main-001/certificate.json) 和 [完整声明与公理](../revision_20261222/latest_revision/verification_runs/latest-main-001/endpoints.log)。原 017 证书不作覆盖新增源文件的声明。

## 明确未纳入的内容

- 新 `lem:raw-fourier-block` 对任意三变量光滑权 $W(h,k,r)$ 的完整一般形式尚未形式化。论文主证明用到的实际 Poisson/Fourier 权已由原证明链覆盖；通用分析工具与尚待泛化的接口见 [一般权范围](../revision_20261222/manuscript_scope_checks/review-7d7dd876331b-aligned/GENERAL_WEIGHT_SCOPE_ZH.md)。
- 论文中的所有 remarks 均不列为本项目的形式化认证目标，不宣称已验证这些 remarks。当前稿件包括 GRH 无对数上界 `rem:rh-upper`、近期 BSD 结果讨论 `rem:recent-bsd` 和中央导数 `rem:derivative-moment`。
- BSD 应用仍保留外部 Sha 群及外部 BSD 命题与完整实际对象之间的识别边界。

经典上游及其明确列出的标准适配不在项目中重证。主定理的机器证明、补充接口的机器证明，以及稿件与形式化声明的数学对应，应结合各自的版本和记录阅读。
