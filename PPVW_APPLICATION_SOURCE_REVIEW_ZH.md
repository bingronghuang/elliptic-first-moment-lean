# PPVW 应用的源码范围与对象边界

本轮新增两个源码模块，均已作者全文读回和 API 静查，root 全文独审通过，冻结等待唯一队列编译。它们没有完成原文的实际 Sha 推论，也没有完成全文第一矩。

## 本文自己的连接

PPVW 采用算术中心 s=1；本文采用解析中心 s=1/2。PPVWCentralNormalization 从已经固定的、与真实椭圆 Euler 系数一致的规范解析延拓定义平移
\[
L_{\mathrm{arith}}(s)=L_{\mathrm{an}}(s-\tfrac12).
\]
在显式经典延拓存在输入下，证明它是整函数并在 Re s>3 满足真实算术 LSeriesHasSum。另由恒等定理证明该版本的唯一性，再证明两个中心的实部精确相等；没有把中央点的可能发散 Dirichlet 级数直接求和。

PPVWModel 是真实原始非奇异整数短模型的子类型。源码证明其曲线非奇异、正文两种高度写法相同，以及 ppvwHeightFamily 与 heightFamily 的成员条件、基数和逐项求和相同。因此 PPVW 算术中央值平均精确等于本文 actualCentralAverage。结合已有“首矩除以族计数”的证明，得到 PPVW Conjecture 6.3.2 的常数、阈值及任意 ε 的完整版本。这里 hfirst : EllipticFirstMomentStatement 仍是本文尚未完成的命题，明确不是上游结果。

PPVW §5.1 本来就用唯一原始整数短模型枚举有理同构类。此处实现了该模型约定下的精确族对应，未另声称已完成所有几何有理同构的 Lean 分类接口。

## Sha 的明确边界

当前固定 mathlib 中存在一般 Galois 模的定义：

- Mathlib/RepresentationTheory/Homological/ContCohomology/Sha.lean；
- ContinuousCohomology.tateShafarevich 是局部限制映射核的交；
- 该文件第29行明确列出 TODO：在 EllipticCurve 中定义经典 Tate–Shafarevich 群。

因而库缺口不是“完全没有任何 Sha 定义”，而是尚未把真实椭圆曲线点的 Galois 模、所有局部域以及相应限制映射组装成椭圆曲线的 Sha。本文任务不重建这些上游基础。

PPVWExternalShaApplication 使用真实有理点群 E.curve.toAffine.Point 的 Module.rank ℤ 定义秩；保留 Cardinal 值，避免 finrank 对无限秩的零默认值。ExternalShaFamily 仅是明确标为外部的阿贝尔群族，没有声称已识别为实际 Sha。externalShaZero 在上述真实秩为零时取外部群的 Nat.card，其他秩取零；BSD 下有限性作为单独显式条件返回，因此不能把无限群的 Nat.card 默认值当成有限群阶。

BSD : Prop 同样只是外部命题占位。必须先把它识别为这些曲线的完整 BSD 假设，并把 ExternalShaFamily 识别为实际 Sha，才能实际实例化 PPVWTheorem642cExternalInput。该具名输入准确保留 PPVW, JEMS 21 (2019), Theorem 6.4.2(c) 的 BSD 和 Conjecture 6.3.2 前提；没有 RH 前提，没有使用 (b)，也没有使用近期 RH/BSD 声称。

最终 externalShaAverage_of_firstMoment 只验证这条条件应用的逻辑及前面的真实中央值/族转换。完整第一矩、外部群识别和 BSD 命题识别均未解除；不能列为 cor:sha-average 的实际证明完成。

## 源码快照

| 文件 | 显式声明 / axioms 打印 | SHA256 |
|---|---:|---|
| PPVWCentralNormalization.lean | 7定义 + 11定理 / 18 | 632F1D014FDBF7875DD2338D05F946539A13CC7E77BC930F63035A121FC0957A |
| PPVWExternalShaApplication.lean | 6定义 + 1结构 + 5定理 / 12 | AA36E1F0B40EB3D76545A945F0CA8E7EB5DAB25F9760F0E35D851E70085AE6F1 |

已扫描无 sorry、admit、axiom 或 unsafe 声明。打印指令尚未实际成功运行，不能报告已有公理输出。原文与冻结快照均未修改。

