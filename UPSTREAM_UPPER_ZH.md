# 上界的经典输入边界与 Euler 删除证明

目标仍为 `source_snapshot/project/` 的冻结稿。本轮按用户最新授权，将真正经典的上游结果保留为带来源、假设和正规化的显式输入；本文自己的周期估计、多项式矩、Euler 删除及上界组合不因此成为输入。原稿和归档参考文献只读。

## 已核对归档原文的经典输入

| 输入 | 精确来源与已核对内容 | 本稿的使用方式与仍须证明的衔接 |
|---|---|---|
| 有理椭圆曲线的模性 | Breuil–Conrad–Diamond–Taylor, *On the modularity of elliptic curves over Q: wild 3-adic exercises*, JAMS 14 (2001), 843–939, Theorem A。本地 `metadata/text/05_BCDT.txt` 第 20 行明确：每个 `E/ℚ` 模性。 | 给实际椭圆曲线对应权 2 newform。不能据此直接假设本族平均估计；实际曲线、newform 系数与本项目定义的相容性需单独登记。 |
| 实际 L 函数解析延拓与函数方程 | Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Appendix C, §16, Theorems 16.3–16.4, p. 451；归档 `14_Silverman.txt` 约第 22508 行以后。16.3 给算术中心 1 的 `ξ_E(s)=N_E^(s/2)(2π)^(−s)Γ(s)L_ar(s,E)` 的整性和 `ξ_E(s)=wξ_E(2−s)`；16.4 给权 2 模形式与导子层数。 | 本稿用 `L(s,E)=L_ar(s+1/2,E)`，中心为 1/2。所用完成因子与算术完成函数仅相差不依赖 s 的正常数。不能混用中心 1 和 1/2 的系数与 Euler 因子。 |
| 精确不对称指数权 AFE | Young, *On the non-vanishing of elliptic curve L-functions at the central point*, PLMS (3) 93 (2006), 1–42, §1.2, equation (1)。归档 `16_Young.txt` 第 98–121 行：`UV=N`；`Y(u)` 由 `G(t)Γ(1+t)/t` 的 Mellin 积分定义；G 为偶的有界全纯函数，`G(0)=1`，附加所需导数衰减；原文明示 `G(t)=1` 时 `Y(u)=exp(−u)`。 | 可保留 `∀T>0, L(1/2,E)=S_T(E)+ε_E S_(N_E/T)(E)` 为显式经典输入。`S_T` 必须是实际 `∑ λ_E(n)/√n exp(−2πn/T)`，`N_E>0` 为实际导子，`ε_E∈{±1}` 为实际根数。原论文其他结果中的 GRH 假设不附加给这一来自函数方程的恒等式；亦不能由该恒等式取得任何本文矩估计。 |
| 好约化处 Hasse 界 | Silverman, Chapter V, Theorem 1.1, p. 138；归档 `14_Silverman.txt` 第 7159 行。原文对每条有限域 `E/𝔽_q` 给 `|#E(𝔽_q)−q−1|≤2√q`。 | 对好素数 `p` 得整数迹 `a_p=p+1−#E(𝔽_p)` 满足 `|a_p|≤2√p`，故解析正规化 `λ_E(p)=a_p/√p` 满足 `|λ_E(p)|≤2`。Hasse 本身不是坏约化公式，后者须用下一行。 |
| 实际局部 Euler 因子 | Silverman, Appendix C, §16, p. 449；归档 `14_Silverman.txt` 约第 22405–22444 行。好约化分母 `1−a_pT+pT²`；split multiplicative 为 `1−T`，nonsplit multiplicative 为 `1+T`，additive 为 1。 | 替换算术变量 `T=p^(−s−1/2)` 后，统一分母为 `1−λ_E(p)p^(−s)+g_p p^(−2s)`，其中 g 为好约化指示。坏约化时 λ 分别为 `p^(−1/2),−p^(−1/2),0`，所以仍有 `|λ_E(p)|≤2`。本项目的 `localCoeff` 正是这三个系数，不把局部多项式界本身当输入。 |
| 导子与最小判别式比较 | Silverman, Appendix C, Proposition 16.2, p. 450，是 **Ogg–Saito 公式** `f_v=ord_v(Δ_min)+1−m_v`，m_v 为最小 Néron 模型特殊纤维不可约分支数。本地 `14_Silverman.txt` 第 22479 行以后已核对。 | “导子整除最小判别式”是该公式连同 `m_v≥1` 的推论，不是原文定理的逐字陈述。再结合 `Δ_min` 整除短方程判别式和 `|−16(4a³+27b²)|≤32h(E)` 才得到本稿 `N_E≤32h(E)`。这些局部与初等组合须明确登记，不能将高度缩放因子或常数 32 一并藏入模性输入。 |
| 最小模型与变量变换 | Silverman, Chapter III, Table 3.1；Chapter VII, Proposition 1.3(d) 及相关最小模型讨论，正是冻结稿 `small_primes.tex` 所引。 | 可输入标准整变量变换与最小模型存在/缩放性质；`c₀=2⁷3⁷` 的共同周期和本稿全整数模型的 Euler 删除关系仍是本文须证明的结论。 |
| 中心值非负性 | Baruch–Mao, *Central value of automorphic L-functions*, GAFA 17 (2007), 333–384, Theorem 4.1；归档 `02_BM.txt` 第 719 行以后。原定理适用于中心特征平凡的不可约尖点 `GL₂(𝔸)` 表示，且先假定 `L(π,1/2)≠0`；S 包含所列坏处和分歧处，公式联系部分 L 值与 Whittaker 系数的模平方。 | 用于实际椭圆曲线的 `L(1/2,E)≥0` 是该定理的经典专门化和局部因子正性推论，必须把非零条件、系数/局部正规化及零值情形分开。不能写成“原定理无条件逐字声称所有形式整数模型中心值非负”。本模块不用该输入；稍后的正性扩大步骤才需要它。 |

这些归档核对记录区分“引用原文的定理”与“为本稿推导的专门化”。输入被写成带假设的 Lean 命题参数并不等于该经典定理已由 Lean 重新证明；最终报告应同时列出项目的标准基础公理和这些显式经典输入。

## 本文必须自行证明的部分

以下不能作为经典上游假设略去：

- `eq:scaling` 的原始短方程唯一整数缩放分解，以及 `h(v⁴a,v⁶b)=v¹²h(a,b)` 和权的精确变换。
- `eq:formal-L`：p|v 处全整数模型约化为 cusp，形式 Euler 因子为 1；其他素数处系数与原始曲线一致，进而得到明确的 Euler 删除。局部模型与实际系数之间的等同需要证明。
- `eq:deletion` 的有限积系数构造、其指数支持、在中心的正性、模型无关逐项 majorant 以及 `eq:rho-bound` 的有限积界。
- 删因子后的指数和等于 `∑ ρ(d)d^(−1/2)S_(U/d)` 的有限卷积及无限级数换序；`eq:deleted-AFE` 要逐项对 `T=U/d` 应用真正 base AFE。对偶长度必须为 `N_E d/U`。
- 由有限素数乘积进一步得到 `≪_ηv^η` 的数论估计，以及 `d≤v²` 和 `v^(−10)` 的精确长度/体积节省。
- `raw:periodic`、`raw:first-polynomial`、`raw:second-polynomial`：它们含本文额外周期、任意共同系数和所有长度的一致性。虽可使用经典 Poisson、字符正交、Dirichlet L 均方等工具，其最终估计不能作为外部输入。
- `eq:raw-smoothed`、`eq:variable-tail`、`eq:v-bound`、`eq:combined` 和最终上界：须由已证明的组件实际组合，并保留常数、阈值、η/ε 和模型无关条件。

## DeletedAFE 模块的对象与验收范围

`lean/EllipticFirstMoment/DeletedAFE.lean` 用有限指标类型标记删除的素数。实际应用可取 `{p // p∈primeFactors(v)}`，使每个素数只出现一次。每个局部系数向量为 `(1,−λ_p,g_p)`；对所有指数向量 `ν_p∈{0,1,2}` 取系数乘积和整数指标 `d=∏p p^(ν_p)`，再按相同 d 求和定义 `deletionCoeff`。因此它是指定有限 Euler 乘积的展开，不能选择任意含主结论的系数。

模型无关向量为 `(1,2,1)`。`deletionMajorant(p,d)` 只用删除素数和 d 构造，完全不含曲线系数或约化指示。应同时证明逐项 `|ρ_E(d)|≤deletionMajorant(p,d)` 和 majorant 的加权和等于 `∏p(1+2/√p+1/p)`；仅估计每个曲线的总和不足以在原稿后文合法取 `sup_E`。

本稿 `gcd(v,6)=1`，所以删除素数至少为 5。模块在这一实际范围用 `|λ_p|≤2` 直接证明 `1−λ_p/√p+g_p/p>0`，再证明有限积严格为正。这里不把原稿只针对好素数的更强平方下界强加给坏素数，也不遗漏 2、3 的排除条件。

`BaseAFE` 是明确标注的经典输入。`deleted_AFE` 本身须由有限系数展开和逐项 base AFE 推导，不能被列为输入。该声明仍是一个有显式上游参数的组合定理；只有将 S、L、N、ε、局部系数和实际曲线对象对接并完成上述模型/卷积衔接后，才可用于声称实际曲线的删因子公式已形式化。

## 已编译结果与真实边界

以下八模块均在固定的 Lean 4.36.0、mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 下实际运行 `scripts/lean.sh`，退出码为 0，且无编译警告。全部 112 个导出声明（111 个定理和 1 个 Northcott 实例）已逐项运行 `#print axioms`，依赖仅为 `propext`、`Classical.choice`、`Quot.sound`。完整项目的 `lake build` 另由主代理执行。

| 模块 | 实际完成内容 | 成功记录 |
|---|---|---|
| `DeletedAFE.lean`，29 个定理 | 具体有限 Euler 多项式的系数展开、除数支持、模型无关逐项 majorant、加权系数和、删除因子正性，以及逐项应用经典 base AFE 后的删除公式；保持精确对偶长度 `Nd/U`。 | `logs/deleted-afe-008.log` |
| `DeletedConvolution.lean`，11 个定理 | 定义输出整数 n 上的有限 Dirichlet 卷积，用单射 `m↦dm` 重排单项级数；由明确的多项式系数增长界证明可和性，再证明有限卷积与无限指数级数换序。将 base AFE 应用于这个具体卷积。 | `logs/deleted-convolution-001.log` |
| `DeletionPrimes.lean`，15 个定理 | 以 `v.primeFactors` 实例化删除素数，证明 `rad(v)^2` 的精确除数支持、`d≤v²`、`gcd(v,6)=1` 时删除因子的严格正性，并导出 `N≤X/v¹²` 下的 `Nd/U≤X/(Uv¹⁰)`。 | `logs/deletion-primes-003.log` |
| `DeletionGrowth.lean`，7 个定理 | 实证对每个 η>0 存在 Cη>0，使具体素数乘积、模型无关 majorant 加权和及所有允许模型的系数加权绝对和均至多 Cηv^η。常数在 v、局部系数和好约化指示之前量化。 | `logs/deletion-growth-002.log` |
| `DeletionLocal.lean`，15 个定理 | 对实际有限域 cubic character sum 证明 `(u⁴a,u⁶b)` 单位缩放不变；对整数模型证明 p∤v 时全部素数幂系数不变，p|v、p≠2 时正次系数为零；证明解析正规化除以 `(√p)^n`，并将 scaled model 的素数幂系数等同于具体逆 Euler 多项式的有限卷积。 | `logs/deletion-local-005.log` |
| `DeletionPowerSeries.lean`，16 个定理 | 把具体递推构造成 mathlib PowerSeries，证明二次逆多项式消去；通过保乘的 `ArithmeticFunction.ofPowerSeries` 得到真正 Dirichlet 卷积与素数幂系数公式，再由逐系数稳定证明无限形式 Euler 乘积的有限删除公式。 | `logs/deletion-power-series-003.log` |
| `DeletionArithmeticCoefficients.lean`，9 个定理 | 从算术单项式的卷积乘法出发，证明有限算术 Euler 逆因子乘积的第 n 个系数精确等于 `aggregate/deletionCoeff`；该乘积作用于任何算术函数后的第 n 个系数精确等于已定义的 `deletedDirichletCoeff`。 | `logs/deletion-arithmetic-006.log` |
| `HighPrimeModelDeletion.lean`，9 个定理及 1 个实例 | 从 p>3 的具体 cubic character sum 构造全局形式 Euler 系数；证明 `(v⁴a,v⁶b)` 缩放就是有限 Euler 删除，并得到每个 n 上的具体卷积等式。`gcd(v,6)=1` 时支持为 `rad(v)^2`，再在明确的多项式增长条件下接通无限指数和。 | `logs/high-prime-model-004.log` |

成功日志末尾记录了命令、源码 SHA256、退出码和记录时间；较早失败日志原样保留，不能据其中的中间 `sorryAx` 输出评价最终成功版本，也不能把失败日志当作通过证据。

`DeletionGrowth` 的证明只用初等有限积估计。每个 p≥1 的局部 majorant 因子至多 4；固定 η>0，选择 Nη 使 p≥Nη 时 p^η≥4。小于 Nη 的不同整数至多 Nη 个，故整个乘积至多 `4^Nη(∏p|v p)^η≤4^Nηv^η`。这同时证明了常数的模型无关性，不使用任何尚未形式化的素数分布输入。

`DeletionLocal` 中的 `primeCubicCoeff` 从具体有限域三次字符和及好约化指示定义，不含系数缩放或删除的假设。它适用于本稿 p>3 处的形式局部系数；p=2、3 处仍须用本稿的单独小素数周期约定。局部卷积在每个素数幂指数 n 上真实求和，得到常数项 1、其他项 0；这补上了局部有理因子恒等式与系数恒等式之间的一步。

`DeletionPowerSeries.eulerArithmetic_delete_finite` 是自然数系数上的算术函数恒等式，乘法为 Dirichlet 卷积。标签 p 的 `Northcott` 条件只说明每个有界标签集合有限；据此从 mathlib 的 `tendsTo_eulerProduct_ofPowerSeries` 取得逐系数稳定，再对每个 n 的有限除数对同时取稳定阈值。它没有假设任何本文解析平均估计，也没有假设待证的有限 Euler 删除恒等式。

`HighPrimeModelDeletion.highPrimeModel` 按定义只含 p>3 的 Euler 因子，因而不是论文含 2、3 特殊周期约定的完整形式系数，也不是实际椭圆曲线的 L 函数。它的全局删除系数恒等式现已证明，未把该恒等式当作结构字段或外部假设。证明中的 Northcott 实例由自然数有界集合的有限性证明；缩放公式由 `primeCubicSeries_scale`、无限形式 Euler 删除和明确的有限系数聚合依次推出。

目前尚未完成：将局部 cubic 系数与原始椭圆曲线的实际坏约化因子接通；证明并接入 2、3 处的本文周期约定，从 p>3 的全局形式系数扩展到论文完整形式系数；将 L、N、ε 与实际曲线对象接通；从 Hasse 与实际 Euler 局部公式导出本项目序列的多项式增长界；以及核心周期和矩估计与最终上界。`BaseAFE` 是带来源的显式经典输入，系数增长界亦在指数和定理的参数中明确出现。上述通过结果没有把这些剩余输入宣布为已形式化，也没有完成全篇认证。
