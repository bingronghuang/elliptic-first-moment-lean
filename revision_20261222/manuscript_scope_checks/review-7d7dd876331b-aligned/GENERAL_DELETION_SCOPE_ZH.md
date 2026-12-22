# 任意删除整数的实际 Euler 因子

核查稿件 SHA256：`7d7dd876331bc9d555a314e7d04054410cf75b7a604cc5e17bd4fec896e26192`。
本说明对应 `eq:deletion` 与 `lem:deletion-bounds`，不改动原论文或 `revision-main-017` 认证源码。

新增模块为 `EllipticFirstMoment.RevisionGeneralDeletion`。其局部多项式直接取 mathlib 的 `WeierstrassCurve.localPolynomial`，在有理素数对应的有限完备化上，使用 mathlib 选取的最小 Weierstrass 方程。这里包括素数 2、3，未将短方程在这两个素数处误作最小方程。

实际删除系数通过有限乘积展开定义。新增证明把实际素数 Dirichlet 系数识别为局部多项式一次项的相反数，再按平方根归一化；随后证明复数变量处的有限 Dirichlet 多项式展开、`d ∣ rad(v)^2` 之外系数为零、与曲线无关的逐项主控，以及总和不超过 `F(v)`。整数 `v` 不带与 6 互素的条件。最终界使用论文的 primitive、nonsingular 整系数短方程代表；本模块没有新证明任意有理 Weierstrass 方程到这种代表的全套等价性。

`EllipticGoodReductionConductorInput` 是单独列明的经典输入，只用于把好约化指示函数写成 `p ∤ N_E`。其内容是实际最小方程有好约化，当且仅当该素数不整除实际函数方程的导子。它不含任何删除系数估计，也不用于系数界，不增加原来上下界主定理的 16 项参数。

已读取的来源为 J. H. Silverman, *The Arithmetic of Elliptic Curves*, second edition, Springer, 2009，Appendix C, §16：第 449 页定义各约化类型的实际局部 Euler 多项式；第 450 页定义导子指数，好、乘法、加性约化时分别为 `0`、`1`、`2+δ_v`，并给出 C.16.2 的 Ogg–Saito 公式；第 451 页 C.16.3 使用这个算术导子陈述实际函数方程。由于现有项目已证明函数方程模数唯一，这给出所用导子支持识别。小素数的野分歧项不会改变好约化当且仅当导子指数为零的结论。

Hasse 输入仍是原有 `PrimeCubicHasseInput`。它经已有真实系数除数界推出 `|λ_E(p)| ≤ 2`；删除系数的主控和乘积求和由新增有限代数证明给出。`F(v)` 的均值与尾和沿用已经认证的 `LogDeletionAverage`，没有在这里重新作为曲线相关估计假设。

本补充是已有数学结果与新版文字范围的对齐，不宣称新的数学定理或新颖性。

对应的主要声明如下；命名空间均为 `EllipticFirstMoment.RevisionGeneralDeletion`。

| 论文内容 | Lean 声明 |
| --- | --- |
| 实际局部多项式与归一化 | `actualLocalPolynomial_shape`、`actual_prime_coefficient`、`actualNormalizedLocalFactor_eq` |
| `eq:deletion` 的复数 Dirichlet 展开 | `actualDeletionProduct_eq_coeff_sum` |
| 实际导子形式的 `p^(-2s)` 因子 | `actualDeletionProduct_eq_manuscript_product` |
| `rad(v)^2` 之外为零 | `actualDeletionCoeff_zero_unless_dvd` |
| 与曲线无关的逐项主控 | `actualDeletionCoeff_abs_le` |
| `eq:rho-bound` 对全部 `v` | `actualDeletionCoeff_weighted_abs_sum_le` |

最终源码 SHA256 为 `a453bd0015e3a1a4cbcad65cf99a99336d9cb9819a0f5f44fa286fc00bcb699a`。
2026-12-22 的独立 Lean 源文件检查退出 0，日志为 `logs/revision-new-general-deletion-check-004.log`；实际 `lake build +EllipticFirstMoment.RevisionGeneralDeletion` 退出 0，完整日志为 `logs/revision-new-general-deletion-lake-005.log`，末行是 `Build completed successfully (8855 jobs).`。模块内 11 个导出结果的 `#print axioms` 均只列出 `propext`、`Classical.choice`、`Quot.sound`。

这些是新增模块的局部构建记录；整篇最终范围仍应以父任务生成的统一源码冻结与审计证书为准。失败的开发轮次 002、003 不属于认证证据。
