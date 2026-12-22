# 优化后无条件主定理的经典输入

本次范围依用户最新要求：验证主定理的无条件上下界及本文推导，GRH remark 排除。经典上游只保留明确命题和来源，不在 Lean 重证。

新版最终联合定理有 16 个具名经典参数，已由 `revision-main-017` 的成功构建及独立完整类型审计确认。原有 11 项的书目、原页核读、归一化及适配见 `../UPSTREAM_CURRENT_ZH.md`：

| 参数 | 内容与主要来源 |
|---|---|
| `StandardPoissonTwo` | Schwartz 函数的二维 Poisson 求和；Cohn–Elkies (2003), §2, (2.1)。 |
| `DirichletMeanSquareInput` | 全字符 Dirichlet L 函数二次均值；Baier–Zhao (2008), Lemma 6，根源为 Montgomery 专著 Theorem 10.1。 |
| `GallagherHybridLargeSieveInput` | 共同系数的混合大筛；Gallagher (1970), Theorem 3, (15)。 |
| `GallagherOrdinaryLargeSieveInput` | 共同系数的普通大筛；同文 Lemma 3, (14)。 |
| `PrimeCubicHasseInput` | 非奇异有限域曲线的 Hasse 界；Silverman 第二版 V.1, Theorem 1.1。 |
| `EllipticArithmeticConductorInput` | 实际导子与最小判别式、约化类型；Silverman C.16。 |
| `EllipticAsymmetricAFEInput` | 指数权非对称 AFE；Young (2006), PLMS, §1.2, (1)，取 G=1。 |
| `EllipticFunctionalEquationInput` | 实际椭圆 L 函数的整延拓和函数方程；模性定理、Silverman C.16。 |
| `EllipticPrimeQuadraticTwistInput` | 实际素数二次扭转的系数、导子与根数公式；Silverman C.16 及 Young 的经典局部扭转公式。 |
| `EllipticCentralNonnegativityInput` | 实际中央值非负；Baruch–Mao Theorem 4.1 的椭圆曲线专门化，零值另处理。 |
| `FixedModTwentyFourPNTInput` | 模 24 的普通无条件 PNT；Montgomery 专著 Chapter 15，固定模适配。 |

新增 5 项仅提供通用经典工具，实际椭圆曲线估计及参数选择不在这些输入中：

| 参数 | 内容、来源及边界 |
|---|---|
| `ClassicalMertensProductInput` | 普通素数乘积 ∏p≤x p/(p−1)≪log x；Mertens (1874)。所需上界和有界 x 的处理见 `../LOG_MERTENS_INPUT_SOURCE_ZH.md`。 |
| `ClassicalGammaVerticalLogInput` | Gamma 竖线积分的通用对数界；DLMF 5.5.1、5.11.9 等标准 Gamma 事实的积分推论，精确范围见 `CLASSICAL_ANALYTIC_INPUTS_ZH.md`。 |
| `LogDivisorMeanInput` | 五个普通整数除数和/尾和版本；已核读 Tao 2014 年分析数论课程讲义 §3，(38)、(39)、(46)、(51)，有限集合、平方自由、Abel 适配均在 `../LOG_DIVISOR_INPUTS_ZH.md` 写明。来源性质为课程讲义，不冒称专著或研究论文。 |
| `ClassicalPrimeProductMeanInput` | 非负素数乘积权的线性平均；Apostol, *Introduction to Analytic Number Theory* (1976), Chapters 2–3 的卷积平均框架。所用一般版本的展开论证见 `CLASSICAL_POSITIVE_MEANS_ZH.md`。 |
| `ClassicalPositiveAbelTailInput` | 非负序列由线性平均推出 s>1 的有限尾和上界；同一经典部分求和框架，范围和常数见 `CLASSICAL_POSITIVE_MEANS_ZH.md`。 |

这些输入通过定理参数使用，没有新增数学 `axiom` 声明。`#print axioms` 只检查内核基础公理，不能代替完整参数表；因此最终审计同时打印二者。本文的协方差、导子尾、删除权适配、实际 signed dual、扭转重数、原始转移及上下界都必须由项目证明供应。

PPVW/BSD 应用仍保留原有额外族数输入、BSD 假设与外部 Sha 对象识别边界，详见旧清单。未用任何新 RH/BSD 宣称替代独立证明。
