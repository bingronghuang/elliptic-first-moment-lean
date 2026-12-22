# 当前终点的经典输入与 BSD 应用边界

本表对应 [ActualFirstMoment.lean](lean/EllipticFirstMoment/ActualFirstMoment.lean) 的 `actual_first_moment_statement`，仅汇总已有来源核查。终点有以下 **11 个显式参数**，不主张它们逻辑独立；项目未在 Lean 重证这些经典输入及表列适配。本文首矩、长均值、协方差、signed dual、尾界和转移不作为终点的外部前提。

即使某一定理的 `#print axioms` 只列 `propext`、`Classical.choice`、`Quot.sound`，也不消除其显式参数条件。当前主定理已通过统一 Lake 构建和完整类型检查；本表列出的输入及适配仍未在 Lean 重证。下列核查链接给出完整书目信息及原页记录。

| Lean 参数 | 已核对来源、范围与适配 |
|---|---|
| `poisson : StandardPoissonTwo` | Cohn–Elkies, Ann. of Math. **157** (2003), §2，(2.1)、Definition 2.2 及后段，p.693：二维整数格、复 Schwartz 函数、任意平移、两端绝对收敛。正指数经频率取反改为项目负指数 Fourier。主来源不是 Proposition 2.1；Stein–Weiss VII.2.6 未独立见原书页。[核查](UPSTREAM_POISSON_RECHECK_032_ZH.md) |
| `hMS : DirichletMeanSquareInput` | Baier–Zhao, Adv. Math. **219** (2008), Lemma 6，$r=2$（arXiv:0708.2987v4 p.7）：所有模 $q$ 字符（含主字符）二次矩 $\ll_\epsilon(qT)^{1+\epsilon}$，$q,T\ge1$。根源为 Montgomery, *Topics in Multiplicative Number Theory*, LNM 227 (1971), Theorem 10.1，p.75，(10.1)–(10.2)，本原四次矩、$T\ge2$；模 1 用 p.74 所录 Ingham ζ 四次矩。全字符与端点适配仍在输入边界。[核查](UPSTREAM_ANALYTIC_CHECK_029_ZH.md) |
| `hLS : GallagherHybridLargeSieveInput` | Gallagher, Invent. Math. **11** (1970), Theorem 3，(15)，p.332：本原字符、共同复系数，权 $Q^2T+n$，绝对常数。原文 $T>1$；$T=1$ 扩到 2。[核查](UPSTREAM_LARGE_SIEVE_ZH.md) |
| `hOLS : GallagherOrdinaryLargeSieveInput` | 同文 Lemma 3，(14)，p.332：有限区间、共同系数、本原字符，界 $(Q^2+z)\sum\lvert a_n\rvert^2$，绝对常数。本文导子纤维、非本原零点、联合块仍在项目证明侧。[核查](UPSTREAM_LARGE_SIEVE_ZH.md) |
| `hH : PrimeCubicHasseInput` | Silverman, *The Arithmetic of Elliptic Curves*, **第 2 版** (2009), V.1, Theorem 1.1，p.138：$p>3$、非奇异短方程，$\lvert p+1-\#E(\mathbb F_p)\rvert\le2\sqrt p$，取 $\lambda_E(p)=a_p/\sqrt p$。奇异情形及 2、3 局部枚举在项目内。[核查](UPSTREAM_UPPER_ZH.md) |
| `hFE : EllipticFunctionalEquationInput` | Breuil–Conrad–Diamond–Taylor, JAMS **14** (2001), Theorem A；Silverman C.16，Theorems 16.3–16.4，p.451：实际 Euler $L$ 函数整延拓、导子、根数、函数方程。$L_{\rm an}(s)=L_{\rm ar}(s+1/2)$，中心 1 改为 $1/2$；所需 continuation 已含于本项。[核查](UPSTREAM_UPPER_ZH.md) |
| `hAFE : EllipticAsymmetricAFEInput` | Young, *On the non-vanishing…*, PLMS (3) **93** (2006), §1.2，(1)，$G=1$：每个 $T>0$，$L(1/2,E)=S_T+\epsilon_E S_{N_E/T}$，$S_T=\sum\lambda_E(n)n^{-1/2}e^{-2\pi n/T}$。此函数方程恒等式不调用该文带 GRH 的其他结论。[核查](UPSTREAM_UPPER_ZH.md) |
| `hTw : EllipticPrimeQuadraticTwistInput` | Young, *Low-lying zeros…*, JAMS **19** (2006), §14（math/0406330v3 pp.46–47，非期刊页码）；Silverman C.16，pp.449–451；Heath-Brown, *The Average Analytic Rank…*, (1.1)（预印本 p.2）。原始非奇异短模型，正素数 $d\equiv1\pmod{24}$、$d\nmid\Delta_E$，实际扭曲 $(d^2a,d^3b)$：全指标系数乘 Jacobi 字符、导子 $N_Ed^2$、根数 $\epsilon_E\chi_d(-N_E)$。全 $n$ 的 Euler 因子适配仍属经典输入；不使用 RH 平均秩结论。[核查](UPSTREAM_QUADRATIC_TWIST_ZH.md) |
| `hcond : EllipticArithmeticConductorInput` | Silverman C.16，Proposition 16.2 及约化类型，p.450；Theorem 16.3，p.451。输入含实际函数方程、真实所选最小模型判别式的导子素数幂整除、乘法约化处指数 1。当前模型判别式整除、赋值 1 推乘法约化、$N_E\le32h(E)$ 及尾计数在项目内。[核查](ARITHMETIC_CONDUCTOR_INPUT_SOURCES_ZH.md) |
| `hN : EllipticCentralNonnegativityInput` | Baruch–Mao, GAFA **17** (2007), Theorem 4.1，(4.1)，p.347；§2.1.1、Lemma 2.2、(2.7)，pp.342–343：实际椭圆曲线中心值非负的经典专门化。原定理有中心特征平凡的尖点表示及 $L(\pi,1/2)\ne0$ 条件；须核对局部因子正性、另处置零值。不是原文对任意形式模型的逐字断言。[核查](UPSTREAM_UPPER_ZH.md) |
| `hPNT : FixedModTwentyFourPNTInput` | Montgomery 上述书 Chapter 15，Theorem 15.1，(15.4)，p.134；误差定义 p.133。无条件 Bombieri–Vinogradov 经固定模 24、去素数幂、部分求和，给出输入 $\pi_{24}(x)\log x/x\to1/8$。适配未在 Lean 重证；实际 $(D,2D]$ 素数下界和 $D=Y^\delta$ 阈值在项目内，阈值可依赖 $\delta$。[核查](UPSTREAM_PRIMES_FAMILY_ZH.md) |

## BSD 应用的额外条件

`actual_first_moment_external_sha_application` 另取以下参数，定义见 [PPVWExternalShaApplication.lean](lean/EllipticFirstMoment/PPVWExternalShaApplication.lean)。

- **`hcount : HeightFamilyCountInput`**：Brumer, Invent. Math. **109** (1992), Lemma 4.3，p.455；原始性 (1.2)，p.446；箱 pp.454–455。PPVW §5.1，(5.1.1)（归档 v3 p.11）核对家族和高度。Lean 只需原始非奇异短模型、高度 $\max(4\lvert a\rvert^3,27b^2)$ 的族数界 $cX^{5/6}\le\#\mathrm{heightFamily}(X)\le CX^{5/6}$。[核查](UPSTREAM_PRIMES_FAMILY_ZH.md)
- **`data`、`BSD`、`hBSD`、`hfinite`**：外部阿贝尔群族 `ExternalShaFamily`、外部命题 `BSD : Prop` 及其成立，并要求 `BSD → ∀ E, Finite (data.group E)`。**尚未构造它们与真实椭圆 Sha、完整 BSD 的识别**；这些是对象与假设边界，不是已经证明的经典定理。秩为真实有理点群的 `Module.rank ℤ`；秩零取所供群的阶，正秩取 0。
- **`hPPVW : PPVWTheorem642cExternalInput data BSD`**：Park–Poonen–Voight–Wood, JEMS **21** (2019), Theorem 6.4.2(c)，定义见 §6.4，另需 Conjecture 6.3.2。输入类型为 `EllipticContinuationInput → BSD → PPVWConjecture632Statement → ExternalShaAverageEpsilonStatement data`，给出平均 $\Sha_0=X^{1/12+o(1)}$ 的双侧 ε 形式。(c) 不加 RH，不调用 (b)。continuation 来自 `hFE`；Conjecture 6.3.2 由本文首矩除以族数、再作中心归一化得到，不另列为上游假设。[核查](PPVW_APPLICATION_SOURCE_REVIEW_ZH.md)

因此应用目前是**保留明确外部对象边界的条件应用**。mathlib 的一般 Galois 模 Sha 尚未组装为此处椭圆曲线 Sha，也未提供上述 PPVW 输入的真实 Sha 实例。
