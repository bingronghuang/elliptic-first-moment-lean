# 经典上游结果与形式化边界

最终声明 `EllipticFirstMoment.actual_first_moment_logarithmic_statement` 保留以下 16 项具名经典输入。这些结果及本页写明的通用适配按验证范围不在项目中重证；它们均作为显式参数使用。完整 Lean 定义和最终量词可在 [017 端点输出](../revision_20261222/verification_runs/revision-main-017/endpoints.log) 中逐项检查。

表中将原文陈述与当前所用版本之间的适配一并列明。本文的实际椭圆曲线均值、协方差、导子尾、对偶项、转移和参数选择由项目定理提供，不包含在这些经典输入中。

## 原有十一项输入

| Lean 输入 | 来源和使用范围 |
|---|---|
| `StandardPoissonTwo` | Cohn–Elkies [1]，§2，式 (2.1)、Definition 2.2 及随后讨论，p.693。使用二维整数格上复 Schwartz 函数的 Poisson 求和，含平移及绝对收敛。项目的负指数 Fourier 约定由频率取反适配；不将未独立核读的 Stein–Weiss 书页作为本项核读依据。 |
| `DirichletMeanSquareInput` | Baier–Zhao [2]，Lemma 6，取其参数 $r=2$：所有模 $q$ 字符（含主字符）的临界线二次均值 $\ll_\varepsilon(qT)^{1+\varepsilon}$，采用 $q,T\ge1$。根源为 Montgomery [3]，Theorem 10.1，p.75，式 (10.1)–(10.2) 的本原四次矩，及 p.74 所录的 Ingham ζ 四次矩。全字符和端点适配保留在经典输入侧；立方字符纤维与实际矩的适配由项目证明。 |
| `GallagherHybridLargeSieveInput` | Gallagher [4]，Theorem 3，式 (15)，p.332。对共同复系数，求和遍历本原字符，积分权给出 $\sum_n(Q^2T+n)\lvert a_n\rvert^2$ 的上界，常数绝对。原文 $T>1$；$T=1$ 扩大积分区间至 $[-2,2]$。 |
| `GallagherOrdinaryLargeSieveInput` | Gallagher [4]，Lemma 3，式 (14)，p.332。有限区间 $y<n\le y+z$ 上共同复系数的普通大筛，上界为 $(Q^2+z)\sum_n\lvert a_n\rvert^2$ 的绝对常数倍。本文额外周期、导子纤维、非本原字符处理和联合块均在项目证明侧。 |
| `PrimeCubicHasseInput` | Silverman [5]，第二版 V.1，Theorem 1.1，p.138。对 $p>3$ 的非奇异短方程，$\lvert p+1-\#E(\mathbb F_p)\rvert\le2\sqrt p$，采用 $\lambda_E(p)=a_p/\sqrt p$。奇异局部模型及素数 2、3 的实际系数处理在项目内完成。 |
| `EllipticArithmeticConductorInput` | Silverman [5]，C.16，Proposition 16.2，p.450 的 Ogg–Saito 公式及约化类型，另结合 Theorem 16.3，p.451。输入为真实最小模型上的导子指数不超过最小判别式指数、乘法约化处导子指数为 1，并与实际函数方程相容。这是经典结果及标准推论组成的接口；当前整模型的判别式整除、$N_E\le32h(E)$ 和计数尾界由项目证明。素数 2、3 的野分歧项没有被删去。 |
| `EllipticAsymmetricAFEInput` | Young [6]，§1.2，式 (1)，取 $G=1$。对每个 $T>0$，使用 $L(1/2,E)=S_T+\epsilon_E S_{N_E/T}$，其中 $S_T=\sum_{n\ge1}\lambda_E(n)n^{-1/2}e^{-2\pi n/T}$。这是指数权非对称函数方程恒等式，不调用该文其他结论中的 GRH 假设。 |
| `EllipticFunctionalEquationInput` | Breuil–Conrad–Diamond–Taylor [7]，Theorem A；Silverman [5]，C.16，Theorems 16.3–16.4，p.451。使用实际椭圆曲线 Euler $L$-函数的整延拓、导子、根数和函数方程。归一化为 $L_{\mathrm{an}}(s)=L_{\mathrm{ar}}(s+1/2)$，故中心为 $1/2$。模形式层数与通常算术导子的相容性包含在经典接口中。 |
| `EllipticPrimeQuadraticTwistInput` | Young [8]，§14；Silverman [5]，C.16，pp.449–451；Heath-Brown [9]，式 (1.1)。对原始非奇异短模型、正素数 $d\equiv1\pmod{24}$、$d\nmid\Delta_E$，扭转为 $(d^2a,d^3b)$，系数乘二次字符，导子为 $N_Ed^2$，根数为 $\epsilon_E\chi_d(-N_E)$。全指标 Euler 因子的相容性保留为经典适配。Young 核读定位为原预印本第 46–47 页，Heath-Brown 为预印本第 2 页，不将这些当作期刊页码。 |
| `EllipticCentralNonnegativityInput` | Baruch–Mao [10]，Theorem 4.1，式 (4.1)，p.347；§2.1.1、Lemma 2.2、式 (2.7)，pp.342–343。使用其实际椭圆曲线中央值非负的标准专门化。原定理要求中心特征平凡的尖点表示，且相应公式在 $L(\pi,1/2)\ne0$ 时使用；须核对局部因子正性，零值单独处置。非负性是该专门化的结果，不是原文关于任意形式模型的逐字断言。 |
| `FixedModTwentyFourPNTInput` | Montgomery [3]，Chapter 15，Theorem 15.1，式 (15.4)，p.134，误差定义见 p.133。由无条件 Bombieri–Vinogradov 取固定模 24，去除素数幂并部分求和，得到 $\pi_{24}(x)\log x/x\to1/8$。此标准适配保留在上游侧；实际 $(D,2D]$ 素数数量和参数阈值由项目推导。 |

## 新增五项通用输入

| Lean 输入 | 来源和使用范围 |
|---|---|
| `ClassicalMertensProductInput` | Mertens [11] 的素数乘积公式。所需版本为存在绝对 $C>0$，对全部 $x\ge2$，$\prod_{p\le x}p/(p-1)\le C\log x$。它由渐近式及有界区间的常数调整得到。本文局部平均、CRT 乘积和参数分配均另行证明。 |
| `ClassicalGammaVerticalLogInput` | NIST DLMF [12] 的 Gamma 函数原点极点、递推公式 5.5.1 和竖向 Stirling 公式 5.11.9。所需通用推论为 $\int_{\mathbb R}\lvert\Gamma(\sigma+it)\rvert\,dt\le C(1+\log(1/\sigma))$，$0<\sigma\le1$。它不是 DLMF 中逐字陈述的积分定理；下文给出适配。 |
| `LogDivisorMeanInput` | Tao [13]，§3，式 (38)、(39)、(46)、(51)。所用五个有限集合的除数和、平方自由尾和及立方参数版本见下文。这是一份课程讲义，未将其称作专著或研究论文。普通除数估计及通用 Abel 适配在输入侧；范数方程和实际导子尾仍由 Lean 证明。 |
| `ClassicalPrimeProductMeanInput` | Apostol [14]，Chapters 2–3 的卷积与平均框架。对任意 $0\le a(p)\le A p^{-\delta}$，$\delta>0$，使用 $\sum_{n\le W}\prod_{p\mid n}(1+a(p))\ll_{a,A,\delta} W$ 及任意有限子集版本。这是该标准框架的通用推论，下面写出展开过程；不声称书中逐字出现同一接口。 |
| `ClassicalPositiveAbelTailInput` | Apostol [14]，Chapter 3 的部分求和框架。非负序列满足线性部分和上界时，对每个 $s>1$，任意有限尾子集的 $\sum_{n>W}f(n)n^{-s}\ll_s W^{1-s}$。上界常数还可依赖原线性平均常数；对 $W\ge1$ 和尾子集一致。 |

Gamma 积分界的适配如下。对 $|t|\le1$，由递推公式
$\Gamma(\sigma+it)=\Gamma(1+\sigma+it)/(\sigma+it)$，分子在相应紧集有界，积分 $(\sigma^2+t^2)^{-1/2}$ 得到 $1+\log(1/\sigma)$。对 $|t|\ge1$，实部在紧区间上一致的竖向 Stirling 衰减给出有界积分。实际模型的 Cauchy 不等式和 Mellin 积分适配由项目定理证明。

`LogDivisorMeanInput` 的五个字段是：

| 字段 | 精确使用的通用版本 |
|---|---|
| `squarefree_sum` | $Z\ge1$，任意平方自由有限 $R\subset[1,Z]$：$\sum_{r\in R}\tau(r)^2\ll Z(1+\log Z)^3$。 |
| `squarefree_tail` | $T\ge1$，任意平方自由有限 $R\subset(T,\infty)$：$\sum_{r\in R}\tau(r)^2/r^2\ll T^{-1}(1+\log T)^3$。 |
| `cube_sum` | 固定正整数 $q$，$A\ge1$，任意有限 $S\subset\{a\in\mathbb Z:0<\lvert a\rvert\le A\}$：$\sum_{a\in S}\tau(q\lvert a\rvert^3)\ll_q A(1+\log A)^3$。 |
| `divisor_sum` | $T\ge1$，任意有限 $R\subset[1,T]$：$\sum_{r\in R}\tau(r)\ll T(1+\log T)$。 |
| `divisor_harmonic` | 同样的 $R,T$：$\sum_{r\in R}\tau(r)/r\ll(1+\log T)^2$。 |

前两项来自 $\sum_{n\le x}\tau(n)^2\ll x\log^3x$、非负性与 Abel 部分求和；第三项使用 $\tau(qn^3)\le\tau(q)\tau(n^3)\le\tau(q)\tau(n)^2$，局部不等式为 $3e+1\le(e+1)^2$。最后两项分别来自普通除数平均及部分求和。有界区间通过增加常数覆盖。五个字段并不被主张为逻辑独立。

对素数乘积平均，令 $g(d)=\prod_{p\mid d}a(p)$（$d$ 平方自由时），否则令 $g(d)=0$。若 $f(n)=\prod_{p\mid n}(1+a(p))$，则 $f=1*g$，从而

$$
\sum_{n\le W}f(n)
\le W\sum_{d\ge1}\frac{g(d)}d
=W\prod_p\left(1+\frac{a(p)}p\right)
\ll_{a,A,\delta}W.
$$

最后一步使用 $\sum_{n\ge2}A/n^{1+\delta}<\infty$。对 Abel 尾和，若 $F(t)=\sum_{1\le n\le t}f(n)\le Ct$，则对 $s>1$、$W\ge1$，

$$
\sum_{n>W}\frac{f(n)}{n^s}
\le sC\int_W^\infty t^{-s}\,dt
=\frac{sC}{s-1}W^{1-s}.
$$

Lean 输入使用任意有限尾子集，因此后续无限和的收敛仍须另行导出。上述通用推导作为上游适配保存；本项目实际证明具体删除权满足所需假设，并将它连接到模型系数。

## 新版一般删除接口的经典识别

补充模块 `RevisionGeneralDeletion` 另列
`EllipticGoodReductionConductorInput`：对实际有理椭圆曲线和任意素数 $p$，

$$
E\text{ 在 }p\text{ 处有好约化}\quad\Longleftrightarrow\quad p\nmid N_E.
$$

依据 Silverman [5]，Appendix C，§16，pp.450–451：导子指数在好约化、乘法约化、加性约化时分别为 $0,1,2+\delta_p$；在 $2,3$ 的野分歧项仍然保留。Theorem C.16.3 使用同一算术导子的函数方程。此经典识别未在项目中重证，完整 Lean 类型随补充端点输出一并打印。

这项输入仅把实际局部多项式的好约化指标写成论文中的 $\mathbf1_{p\nmid N_E}$。任意 $v$ 的删除系数界由真实局部系数、已列的 Hasse 输入和有限乘积论证证明，不依赖这项识别。原无条件主定理仍保留上面的 16 项输入；不能将这项补充输入混称为原主定理新增假设。

## BSD/PPVW 应用的额外边界

主定理的 16 项输入不包含 BSD。应用声明另外使用 Brumer [15]，Lemma 4.3，p.455 的族数结果（原始性见式 (1.2)，p.446；高度箱见 pp.454–455），并以 PPVW [16]，§5.1，式 (5.1.1) 核对族和高度。Lean 只输入实际使用的两侧量级 $\#\mathcal E(X)\asymp X^{5/6}$，不将精确首项及误差项宣称为项目内证明。

`ExternalShaFamily` 供应外部阿贝尔群族；`BSD : Prop`、其成立、BSD 下这些群的有限性以及 PPVW Theorem 6.4.2(c) 的相应实例均显式保留。PPVW (c) 还使用其 Conjecture 6.3.2；本项目由第一矩结论与族数界供应该平均中央值条件。使用的是 (c)，不调用带其他条件的 (b)。

尚未在 Lean 中构造并完成外部群与真实椭圆 Sha 群、外部 BSD 命题与完整 BSD 的识别。因此已核查的是具有这些明确对象和假设边界的应用连接，而非真实 Sha 对象的全部构造。论文中的所有 remarks 均不列为认证目标，也不宣称已验证；没有使用任何新 RH/BSD 宣称代替独立上下界证明。

## 参考文献

1. H. Cohn and N. Elkies, *New upper bounds on sphere packings I*, Ann. of Math. (2) **157** (2003), no. 2, 689–714. [期刊全文](https://annals.math.princeton.edu/wp-content/uploads/annals-v157-n2-p09.pdf).
2. S. Baier and L. Zhao, *On the low-lying zeros of Hasse–Weil L-functions for elliptic curves*, Adv. Math. **219** (2008), no. 3, 952–985.
3. H. L. Montgomery, *Topics in Multiplicative Number Theory*, Lecture Notes in Mathematics **227**, Springer, 1971.
4. P. X. Gallagher, *A large sieve density estimate near σ=1*, Invent. Math. **11** (1970), 329–339.
5. J. H. Silverman, *The Arithmetic of Elliptic Curves*, second edition, Graduate Texts in Mathematics **106**, Springer, Dordrecht, 2009. 本页均使用第二版书印页码。
6. M. P. Young, *On the non-vanishing of elliptic curve L-functions at the central point*, Proc. London Math. Soc. (3) **93** (2006), no. 1, 1–42.
7. C. Breuil, B. Conrad, F. Diamond and R. Taylor, *On the modularity of elliptic curves over Q: wild 3-adic exercises*, J. Amer. Math. Soc. **14** (2001), no. 4, 843–939.
8. M. P. Young, *Low-lying zeros of families of elliptic curves*, J. Amer. Math. Soc. **19** (2006), no. 1, 205–250.
9. D. R. Heath-Brown, *The average analytic rank of elliptic curves*, Duke Math. J. **122** (2004), no. 3, 591–623.
10. E. M. Baruch and Z. Mao, *Central value of automorphic L-functions*, Geom. Funct. Anal. **17** (2007), no. 2, 333–384.
11. F. Mertens, *Ein Beitrag zur analytischen Zahlentheorie*, J. Reine Angew. Math. **78** (1874), 46–62.
12. NIST, *Digital Library of Mathematical Functions*, [§5.2](https://dlmf.nist.gov/5.2), [式 5.5.1](https://dlmf.nist.gov/5.5.E1), [式 5.11.9](https://dlmf.nist.gov/5.11.E9).
13. T. Tao, *254A, Notes 1: Elementary multiplicative number theory*, 23 November 2014, §3. [课程讲义](https://terrytao.wordpress.com/2014/11/23/254a-notes-1-elementary-multiplicative-number-theory/).
14. T. M. Apostol, *Introduction to Analytic Number Theory*, Springer, 1976, Chapters 2–3.
15. A. Brumer, *The average rank of elliptic curves. I*, Invent. Math. **109** (1992), 445–472.
16. J. Park, B. Poonen, J. Voight and M. M. Wood, *A heuristic for boundedness of ranks of elliptic curves*, J. Eur. Math. Soc. **21** (2019), no. 9, 2859–2903.
