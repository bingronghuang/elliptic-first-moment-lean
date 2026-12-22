# 下界二次扭曲的经典输入

核查日期：2026-12-21。本记录对应冻结稿 `lower_bridge.tex` 的 `bridge:twist-identities`，以及新源码 `ActualQuadraticTwist.lean`。以下输入保留为显式参数，未作为 Lean 公理声明，也未在项目中重建一般扭曲理论。源码静审和来源核查均不等于编译认证。

实际对象是原始、非奇异整数短模型 $E:y^2=x^3+ax+b$，正素数 $d\equiv1\pmod{24}$，以及 $d\nmid\Delta_E$。输出始终是已定义的整数模型 $E^{(d)}:y^2=x^3+d^2ax+d^3b$。`PrimitiveTwist.lean` 已给出它的原始性、判别式非零和精确高度关系。字符采用已有下界协方差代码使用的 `jacobiSym (n : ℤ) d`，没有引入另一个抽象字符。

## 精确来源与适用范围

1. Matthew P. Young, *Low-lying zeros of families of elliptic curves*, J. Amer. Math. Soc. 19 (2006), 205–250，§14。实际核对的是已归档 arXiv:math/0406330v3，第46–47页，而非出版版页码。[归档 PDF](../../../references/elliptic_curve_first_moment/15_Young_2006_JAMS_Low_lying_zeros_arxiv_v3.pdf)；[既有提取文本](../../../references/elliptic_curve_first_moment/metadata/text/15_YoungDensity.txt)。

   §14 开头取固定曲线及模型 $E_d:dy^2=x^3+ax+b$，明确写出 $N_d=d^2N$；下一页在 $d\equiv1\pmod4$、$(d,N)=1$ 条件下写出根数公式，并在式(31)前写出素数系数公式 $\lambda_{E_d}(p)=(d/p)\lambda_E(p)$。本文只使用正素数 $d\equiv1\pmod{24}$ 的更窄范围，此时 $d$ 是正基本判别式。没有把原文对一般平方自由 $d$ 的简略表述扩用于非基本判别式。

2. Joseph H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Appendix C，§16，pp.449–451。[归档 PDF](../../../references/elliptic_curve_first_moment/14_Silverman_2009_Arithmetic_of_Elliptic_Curves_2ed_published.pdf)；[既有提取文本](../../../references/elliptic_curve_first_moment/metadata/text/14_Silverman.txt)。

   p.449 给出好、分裂乘法、非分裂乘法及加法约化的全部 Euler 因子；p.450 给出导子指数 $0,1,2+\delta_p$，且 $p>3$ 时 $\delta_p=0$；Theorem 16.3 在 p.451 给出实际完成函数的函数方程。这里只将这些经典结论与 Young 的素数系数扭曲公式组成本文所需版本，不将 §16 单独误称为完整扭曲公式的出处。

   从素数系数到所有 $n\ge1$ 的适配是：在 $p\nmid d$ 处，非扭曲导子指数保持，Euler 因子中的好约化指标不变，$\chi_d(p)^2=1$ 使素数幂系数递推得到 $\lambda_{E^{(d)}}(p^j)=\lambda_E(p^j)\chi_d(p)^j$；在 $p=d>3$ 处，新导子指数为2，因而为加法约化，所有正次系数均为0，与 $\chi_d(d)=0$ 一致。特别地，$d\equiv1\pmod{24}$ 在2、3处为局部平方，且字符值均为1。最后使用 Euler 乘法性得到全 $n$ 公式。$n=0$ 只是算术函数的零值约定。

3. D. R. Heath-Brown, *The Average Analytic Rank of Elliptic Curves*，式(1.1)。[归档 PDF](../../../references/elliptic_curve_first_moment/09_Heath_Brown_2004_Average_analytic_rank_arxiv_v1.pdf)；[既有提取文本](../../../references/elliptic_curve_first_moment/metadata/text/09_HeathBrownRank.txt)。实际核对的是预印本第2页：基本判别式 $D$ 且 $(D,N)=1$ 时，$w_D=w(D/|D|)\chi_D(N)$。本文的 $d>0$、$d\equiv1\pmod4$ 给出 $\chi_d(-1)=1$，故为 $\epsilon_{E^{(d)}}=\epsilon_E\chi_d(-N_E)$。该恒等式不依赖文章随后平均秩定理的 RH 假设；此处没有调用那些平均秩结果。

原模型的 $d\nmid\Delta_E$ 比 $(d,N_E)=1$ 强；经典导子整除模型判别式给出所需互素性。$dy^2=x^3+ax+b$ 与本项目短方程通过 $x'=dx,\ y'=d^2y$ 在 $\mathbb Q$ 上同构，所以使用同一实际 Euler 系数及完成函数。

## Lean 边界

`EllipticPrimeQuadraticTwistInput` 仅包含两部分：

- 实际整数 Euler 系数 $a_{E^{(d)}}(n)=a_E(n)\chi_d(n)$；
- 将一个指定的实际归一化函数方程 $(N,\epsilon)$ 传递为扭曲曲线的 $(Nd^2,\epsilon\chi_d(-N))$。

已证的归一化模数和根数唯一性识别 `ellipticFEConductor`、`ellipticFERootNumber`。新源码继而证明归一化系数恒等式、实际指数平滑级数的逐项对应、原始模型的形式系数对应，以及扭曲的非对称 AFE。输入不包含删去 Euler 因子的恒等式、任何平均估计、协方差估计、有号对偶估计或下界。

来源范围和全 $n$ 适配已由作者代理与独立静审代理分别核对。输入的经典证明仍未形式化；后续编译通过也不会解除这一参数条件。
