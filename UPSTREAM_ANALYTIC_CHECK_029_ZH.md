# 两个解析上游输入的原页与适配核查

日期：2026-12-21。目标为现有 `DirichletMeanSquareInput` 和 `StandardPoissonTwo` 的来源核查。本次只新增本笔记及原页渲染图，未改主稿、Lean、JSON、既有记录或认证，也未运行 Lean/Lake。

## 核查结论

`DirichletMeanSquareInput` 的原始来源现在有实际原页证据。Baier–Zhao 的 Lemma 6 在所存预印本第 7 页直接陈述全字符的二次及四次矩。它引用的 Montgomery Theorem 10.1 已目视核对：原书印刷第 75 页给的是本原字符四次矩、`T≥2` 的结果。下面完整说明如何得到项目所用的全字符二次矩、`q,T≥1` 及仅依赖 ε 的常数；主字符和模 1 项包含在内。

Baier–Zhao 原文把范围写成 `T>0`，这在趋于零的端点不能按字面保持同一个隐常数。本文及 Lean 只用 `T≥1`，不受该小端点问题影响。这里没有扩大现有输入范围。

`StandardPoissonTwo` 的 Stein–Weiss 原书页面仍未取得。能够确证的是固定 mathlib 的一维公式及其 VII.2.6 二手定位，以及项目所写二维输入的准确正规化；不能据此称该书高维原文已核对。

这些是来源和纸面适配核查，均不解除 Lean 中的两个显式上游参数。

## 一、实际查看的材料

| 材料 | 本次查看范围与版本 |
|---|---|
| [Baier–Zhao 归档 PDF](C:/Users/Bingrong/Documents/ChatGPT/L-functions/references/elliptic_curve_first_moment/01_Baier_Zhao_2008_Low_lying_zeros_arxiv_v4.pdf) | PDF 第 7 页，亦标印第 7 页，完整目视 Lemma 6 及其证明中的引用 [22]。档案封面标 arXiv:0708.2987v4，15 Jun 2008；这是本地所存预印本，不能冒称本次查看了期刊排印页。论文的正式出处为 Adv. Math. 219 (2008), 952–985。 |
| [Montgomery 归档 PDF](C:/Users/Bingrong/Documents/ChatGPT/L-functions/references/elliptic_curve_first_moment/11_Montgomery_1971_Topics_in_Multiplicative_Number_Theory_published.pdf) | *Topics in Multiplicative Number Theory*, Lecture Notes in Mathematics 227 (1971)。实际目视 PDF 第 7、8、83、84 页，对应 Notation 第 VII、VIII 页及印刷第 74、75 页。 |
| 固定 mathlib | `lean/lake-manifest.json` 中 mathlib 提交为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。只读核对 `DirichletContinuation.lean` 和 `PoissonSummation.lean` 的相关定义与定理。 |
| Stein–Weiss | *Introduction to Fourier Analysis on Euclidean Spaces* (1971)，Chapter VII, Corollary 2.6。此次仍只有已核对的 mathlib 二手定位，没有见到原书该页。 |

主要原页渲染保存在本目录的 `upstream_analytic_029_sources/`：

- [BaierZhao_p07.png](C:/Users/Bingrong/Documents/ChatGPT/L-functions/research/elliptic_height_20261217/lean_verification_20261220/upstream_analytic_029_sources/BaierZhao_p07.png)
- [Montgomery_p75.png](C:/Users/Bingrong/Documents/ChatGPT/L-functions/research/elliptic_height_20261217/lean_verification_20261220/upstream_analytic_029_sources/Montgomery_p75.png)
- [Montgomery_p74.png](C:/Users/Bingrong/Documents/ChatGPT/L-functions/research/elliptic_height_20261217/lean_verification_20261220/upstream_analytic_029_sources/Montgomery_p74.png)
- [Montgomery_notation_vii.png](C:/Users/Bingrong/Documents/ChatGPT/L-functions/research/elliptic_height_20261217/lean_verification_20261220/upstream_analytic_029_sources/Montgomery_notation_vii.png)
- [Montgomery_notation_viii.png](C:/Users/Bingrong/Documents/ChatGPT/L-functions/research/elliptic_height_20261217/lean_verification_20261220/upstream_analytic_029_sources/Montgomery_notation_viii.png)

两个只读原 PDF 的 SHA256 为：

```text
Baier–Zhao:
c2f62447fc943b5a6914628ba0cfef907d23513dbf961acdbe25c631ffdd13ac

Montgomery:
d7327cf67211a1b338768c5d25712bb987e08164bf4906bd270e0493b6a372aa
```

## 二、Montgomery 的实际陈述

原书 Notation 第 VII 页说明，没有特别标注参数的 `≪` 使用绝对常数；第 VIII 页明确区分无星的全字符求和与有星的本原字符求和。因此不能略去 Theorem 10.1 中的星号。

Theorem 10.1，印刷第 75 页，(10.1)–(10.2)，陈述：若 `T≥2`，则

\[
 \sum_{\chi\bmod q}^{*}\int_{-T}^{T}
 |L(\sigma+it,\chi)|^4\,dt
 \ll \phi(q)T(\log(qT))^4,
 \qquad
 \tfrac12-(\log(qT))^{-1}\le\sigma
 \le\tfrac12+(\log(qT))^{-1}.
 \tag{1}
\]

取 `σ=1/2` 满足该范围。右边不是 `(qT)^(1+ε)` 的原始写法，左边也不是全字符二次矩；需要后面的适配。

### 模 1 与主字符

原书把 `q` 称作一般模数，第 75 页没有专门解释模 1 字符约定。本次不依赖“(1) 自动涵盖模 1”的解释。印刷第 74 页另外明确列出 Ingham 的经典结果

\[
 \int_0^T |\zeta(\tfrac12+it)|^4\,dt
 \sim \frac{1}{2\pi^2}T(\log T)^4.
 \tag{2}
\]

该页的引用为 [96]，书后给出 Ingham, *Mean-value theorems in the theory of the Riemann zeta-function*。本次见到了 Montgomery 第 74 页的公式，未声称查过 Ingham 原论文的页面。

由 (2)、`|ζ(1/2−it)|=|ζ(1/2+it)|`，以及有限闭区间上的连续性，可扩大一个绝对常数，得到所有 `T≥2` 的 `T(log(2T))^4` 上界。因此导子为 1 的 primitive 项有单独依据，不需要默默删去主字符。

结合 (1) 和 (2)，对每个正整数 `f` 和 `T≥2` 有

\[
 \sum_{\chi\bmod f}^{*}\int_{-T}^{T}
 |L(\tfrac12+it,\chi)|^4\,dt
 \ll \phi(f)T(\log(2fT))^4.
 \tag{3}
\]

当 `f=1` 时，(3) 的左边按唯一的模 1 字符解释为 ζ 的四次矩。这里仅使用经典无条件矩估计，没有使用 RH。

## 三、从本原四次矩到项目的全字符二次矩

下面是纸面适配，没有在本轮另写 Lean 实现。记

\[
 M_j(q,T)=\sum_{\chi\bmod q}\int_{-T}^{T}
 |L(\tfrac12+it,\chi)|^j\,dt,
 \qquad j=2,4.
\]

设 `q≥1`、`T≥1`，令 `T₀=max(T,2)`。则 `T≤T₀≤2T`，且非负被积函数允许把积分区间扩大至 `[-T₀,T₀]`。

### Euler 因子及其统一常数

每个模 `q` 字符由唯一的本原字符 `χ*` 诱导，其导子 `f` 整除 `q`。在临界线上，标准 Euler 因子关系为

\[
 L(s,\chi)=L(s,\chi^*)
 \prod_{\substack{p\mid q\\p\nmid f}}
 (1-\chi^*(p)p^{-s}).
 \tag{4}
\]

对每个 `δ>0`，存在仅依赖 δ 的 `Kδ`，使

\[
 \prod_{p\mid q}(1+p^{-1/2})\le K_\delta q^\delta.
 \tag{5}
\]

确实，对充分大的素数 `p` 有 `1+p^(-1/2)≤p^δ`；其余有限个素数的比值可吸收入 `Kδ`。又因 `∏_{p|q}p≤q`，(5) 对所有正整数 `q` 同时成立。由 (4)–(5)，整个临界线上的有限 Euler 因子绝对值至多 `Kδ q^δ`，常数与字符、导子和 `t` 无关。

### 全字符四次矩

模 `q` 的字符按其本原导子 `f|q` 分类；每个本原字符对固定模 `q` 只产生一个诱导字符。由 (3)–(5) 及区间扩大，

\[
\begin{aligned}
 M_4(q,T)
 &\le K_\delta^4q^{4\delta}
 \sum_{f\mid q}\sum_{\chi\bmod f}^{*}
 \int_{-T_0}^{T_0}|L(\tfrac12+it,\chi)|^4\,dt\\
 &\ll_\delta q^{4\delta}T_0(\log(2qT_0))^4
 \sum_{f\mid q}\phi(f)\\
 &=O_\delta\bigl(q^{1+4\delta}T(\log(4qT))^4\bigr).
\end{aligned}
\tag{6}
\]

这里用的是精确恒等式 `∑_{f|q}φ(f)=q`，没有把导子个数算成一个未经控制的损失。主字符属于 `f=1` 分支，其临界线 Euler 因子同样由 (5) 控制。

若只需全字符四次矩的 ε 形式，取 `δ=ε/8`，再用 `qT≥1` 下的对数吸收，即得 `M₄(q,T)≪ε(qT)^(1+ε)`。这也说明 Baier–Zhao 的四次矩版本在本项目的 `T≥1` 范围内具有同样的常数依赖。

### Cauchy 不等式给二次矩

对全字符集合与时间区间的乘积测度用 Cauchy 不等式。该集合的总质量为 `2Tφ(q)`，所以由 (6)，

\[
\begin{aligned}
 M_2(q,T)
 &\le (2T\phi(q))^{1/2}M_4(q,T)^{1/2}\\
 &\ll_\delta q^{1+2\delta}T(\log(4qT))^2.
\end{aligned}
\tag{7}
\]

给定 `ε>0`，取 `δ=ε/4`。利用 `q≤qT` 及
`(log(4x))^2≪ε x^(ε/2)`（`x≥1`），(7) 给出

\[
 \forall\varepsilon>0\quad\exists C_\varepsilon>0
 \quad\forall q\ge1\quad\forall T\ge1,
 \qquad M_2(q,T)\le C_\varepsilon(qT)^{1+\varepsilon}.
 \tag{8}
\]

常数在 `q,T` 和字符之前选择，只依赖 ε。`1≤T<2` 已由 `T₀` 处理；`q=1` 与模任意 `q` 的 principal 字符均由 ζ 项及有限 Euler 因子覆盖。

## 四、Baier–Zhao 的原文与小端点

Lemma 6，第 7 页，写 `r=2` 或 `r=4`、`T>0`，并写出

\[
 \sum_{\chi\bmod q}\int_{-T}^{T}
 |L(\tfrac12+it,\chi)|^r\,dt
 \ll (qT)^{1+\varepsilon},
\]

紧接着明确说明隐常数只依赖 ε，证明引用 Montgomery Theorem 10.1。实际求和号没有星号，也没有排除 principal 字符。

`T>0` 不能在趋零端点按字面作统一陈述。例如固定 `q=1`，由于 `ζ(1/2)≠0` 和连续性，二次矩左边在 `T→0+` 时渐近于 `2|ζ(1/2)|²T`，不可能由同一个常数乘 `T^(1+ε)` 控制。这里记录的是引用版本的小端点限制问题，不能据此说本文所用的 `T≥1` 版本有缺陷。式 (3)–(8) 已给出后者的完整经典适配。

## 五、与 Lean 实际正规化对应

`lean/EllipticFirstMoment/DirichletMeanSquareInput.lean:47` 要求的正是 (8)：遍历全部 `DirichletCharacter ℂ q`，`q : ℕ` 带 `NeZero q`，`T : ℝ` 且 `1≤T`，对 `Set.Icc (-T) T` 积分，右边 `C*((q:ℝ)*T)^(1+η)`。它没有除以 `φ(q)`，没有主字符删去，也没有额外的导子权。

这里的 `dirichletCriticalL` 是 mathlib 的
`DirichletCharacter.LFunction χ (1/2+it)`，即普通 Dirichlet L 函数的解析延拓，不是椭圆曲线的算术中心平移，也不是完成函数。固定 mathlib 的 `NumberTheory/LSeries/DirichletContinuation.lean` 给出：

- 第 60 行：构造出的 `LFunction`；第 74 行 `LFunction_eq_LSeries` 在 `Re(s)>1` 与通常 Dirichlet 级数相同。
- 第 66 行 `LFunction_modOne_eq`：唯一的模 1 字符对应 `riemannZeta`。
- 第 149 行 `LFunction_changeLevel`：在 `s≠1` 时，连同 principal 字符也满足 (4) 的有限 Euler 因子关系。

因此本次核查没有发现均方输入在字符范围、中心、权因子或统一常数方面被写强。上述均方界本身仍是显式上游输入；这里的适配说明不是新的 `#print axioms` 或编译证据。

## 六、二维 Poisson 的确证范围与仍未见原页的部分

项目 `FourierTwoScaling.lean:11–15` 的变换为

\[
 \widehat f(s,t)=\int_{\mathbb R}\int_{\mathbb R}
 e^{-2\pi i xs}e^{-2\pi i yt}f(x,y)\,dy\,dx.
\]

`PoissonTwoInput.lean:22–30` 中的 `StandardPoissonTwo` 对每个二维 Schwartz 函数要求原格点和 Fourier 格点的绝对可和性，以及所有实平移的恒等式

\[
 \sum_{n\in\mathbb Z^2}f(x+n_1,y+n_2)
 =\sum_{m\in\mathbb Z^2}\widehat f(m_1,m_2)
 e^{2\pi i(m_1x+m_2y)}.
 \tag{9}
\]

这里 Fourier 变换用负指数，平移公式右边用正指数；没有遗漏 `2π` 或格点体积因子。输入只包含普通二维 Schwartz Poisson 公式，不含本文的周期权、字符族或平均估计。

固定 mathlib `Analysis/Fourier/PoissonSummation.lean:198–204` 的注释明确称其定理为 Stein–Weiss Corollary VII.2.6 的 **one-dimensional case**。实际 Lean 假设为：`f : ℝ→ℂ` 连续，`f` 及其 Fourier 变换都有 `|x|^(-b)` 的衰减，其中 `b>1`。第 215–221 行给出所有实平移的一维 Schwartz 公式。本次确实复读了这两处源码；它们没有给出本项目任意二维 Schwartz 函数的无参数证明项。

本地在 `L-functions`、`Prime distribution`、`AQC` 三个工作区按 Stein–Weiss、Weiss、书名及 Euclidean spaces 等名称复搜，未找到可识别的原书归档；指定参考库全文相关命中只是书目或同姓人物。公开入口尝试中，Princeton 书页返回 403，Internet Archive 搜索及对应 metadata 入口超时；其他搜索没有获得可信原页。这些是本次检索结果，不是“原书不可获取”的一般断言。

因此仍未确证 Stein–Weiss VII.2.6 原页上的完整高维假设、陈述及该页的 Fourier 约定。不能仅根据 mathlib 的一维说明补写高维原文，也不能称已经由引用消去了 `StandardPoissonTwo`。后续可以补到原页，或在项目内从已证的一维公式与二维 Schwartz/Fubini 基础证明该参数；本次没有实施后者。

## 七、交付边界

本次新增的确证是 Montgomery 原页、全字符均方的常数与端点适配，以及主字符和模 1 的明确来源。Baier–Zhao 的小 `T` 问题与本文实际 `T≥1` 的范围已分开记录。Stein–Weiss 原页仍是待核项。

本笔记及原页图不改变任何 Lean 定理、声明门控、统一认证模块数或现有编译队列，也没有引用 RH 或新的 BSD 结果替代论文的独立证明。
