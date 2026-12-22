# 普通二维 Poisson 上游来源复核 032

日期：2026-12-21。本轮先复读 `UPSTREAM_POISSON_ZH.md` 和 `UPSTREAM_ANALYTIC_CHECK_029_ZH.md`，再核查公开原文。只新增本报告和 `upstream_poisson_032_sources/` 中的来源材料；未修改主稿、Lean、manifest、认证或既有报告，未运行 Lean/Lake。

## 核查结论

普通二维 Poisson 输入现在已有实际查看的正式发表文献陈述：Cohn–Elkies, *New upper bounds on sphere packings I*, Annals of Mathematics 157 (2003), 689–714，印刷第 693 页，§2 的式 (2.1)、Definition 2.2 及其后段落。出版社公开 PDF 已下载、渲染并目视核对该页。该文明确陈述任意维、任意格、任意实平移的公式，以及两端绝对收敛；这里不使用该文的球堆积估计。

另已读取 Tao 的公开原始课程讲义 *245C, Notes 2: The Fourier transform*（2009-04-06），§3，式 (8)、Exercise 38、Exercise 54。该来源直接使用复值 Schwartz 函数、任意维和项目所用的负指数 Fourier 约定。Exercise 54 是习题陈述，不能写成已查看其解答。

**Stein–Weiss 原书 VII.2.6 的页面仍未取得。** Cohn–Elkies 在上述第 693 页明确将整数格的高维公式定位到该推论，这提供了新的高维文献证据，但不能冒称已经看过原书。本轮补足的是可核对的普通二维 Poisson 文献陈述与项目类型的纸面适配，不是 Lean 中 `StandardPoissonTwo` 的无参数证明项。

## 一、实际来源和可复核材料

1. Henry Cohn and Noam Elkies, *New upper bounds on sphere packings I*, Annals of Mathematics (2) **157** (2003), no. 2, 689–714。实际取得的是正式页面链接的[出版社 PDF](https://annals.math.princeton.edu/wp-content/uploads/annals-v157-n2-p09.pdf)，不是只有搜索摘要。
2. Terence Tao, [*245C, Notes 2: The Fourier transform*](https://terrytao.wordpress.com/2009/04/06/the-fourier-transform/)，2009-04-06，§3，式 (8)、Exercise 38、Exercise 54；平移约定另见 §1 的式 (3)。这是作者本人公开讲义，没有印刷页码，本报告不猜页码。
3. 在出版社材料取得前，另下载并核对了 arXiv:math/0110009v3（3 Sep 2003）。该版本带相同的期刊排印页。本报告以随后取得的出版社版本为主要页证据。

来源目录为本验证目录内的 `upstream_poisson_032_sources/`。关键文件：

| 文件 | 内容及实际核对范围 |
|---|---|
| `CohnElkies_2003_published.pdf` | 出版社正式 PDF，26 页；完整核对 PDF 第 5 页，即印刷第 693 页 |
| `CohnElkies_published_p693.png` | 上述原页的渲染图，已目视检查全部公式、定义和邻接段落 |
| `CohnElkies_2003_published.txt` | `pdftotext -layout` 提取文本，辅助检索，不替代原页 |
| `CohnElkies_publisher_page.html` | DOI 所指的出版社页面，含实际 PDF 链接 |
| `CohnElkies_2003_arxiv_0110009.pdf` | arXiv v3 的独立归档；另存封面与第 693 页图 |
| `Tao_245C_Notes2_20090406.html` | 作者讲义原始 HTML；数学公式以页面图像的原始 LaTeX alt 文本核对 |
| `Tao_245C_Notes2_20090406.txt` | 解码 HTML 数字实体后的辅助文本 |

两个 PDF 及讲义 HTML 的 SHA256：

```text
CohnElkies_2003_published.pdf
D1AFF813D5ACD83679978AE771D76EF04B50A1BF9096B9BC09588D61D465CC5F

CohnElkies_2003_arxiv_0110009.pdf
BB0C97F2DE33B0DD50A29FA379001D358E59C6EF303FF28AAD3C2C5C703B79CE

Tao_245C_Notes2_20090406.html
64683C9D05749CE394ED2217B0851D6B532614EC181B8EF6BBF6CAFB7708C311
```

本轮未重复检索此前已查的三个本地工作区。公开 Internet Archive 的书名搜索仍超时，未得到 Stein–Weiss 原页。其他失败搜索页仅留作检索过程，不作为数学来源。

## 二、正式发表原页实际陈述的范围

Cohn–Elkies 第 693 页先定义正指数 Fourier 变换

\[
 \widehat f_{+}(t)=\int_{\mathbb R^n}f(u)e^{2\pi i\langle u,t\rangle}\,du.
 \tag{1}
\]

其式 (2.1) 对任意格 $\Lambda\subset\mathbb R^n$ 和任意 $v\in\mathbb R^n$ 陈述

\[
 \sum_{u\in\Lambda}f(u+v)
 =\frac1{|\Lambda|}\sum_{t\in\Lambda^*}
   e^{-2\pi i\langle v,t\rangle}\widehat f_{+}(t),
 \tag{2}
\]

并明确要求两边绝对收敛。紧随其后的 Definition 2.2 给出充分衰减条件：存在 $\delta>0$，使 $f$ 和 $\widehat f_{+}$ 都由常数乘 $(1+|u|)^{-n-\delta}$ 控制。随后段落明确说该条件足以保证式 (2)，并引用 Stein–Weiss Chapter VII, Corollary 2.6 作为 $\mathbb Z^n$ 情形的证明来源。

本项目只在连续的 Schwartz 类上应用，因此不需要讨论一般可积函数的逐点代表选择。Schwartz 函数及其 Fourier 变换满足任意阶衰减；Tao §3 Exercise 38 也明确记录 Fourier 变换保持 Schwartz 类。取 $n=2$ 和衰减阶数 3 即满足所需条件。

注意，第 693 页的 **Proposition 2.1 是径向 Fourier–Bessel 公式，不是 Poisson 定理**。此处 Poisson 来源的准确标识应写“§2, equation (2.1), Definition 2.2 and the following paragraph”。公式 (2) 不要求径向性，不能把邻接命题的径向假设误加到本项目。

该文用实值 $f$ 陈述。若 $f$ 为复值 Schwartz 函数，则 $\Re f$ 和 $\Im f$ 都是实值 Schwartz 函数。分别应用 (2)，再用积分和绝对收敛级数的复线性即可得到复值公式。Tao Exercise 54 又直接以 $f\in\mathcal S(\mathbb R^d)$ 和复值周期化函数陈述同一任意维公式，交叉核实了这一范围。

## 三、与项目的 Fourier 约定精确对应

令

\[
 \widehat f_{-}(s,t)=\int_{\mathbb R^2}
 f(u,v)e^{-2\pi i(us+vt)}\,du\,dv.
 \tag{3}
\]

由 (1) 有 $\widehat f_{+}(-s,-t)=\widehat f_{-}(s,t)$。在 (2) 中取 $\Lambda=\mathbb Z^2$，则 $\Lambda^*=\mathbb Z^2$、$|\Lambda|=1$；利用已知绝对收敛，将对偶频率换为其相反数，得到所有 $x,y\in\mathbb R$ 下

\[
 \sum_{(a,b)\in\mathbb Z^2}f(x+a,y+b)
 =\sum_{(h,k)\in\mathbb Z^2}
   \widehat f_{-}(h,k)e^{2\pi i(hx+ky)}.
 \tag{4}
\]

这一步没有额外体积、$2\pi$ 或符号因子。Tao §3 式 (8) 的 Fourier 定义正是 (3)；Exercise 54 先给周期化函数的 Fourier 系数，再给零平移的 Poisson 恒等式。对平移函数应用该式，结合 §1 式 (3) 的平移性质，也独立得到 (4)。

项目 `FourierTwoScaling.lean:11` 定义
`realFourierKernel u s = exp((-2πus)i)`，第 14 行的 `fourierTwo` 为两次 Lebesgue 积分。因 Schwartz 函数可积且相位模为 1，Fubini 定理给出

\[
 \texttt{fourierTwo}\ f\ s\ t
 =\int_{\mathbb R}\int_{\mathbb R}
   e^{-2\pi ius}e^{-2\pi ivt}f(u,v)\,dv\,du
 =\widehat f_{-}(s,t).
 \tag{5}
\]

`fourier h (x : UnitAddCircle)` 是 $e^{2\pi i hx}$，故 (4) 的右边与项目所用两个 circle Fourier 因子的乘积一致。项目在 $\mathbb R\times\mathbb R$ 上使用的乘积范数与通常 Euclidean 范数等价，不改变 Schwartz 类或上述绝对可积性。

## 四、绝对可和性与当前 Lean 类型

`PoissonTwoInput.lean:22` 中 `StandardPoissonTwo` 要求三部分：原整数格取值可和；对偶整数格的 `fourierTwo` 取值可和；所有实平移的式 (4)。第一项的定义只写零平移，但文献公式实际支持每个固定平移的绝对收敛。

这两端可和性没有被藏入本文的平均估计。为直接检查衰减足够，令 $g$ 为任意二维 Schwartz 函数。存在 $C_g$，使

\[
 |g(a,b)|\le C_g(1+\max(|a|,|b|))^{-3}.
 \tag{6}
\]

整数方框壳 $\max(|a|,|b|)=j$ 在 $j\ge1$ 时恰有 $8j$ 个点，所以 (6) 的格点绝对和由常数乘
$1+\sum_{j\ge1}j(1+j)^{-3}$ 控制。将此用于 $g=f$ 和 $g=\widehat f_{-}$，得两端绝对可和；用于每个固定的平移函数又得平移侧绝对收敛。有限维完备空间 $\mathbb C$ 中，这正支持 Lean `Summable` 所用的无条件求和解释。

因此，文献中的普通二维公式没有比现有 `StandardPoissonTwo` 弱的维数、复值性、平移、归一化或收敛范围。上面的适配只涉及普通 Schwartz/Fourier 分析，不涉及周期权、椭圆曲线系数、Mellin 核、均值估计、RH 或 BSD。

## 五、交付边界与建议引用方式

可将这个上游来源准确写为：

> 普通二维 Schwartz Poisson 求和使用 Cohn–Elkies (2003), §2, equation (2.1), Definition 2.2 and the following paragraph, p. 693；取 $\Lambda=\mathbb Z^2$，对实部、虚部分别应用，并将其正指数 Fourier 约定经频率取反改为本文约定。另参 Tao (2009), §3, equation (8), Exercises 38 and 54。

同时保留：Stein–Weiss VII.2.6 是上述正式文献与 mathlib 一致指向的经典来源，但原书页仍未独立见到。

本轮不解除 `StandardPoissonTwo` 的显式参数，不产生新的 `#print axioms` 结果，也不扩大任何统一构建的已认证范围。用户允许明确引用真正上游的标准结果；因此这个来源核查可以支持保留普通二维 Poisson 为已注明文献的输入，不能支持把本文的周期估计或最终矩定理移到上游。
