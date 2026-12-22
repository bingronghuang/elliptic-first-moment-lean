# 固定进展素数与高度家族计数的来源核查

核查日期：2026-12-21。本笔记补充 `UPSTREAM_INDEX_ZH.md` 中尚未精确定位的两项。以下是来源核查与数学连接说明，不是新的 Lean 编译证书；本轮没有修改原论文、参考文献档案或 Lean 源码。

## 1. 模 24 的固定进展素数下界

冻结稿 `source_snapshot/project/lower_bridge.tex:151–155` 使用

\[
 \mathcal P_D=\{p\in\mathbb N:D<p\le2D,\ p\text{ 为素数},\ p\equiv1\pmod{24}\},
 \qquad |\mathcal P_D|\gg D/\log D.
 \tag{1}
\]

所需精确版本是：存在绝对常数 \(c>0\) 和 \(D_0\ge2\)，使每个实数 \(D\ge D_0\) 满足 \(|\mathcal P_D|\ge cD/\log D\)。这里模数固定为 24；没有随 \(D\) 变化的模数，也没有关于短于 \((D,2D]\) 的区间的要求。

### 已核对的原书来源

H. L. Montgomery, *Topics in Multiplicative Number Theory*, Lecture Notes in Mathematics 227, Springer, 1971，Chapter 15，Theorem 15.1，印刷页 134，式 (15.4)；误差量定义在印刷页 133，式 (15.1)–(15.2)。核对的是现有完整出版版档案，版权页说明为 1971 年第一版的 1986 年第二次印刷。

- [完整书档案](../../../references/elliptic_curve_first_moment/11_Montgomery_1971_Topics_in_Multiplicative_Number_Theory_published.pdf)。
- 已目视核对 [印刷页 133，PDF 第 142 页](upstream_primes_family_sources/Montgomery-142.png) 和 [印刷页 134，PDF 第 143 页](upstream_primes_family_sources/Montgomery-143.png)。

原书定义

\[
 \psi(x;q,a)=\sum_{\substack{n\le x\\n\equiv a\pmod q}}\Lambda(n),\qquad
 E(x,q)=\max_{(a,q)=1}\left|\psi(x;q,a)-\frac{x}{\varphi(q)}\right|,
 \qquad E^*(x,q)=\max_{y\le x}E(y,q).
\]

Theorem 15.1 给出：对每个固定 \(C>0\)，在

\[
 x^{1/2}(\log x)^{-C}\le Q\le x^{1/2},\qquad x>x_0(C)
\]

的范围内，有

\[
 \sum_{q\le Q}E^*(x,q)\ll x^{1/2}Q(\log x)^{13}.
 \tag{2}
\]

这是书中的无条件 Bombieri–Vinogradov 定理。这里仅用它核实固定模数素数定理的来源；本文真正需要的上游接口可以只陈述 (1)。不需要将 (2) 的整个平均模数范围加入接口。

### 从原书定理到本文范围

在 (2) 中固定 \(C=16\)，令 \(Q=\lceil x^{1/2}(\log x)^{-16}\rceil\)。当 \(x\) 足够大时，\(24\le Q\le x^{1/2}\)，且 \(Q\le2x^{1/2}(\log x)^{-16}\)。由于 \(\varphi(24)=8\) 和 \((1,24)=1\)，(2) 的非负单项给出

\[
 \psi(x;24,1)=\frac{x}{8}+O\!\left(\frac{x}{(\log x)^3}\right).
 \tag{3}
\]

令 \(\vartheta(x;24,1)=\sum_{p\le x,\ p\equiv1\, (24)}\log p\)。指数至少为二的素数幂贡献至多 \(O(\sqrt x(\log x)^2)\)，故由 (3)

\[
 \sum_{p\in\mathcal P_D}\log p
 =\vartheta(2D;24,1)-\vartheta(D;24,1)
 =\frac D8+O\!\left(\frac D{(\log D)^3}+\sqrt D(\log D)^2\right).
 \tag{4}
\]

增大 \(D_0\) 后，(4) 的右侧至少为 \(D/16\)。每个 \(p\in\mathcal P_D\) 满足 \(\log p\le\log(2D)\)，所以对 \(D\ge D_0\)

\[
 |\mathcal P_D|\ge\frac{D}{16\log(2D)}\ge\frac{D}{32\log D}.
 \tag{5}
\]

因而可取 \(c=1/32\)，代价是保留未指定的充分大阈值 \(D_0\)。冻结稿取 \(D=Y^\delta\)，其中每个固定 \(\varepsilon>0\) 对应一个固定 \(\delta>0\)；使用 (5) 时需 \(Y\ge D_0^{1/\delta}\)。这允许最终渐近式的起始点依赖 \(\varepsilon\)，不宣称对 \(\delta\to0\) 的统一起始点。

`PrimeProgressionDyadic.lean` 已通过单线程直接 Lean 检查 `check-prime-progression-003`：退出码为0，源码与日志 SHA-256 一致，8条定理及输入命题的9条显式公理打印仅含 `propext`、`Classical.choice`、`Quot.sound`。源码 SHA-256 为 `ab86d6cffd89890d6a7a2aaceff17e1f44c87320c2dbcb7a1c06b8cfa710608c`，证据见 [检查摘要](logs/check-prime-progression-003-summary.json) 和 [完整日志](logs/check-prime-progression-003.log)。这是单文件开发检查，统一认证范围尚未增加。

其上游输入 `FixedModTwentyFourPNTInput` 只陈述实际计数函数的极限 \(\pi_{24}(x)\log x/x\to1/8\)；从极限到真实 dyadic 素数集合的下界及 \(D=Y^\delta\) 阈值在证明侧完成。原书 (2) 经固定模数、去素数幂及部分求和得到该极限的转换尚未形式化，仍明确列为上游输入。此代码不直接假设 (1) 或 (5)，没有解除该输入条件，也未证明最终原始模型转移。

## 2. Brumer 的高度家族计数

冻结稿 `source_snapshot/project/main.tex:63–90` 的家族由非奇异整数短方程

\[
 y^2=x^3+ax+b,\qquad
 \max(4|a|^3,27b^2)\le X,\qquad
 p^4\nmid a\ \text{或}\ p^6\nmid b\quad(\text{每个素数 }p)
 \tag{6}
\]

组成，目标计数是

\[
 |\mathcal E(X)|=
 \frac{2^{4/3}}{3\sqrt3\,\zeta(10)}X^{5/6}+O(X^{1/2}).
 \tag{7}
\]

### 原始引理、定义及版本

A. Brumer, *The average rank of elliptic curves. I*, Invent. Math. 109 (1992), 445–472，Lemma 4.3，印刷页 455。定义在印刷页 454–455；原始性条件是印刷页 446 的式 (1.2)。

- [出版版档案](../../../references/elliptic_curve_first_moment/06_Brumer_1992_Average_rank_I_published.pdf)。
- 已目视核对 [印刷页 446，PDF 第 2 页](upstream_primes_family_sources/Brumer-02.png)、[印刷页 454，PDF 第 10 页](upstream_primes_family_sources/Brumer-10.png) 和 [印刷页 455，PDF 第 11 页](upstream_primes_family_sources/Brumer-11.png)。

Brumer 定义

\[
 \mathcal D(T)=\{E_{r,s}:|r|\le T^{1/3},\ |s|\le T^{1/2}\},
\]

令 \(\mathcal M(T)\) 为满足“若 \(p^4\mid r\)，则 \(p^6\nmid s\)”的模型，再令 \(\mathcal C(T)\) 为其中判别式不为零者。Lemma 4.3 的原文公式为

\[
 |\mathcal C(T)|=\frac{4T^{5/6}}{\zeta(10)}+O(T^{1/2}).
 \tag{8}
\]

引理用 Möbius 反演证明，不假设模性或 RH。原书同页之后的 Theorem 4.4 才对秩的估计加入相应假设，不能将这些假设反向附加到 Lemma 4.3，也不能用该秩估计取代本文证明。

印刷页 454 最末行复述原始性条件时将最后的 \(s\) 印成了 \(r\)；该行明确回指 (1.2)，而印刷页 446 的 (1.2) 正确写为 \(s\)。本笔记及 (6) 均采用 (1.2)，不沿用该排印错误。

### 固定箱尺寸变化及误差

令

\[
 A=\alpha X^{1/3},\quad B=\beta X^{1/2},\qquad
 \alpha=4^{-1/3},\quad\beta=27^{-1/2}.
\]

这正是 (6) 的箱尺寸。对 \((a,b)\ne(0,0)\)，原始性指标为
\(\sum_{d^4\mid a,\ d^6\mid b}\mu(d)\)。由于 \(\alpha,\beta\le1\)，非零项只可能有 \(d\le X^{1/12}\)。所以原始非零模型数为

\[
 \sum_{d\le X^{1/12}}\mu(d)
 \left[
 \left(2\left\lfloor\frac A{d^4}\right\rfloor+1\right)
 \left(2\left\lfloor\frac B{d^6}\right\rfloor+1\right)-1
 \right].
 \tag{9}
\]

减去的一是原点，必须在使用 Möbius 反演前排除。展开两个取整项，(9) 等于

\[
 4AB\sum_{d\le X^{1/12}}\frac{\mu(d)}{d^{10}}
 +O\!\left(A\sum_{d\ge1}d^{-4}+B\sum_{d\ge1}d^{-6}+X^{1/12}\right).
 \tag{10}
\]

用绝对收敛的恒等式 \(\sum_{d\ge1}\mu(d)d^{-10}=1/\zeta(10)\) 延长主项，尾部误差为 \(O(ABX^{-9/12})=O(X^{1/12})\)。奇异整数模型形如 \(a=-3t^2,b=2t^3\)，其箱内数量为 \(O(X^{1/6})\)；这一参数化也见 Brumer p.455。因此删去奇异原始模型仍只产生 \(O(X^{1/6})\)，(10) 给出

\[
 |\mathcal E(X)|=\frac{4\alpha\beta}{\zeta(10)}X^{5/6}+O(X^{1/2}).
\]

最后 \(4\alpha\beta=2^{4/3}/(3\sqrt3)\)，即为 (7)。误差常数可依赖固定的 \(\alpha,\beta\)；本文取定这两个值后就是绝对常数。该推导不仅给出数量级，也保留冻结稿写明的 \(O(X^{1/2})\)。

### 与 PPVW 的核对

J. Park, B. Poonen, J. Voight and M. M. Wood, *A heuristic for boundedness of ranks of elliptic curves*, J. Eur. Math. Soc. 21 (2019), 2859–2903，§5.1，式 (5.1.1)。现有归档是 arXiv:1602.01431v3（2018-07-10），所以本次核实的页码是该预印本 p.11，不能标作出版版印刷页码。

- [归档 v3](../../../references/elliptic_curve_first_moment/12_Park_Poonen_Voight_Wood_2019_Boundedness_of_ranks_arxiv_v3.pdf)。
- 已目视核对 [第 11 页](upstream_primes_family_sources/PPVW-11.png)。

该页定义的原始短模型及高度 \(\max(|4A^3|,|27B^2|)\) 与 (6) 完全一致；明确说明每个 \(\mathbb Q\)-同构类恰取一个模型，并以 Brumer Lemma 4.3 为来源，写出

\[
 \#\mathcal E_{\le H}=(\kappa+o(1))H^{5/6},\qquad
 \kappa=2^{4/3}3^{-3/2}\zeta(10)^{-1}.
\]

此主常数与 (7) 相同，但 PPVW 此处只陈述渐近式；冻结稿的较精确误差应由 Brumer 的 Möbius 论证及 (9)–(10) 支持。

原始短模型与实际 \(\mathbb Q\)-同构类之间的对应，以及 (9)–(10) 的有限和计数，目前尚未在本项目接成完整 Lean 证明。来源核查没有解除这些形式化连接任务。

## 3. 可用于上游索引的准确文字

| 项目 | 精确来源与当前边界 |
|---|---|
| 固定等差数列素数定理 | Montgomery, *Topics in Multiplicative Number Theory*, Chapter 15, Theorem 15.1, p.134，式 (15.4)；定义在 p.133。`FixedModTwentyFourPNTInput` 是固定模数24的实际 \(\pi\) 极限；原书BV到该极限的转换仍未形式化。由此推出真实 dyadic 下界及阈值的 `PrimeProgressionDyadic` 已通过单文件检查003，统一认证范围未增加；无RH假设。 |
| 高度家族计数 | Brumer, Lemma 4.3, p.455；模型条件为 p.446 式 (1.2)，箱与非奇异限制见 pp.454–455。按固定箱尺寸进行 (9)–(10) 得冻结稿的主常数与 \(O(X^{1/2})\)。PPVW §5.1、式 (5.1.1)，归档 v3 p.11，确认相同家族与常数；实际模型对应及计数尚待形式化。 |

本节素数定理一行已同步至 `UPSTREAM_INDEX_ZH.md`；高度族计数的形式化状态保持不变。

## 4. 归档证据

源文件 SHA-256：

| 源文件 | SHA-256 |
|---|---|
| Montgomery 完整出版版 | `d7327cf67211a1b338768c5d25712bb987e08164bf4906bd270e0493b6a372aa` |
| Brumer 出版版 | `ab19dc42ed519abfe15e03d947c7fe359b3a8b04d4b5d9081fc130d963a3d580` |
| PPVW arXiv v3 | `869b3852dbd145984b1d92587f8a219857af0151e2fdb87aae770c252962afa6` |

所有 PNG 由现有 PDF 用 Poppler 生成并逐页查看；原始参考文件只读。Montgomery 上述两页的 OCR 会遗漏公式，定理范围和 \((\log x)^{13}\) 是从整页图像核实的，不能仅凭 OCR 文本复原。

另尝试取得 Davenport 第二版 Chapter 20；服务返回章节 HTML 而非 PDF，已按真实类型保存为 `upstream_primes_family_sources/Davenport_1980_Chapter20_download_response.html`。该响应不是原书正文，本笔记不把它作为已核实的定理来源。
