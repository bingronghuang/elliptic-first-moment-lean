# 经典大筛和 Dirichlet L 均方的输入边界

这是对归档原文的定位记录，不表示这些经典定理已在本项目 Lean 中重证。本文额外周期、共同系数、导子纤维和矩估计仍须由本项目证明。

## Gallagher 的两个原始输入

P. X. Gallagher, *A large sieve density estimate near σ=1*, Invent. Math. 11 (1970), 329–339，p. 332：

- Lemma 3，式 (14)：对有限区间 `y<n≤y+z` 上共同复系数 a_n，所有本原乘法字符的和满足
  `Σ_{q≤Q} Σ_{χ mod q}* |Σ a_n χ(n)|² ≪ (Q²+z) Σ|a_n|²`。
- Theorem 3，式 (15)：`T>1`，`S(χ,t)=Σ a_n χ(n)n^{it}` 时，
  `Σ_{q≤Q} Σχ* ∫_{−T}^T |S(χ,t)|² dt ≪ Σ (Q²T+n)|a_n|²`。

常数为绝对常数。原文的 T 范围按 `T>1` 登记；需要 `T=1` 时可将积分区间扩到 `[-2,2]`，再吸收绝对常数。复共轭和 `t↦−t` 改变不影响均方。

本稿 `lf:hybrid-LS` 的 `a_r/√r`、`r≈P` 是对原公式的代入。因此必须另外证明系数范数、n 的上界、竖直平移引入的系数仅改变模长；若系数依赖 k 或字符，也必须先证明允许分成共同系数序列。原文没有给出本稿 `lf:conductor-fiber`，也没有给出 `lf:joint-block` 或 `lf:pole-polynomial`。

归档文本：`references/elliptic_curve_first_moment/metadata/text/08_Gallagher.txt`。本地书目和冻结稿一致。

## Baier–Zhao 的均方版本

S. Baier and L. Zhao, *On the low-lying zeros of Hasse–Weil L-functions for elliptic curves*, Adv. Math. 219 (2008), 952–985，Lemma 6，取 r=2：

`Σ_{χ mod q} ∫_{−T}^T |L(1/2+it,χ)|² dt ≪_ε (qT)^(1+ε)`。

归档文本的求和没有本原星号，说明是所有模 q 字符；隐含常数只依赖 ε。形式化输入限制为 `q≥1, T≥1`。原文写 `T>0`，但这里不借用其趋近零区间的陈述；`0≤T≤1` 所需上界由扩大到 `T=1` 得到。本稿相应写成 `q(T+1)`。

Lemma 6 明确指向 H. L. Montgomery, *Topics in Multiplicative Number Theory*, LNM 227, Springer, 1971，Theorem 10.1，p. 75。当前归档 Montgomery 的公式 OCR 不完整，因此不能把 OCR 作为其原式逐字核对的证据；上游输入暂按清晰可读的 Baier–Zhao Lemma 6 的上述限制版本登记。证明该限制版本与本稿的非本原角色、固定字符扭转及立方映射多重性相容，仍是本文的适用性证明。

归档文本：`01_BaierZhao.txt` 约第 401–408 行，`11_Montgomery.txt` p. 75 所在段。Baier–Zhao 的其他结果中出现 RH 条件不自动附加给这个无条件的经典均方引理；本项目也不使用其 RH 下平均秩结论。
