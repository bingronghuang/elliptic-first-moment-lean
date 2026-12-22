# `EllipticArithmeticConductorInput` 的来源与可拆分证明

本轮只读复核原稿、归档文献、锁定 mathlib 和已通过模块，未运行 Lean/Lake，未编辑任何已通过模块。下文给出精确的数学推导及下一步可实现的声明；除特别注明的既有接口外，不把文字证明或拟议声明计为内核验证。

当前草稿 `FunctionalConductorArithmetic.lean` 的 `EllipticArithmeticConductorInput` 要求：对每个非奇异整数短模型，存在一个满足真实函数方程的正模数 \(N\)，对所有素数 \(p\)，mathlib 实际所选最小模型的整判别式属于 \(\mathfrak m_p^{v_p(N)}\)，并且该曲线在 \(p\) 处乘法约化时 \(v_p(N)=1\)。这是**若干经典结果及标准推论组成的接口**，不是 Silverman 或 BCDT 某一条定理的逐字陈述。它没有当前整模型的判别式整除、赋值1模型的最小性、计数估计、范数方程估计或本文上下界作为输入；这些初等连接已移到同文件的未编译证明中。

## 1. 原文分别证明什么

以下 Silverman 页码均为 *The Arithmetic of Elliptic Curves*, second edition, GTM 106, Springer, 2009 的书印页；本地为带2015勘误的二版重印。

| 来源 | 原文内容 | 此处使用及限制 |
|---|---|---|
| BCDT, JAMS 14 (2001), no.4, 843–939, Theorem A | 每条 \(E/\mathbb Q\) 模性。 | 为适用于所有有理椭圆曲线的模性基础；不是 Ogg–Saito、导子整除判别式或本文平均估计的来源。归档 `05_BCDT.txt` 第20行。 |
| BCDT, Introduction，归档第112–125行，条件(1)–(6)及其说明 | 对椭圆曲线，模性等价于其 \(L\)-函数等于某个 weight2、level \(N(E)\) 的 eigenform 的 \(L\)-函数；正文将相关等价的论证归于 Carayol、Faltings、Shimura 等。 | 可以解释“模性”中通常算术导子层数的识别。不能只引用 Theorem A 的一句话而把这一层数识别或局部 Euler 相容性当作定义完成。归档首页仍为预印本 AMS 占位版式，出版信息由冻结稿书目交叉核对。 |
| Silverman C.16，p.449，局部因子定义与随后收敛说明 | 好约化因子分母 \(1-a_pT+pT^2\)；split/nonsplit multiplicative 为 \(1-T\)、\(1+T\)；additive 为1。算术 Euler 乘积在 \(\Re z>3/2\) 收敛且解析。 | 与 mathlib `localPolynomial` 的四类定义对应。草稿规格要求 \(\Re s>2\) 时在 \(z=s+1/2\) 有 `LSeriesHasSum`，范围更窄且安全。数域有限素位与 \(\mathbb Q_p\) 版本的具体代码相容性仍应保留为对接工作。 |
| Silverman C.16，p.450，导子指数定义 | 好约化 \(f_p=0\)，乘法约化 \(f_p=1\)，加法约化 \(f_p=2+\delta_p\)；剩余特征不为2、3时 \(\delta_p=0\)。导子为 \(N_E=\prod_p p^{f_p}\)。 | 给出“坏约化处导子有素因子”和“乘法约化指数1”。不能把2、3的野分歧项删去。 |
| Silverman C.16, Proposition 16.2，p.450 | **Ogg–Saito 公式** \(f_p=d_p+1-m_p\)，其中 \(d_p=\operatorname{ord}_p\mathcal D_E\)，\(m_p\) 为最小完整 Néron 模型特殊纤维的不可约分支数，不计重数。 | 原文并非逐字“\(N_E\mid\Delta\)”。须加 \(m_p\ge1\)、最小性比较及逐素数整除判别。 |
| Silverman C.16, Theorem 16.3，p.451 | 对通常算术导子 \(N_E\)，\(\xi_E(z)=N_E^{z/2}(2\pi)^{-z}\Gamma(z)L_{\rm ar}(z,E)\) 延拓为整个函数，并满足 \(\xi_E(z)=w\xi_E(2-z)\)、\(w=\pm1\)。 | 这是本项目 FE 存在性的直接标准来源。令 \(z=s+1/2\)，草稿完成因子比 \(\xi_E(s+1/2)\) 少一个 \(N_E^{1/4}\)；精确比较与 FE 等价已有未编译草稿。 |
| Silverman C.16, Theorem 16.4(a)，p.451 | 与 \(E\) 对应的函数是 weight2、level \(N_E\) 的尖点形式。 | 支持模形式层数解释。本轮的完成因子、根数及反射归一化直接依据16.3，不从抽取文本中另行解释 Fricke 算子的归一化。 |
| Silverman III.1, Table 3.1，p.45 | \(\Delta=u^{12}\Delta'\)、\(c_4=u^4c_4'\)，短方程 \(\Delta=-16(4a^3+27b^2)\)。 | 判别式与不变量换元为代数恒等式；项目已有相应实际 `VariableChange` 证明，不能再包装为本文新的假设。 |
| Silverman VII.1, Remark 1.1、Proposition 1.3，pp.186–187 | 整模型 \(v_p(\Delta)<12\) 即最小；最小模型存在；整模型变到最小模型时 \(u,r,s,t\in\mathbb Z_p\)。 | 提供文字证明的最短路线。下述 \(p\nmid a\) 路线可复用已通过的项目接口，减少对这段局部结论的整体输入。 |
| Silverman VII.5, Proposition 5.1，p.196 | 对**最小**模型，好约化当且仅当 \(v_p(\Delta)=0\)；乘法约化当且仅当 \(v_p(\Delta)>0\)、\(v_p(c_4)=0\)。 | 最小性不能省略。mathlib 的 `HasGoodReduction`、`HasMultiplicativeReduction` 都包含 `IsMinimal`。 |

C.16.2 的证明说明：Ogg [200] 未覆盖混合特征 \((0,2)\)，Saito [217] 给出了所有特征的结果。因此覆盖任意整数模型、尤其2处的整除结论应称 **Ogg–Saito**，不能仅以 Ogg 原论文的全特征结论引用。Silverman 的书目分别为 A. P. Ogg, “Elliptic curves and wild ramification,” *Amer. J. Math.* **89** (1967), 1–21；T. Saito, “Conductor, discriminant, and the Noether formula of arithmetic surfaces,” *Duke Math. J.* **57** (1988), no.1, 151–173。本轮核对了 Silverman 的陈述、归属与书目，未重新核验这两篇原始论文。

## 2. 从 Ogg–Saito 到任意整短模型的整除性

固定非奇异整数短模型 \(W:y^2=x^3+ax+b\)，令 \(D=|\Delta(W)|>0\)。对每个素数 \(p\)，令 \(d_p\) 为其曲线最小判别式的指数，令 \(f_p=v_p(N_E)\)。最小完整 Néron 模型的特殊纤维非空，因而其不可约分支数满足 \(m_p\ge1\)。由 C.16.2，

\[
f_p=d_p+1-m_p\le d_p.\tag{1}
\]

当前方程的系数在 \(\mathbb Z_p\) 中，所以它是定义最小判别式时允许比较的整模型。**由最小性的定义**便有

\[
d_p\le v_p(D).\tag{2}
\]

这一步不要求当前方程最小，也不要求全局最小模型仍是短方程。Table 3.1 和 VII.1.3(d) 还能给出 \(v_p(D)-d_p=12v_p(u)\ge0\)，但证明式(2)只需要最小性的定义。

式(1)–(2)逐素数给出 \(v_p(N_E)\le v_p(D)\)，于是

\[
N_E\mid D=16|4a^3+27b^2|.\tag{3}
\]

其中最后一步是正整数唯一分解的初等推论；对应 `Nat.factorization_le_iff_dvd`，不应作为 Ogg–Saito 公式的组成部分隐藏。式(1)在2、3处同样使用完整 Ogg–Saito 公式，**没有**假设这两处的加法导子指数等于2。

当前接口只对 mathlib **实际所选最小模型**输入标准的导子指数—最小判别式不等式，以极大理想幂的成员关系表达。式(2)–(3)已写成同文件的未编译证明；仍不能称为内核通过。没有引入任意整数 \(d_p,m_p\) 作为未连接到真实对象的“证书”。

## 3. 赋值为1的弱局部条件

设 \(p>3\)、\(F=4a^3+27b^2\ne0\)，且 \(v_p(|F|)=1\)。文字证明可直接使用

\[
v_p(\Delta)=1<12
\ \Longrightarrow\ W\text{ 最小}
\ \Longrightarrow\ W\text{ 坏约化}
\ \Longrightarrow\ f_p>0
\ \Longrightarrow\ p\mid N_E.\tag{4}
\]

这里第一步用了 \(p\nmid16\)，第二步用 VII.1 Remark 1.1，第三步用 VII.5.1(a)，最后两步用 C.16 的导子定义。式(4)本身是这些结果的推论，并非单独引文中的定理。

更适合现有 Lean 模块的路线是先自行证明 \(p\nmid a\)。由 \(v_p(|F|)=1\) 得 \(p\mid F\) 且 \(p^2\nmid F\)。若 \(p\mid a\)，则 \(p\mid27b^2\)。由 \(p\nmid27\) 和素性得 \(p\mid b\)，从而 \(p^2\mid4a^3+27b^2\)，矛盾。因此

\[
p\nmid a,\qquad p\nmid48a,\qquad c_4(W)=-48a.\tag{5}
\]

若 \(W\) 不最小，项目已通过的实际换元接口产生一个整目标模型和参数 \(u\)，且 \(p\mid u\)。不变量缩放恒等式给出 \(p^4\mid48a\)，与式(5)矛盾。因此 \(W\) 最小。此时模 \(p\) 有 \(\overline\Delta=0\)、\(\overline{c_4}\ne0\)，故实际约化为乘法约化。C.16 的标准关系给出更强的

\[
f_p=1,\tag{6}
\]

再由导子乘积定义得到所需 \(p\mid N_E\)。这里无需求整个导子、Tate 算法分类或任何计数估计。

## 4. 可直接复用的已通过接口与拟议声明

上界代理本轮确认，下列接口已经单文件编译通过；它们虽位于 `SmallPrime` 命名空间，列出的语句对任意素数或任意 DVR 适用，并不附加 \(p=2\) 或3条件。

| 步骤 | 已通过接口与需要补出的推导 |
|---|---|
| 从整数赋值得到一次整除而非二次整除 | `Nat.Prime.pow_dvd_iff_le_factorization`、`Int.natAbs_dvd_natAbs`，再以素数整除乘积/幂证明式(5)。现有未编译声明为 `conductor_prime_not_dvd_a_of_valuation_one`。 |
| 非最小产生可下降换元 | `SmallPrime.exists_small_scaling_of_not_isMinimal`，返回实际 `VariableChange`、目标 `IsIntegral` 以及乘法赋值 \(v(u)<1\)。 |
| 将 \(u\) 提升到 \(\mathbb Z_p\) 并提取 \(p\mid u\) | `SmallPrime.exists_padic_scaling_of_valuation_lt_one`。原模型的 `padicShortCurve_integral` 实例已有。 |
| 不变量缩放给出整数整除 | `SmallPrime.integralScaledInvariants_of_padic_change` 取 \(e=1\)，产生 \(p^4\mid48a\) 和 \(p^6\mid864b\)。这里只需第一条，与式(5)矛盾。现有未编译声明 `conductor_padicShortCurve_minimal` 直接以 \(p\nmid a\) 为假设。 |
| 识别 \(c_4\) | `SmallPrime.padicShortCurve_integral_c4` 给整模型 \(c_4=-48a\)。判别式公式可直接展开库定义以 `ring` 证明，或由 `ShortModel.curve_discriminant` 的基变换推出。 |
| 剩余域与赋值的关联 | mathlib 的 `PadicInt.residueField : ResidueField ℤ_[p] ≃+* ZMod p`、`valuation_lt_one_iff_mem`、`valuation_eq_one_iff_notMem`、`PadicInt.maximalIdeal_eq_span_p`、`PadicInt.pow_p_dvd_int_iff`。由式(5)与 \(p\mid F\)得到 `HasMultiplicativeReduction` 的两个赋值条件。 |

`SmallPrimeReductionCriteria.lean` 与 `SmallPrimeResidueModel.lean` 中还已有贴合最后一步的草稿接口，包括 `multiplicativeReduction_iff_reduction_invariants` 和 `integerCurve_padic_reduction`。**本次接获的状态是这些相关新接口尚未全部编译，因此这里只登记为草稿，不能当已验证依赖。** 即使不等它们，也可用上表的 mathlib 原始声明直接完成同样的短证明。

静态草稿 `conductor_padicShortCurve_multiplicative_of_valuation_one` 的终点语句为：对 `p.Prime`、\(p>3\)、\(F\ne0\) 及 `F.natAbs.factorization p = 1`，证明

```lean
(SmallPrime.padicShortCurve (p := p) a b).HasMultiplicativeReduction ℤ_[p]
```

它是关于**真实** \(p\)-进短模型的证明草稿，不依赖 FE 模数或导子输入。随后才使用有来源的标准上游关系“同一有理曲线在 \(p\) 处乘法约化 \(\Rightarrow f_p=1\)”及 FE 唯一性。当前 `EllipticArithmeticConductorInput` 中已用通常的导子—约化关系替换特定的赋值1蕴含。`conductor_curve_baseChange_padic` 另给出 `ShortModel.curve` 在 \(\mathbb Q_p\) 上基变换等于 `padicShortCurve` 的逐系数证明草稿。两者均未编译。

## 5. 从实际最小模型推出当前模型整除性的 Lean 路线

这里可全程使用库的**乘法赋值**，避免把 `Padic.valuation` 的加法赋值和 `HeightOneSpectrum.valuation` 混用。令 \(W_{\min}=W.\mathrm{minimal}(\mathbb Z_p)\)。标准 Ogg–Saito 推论可以精确给为

\[
v^{\mathrm{mult}}_p(\Delta(W_{\min}))
\le \operatorname{WithZero.exp}(-v_p(N_E)).\tag{7}
\]

式(7)应引用“导子指数不超过最小判别式指数”的标准推论；由于本库尚无 Néron 特殊纤维和通常导子定义，式(7)仍是明确的经典上游边界，不能声称在此重新证明了 Ogg–Saito。

之后的步骤不需新增外部数学输入：

1. 用所选最小模型的换元及其逆，把 `SmallPrime.minimal_discriminant_valuation_ge` 应用到 \(W_{\min}\) 与当前整模型，得到
   \(v^{\rm mult}_p(\Delta(W))\le v^{\rm mult}_p(\Delta(W_{\min}))\)。这与加法指数的式(2)方向相反，正是库的约定。
2. 与式(7)合成，用 `valuation_of_algebraMap`、`intValuation_le_pow_iff_mem` 把结论转为当前整判别式属于极大理想的 \(v_p(N_E)\) 次幂。
3. 用 `PadicInt.maximalIdeal_eq_span_p`、主理想幂和 `Ideal.mem_span_singleton`，得到 \((p:\mathbb Z_p)^{v_p(N_E)}\mid\Delta(W)\)。再用 `PadicInt.pow_p_dvd_int_iff` 得整数中的同一整除式。
4. 用 `Int.natAbs_dvd_natAbs` 和 `Nat.Prime.pow_dvd_iff_le_factorization` 转成自然数素因子指数比较。非素数索引的 `Nat.factorization` 为0；由 `Nat.factorization_le_iff_dvd` 取得式(3)。

这条路线把任意整模型比较与最终整数整除都交回 Lean 内部。它使用真实 `minimal` 与 `VariableChange`；没有任意“最小指数证书”，也没有隐含本文计数结论。`FunctionalConductorArithmetic.lean` 中已写入私有辅助定理 `conductor_current_discriminant_valuation_le_minimal` 和公开定理 `conductor_padic_discriminant_pow_dvd_of_minimal`，并用它们证明 `ellipticFEConductor_dvd_discriminant`。这些新证明均未编译。

上界代理明确确认：第1步可调用的 `SmallPrime.minimal_discriminant_valuation_ge` 仍在 **`SmallPrimeMinimalModelChange.lean` 的未编译草稿**中。为不引入这条未认证依赖，当前导子草稿直接使用库中 `IsMinimal.val_Δ_maximal.ge` 与 `valuation_Δ_aux_eq_of_isIntegral` 实现该特定比较。第4节所列 `SmallPrimeMinimalityCriterion` 的两条接口及 `SmallPrimePadicIntegralChange` 的九条接口已经通过；本轮新增直接比较证明仍未编译，两者状态不能混同。

## 6. 当前审计结论

当前输入已经缩减为标准 FE、真实所选最小模型上的导子指数比较、乘法约化处的导子指数1关系。式(5)到真实乘法约化、从实际最小模型到任意整模型判别式的比较，以及最后的整数整除，均已移出输入，写成待编译证明。原始 Ogg–Saito 公式与通常算术导子定义仍是库基础缺口，应明确保留。

FE 模数唯一性只负责将标准算术导子的性质转移给固定的 `ellipticFEConductor`；**函数方程本身不推出**式(3)或式(6)。正商平方类构造、\(R\mapsto r\) 归约、真实平方因子计数、\(T/6\)、有界 \(T\) 和比例盒常数仍属于本项目自行证明的内容，均不得纳入这个经典输入。
