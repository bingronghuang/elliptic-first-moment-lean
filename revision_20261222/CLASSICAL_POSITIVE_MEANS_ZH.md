# 通用非负乘积平均与 Abel 尾和输入

本文件将经典求和工具与本文的实际删除权分开。参考框架为 T. M. Apostol, *Introduction to Analytic Number Theory*, Springer, 1976，第 2 章的 Dirichlet 卷积与乘法函数、第 3 章的算术函数平均及部分求和。以下给出实际使用的通用版本和推导，避免把书中的方法误称为逐字同式的定理。

`ClassicalPrimeProductMeanInput`：对任意非负素数权 a(p)≤A p^−δ（δ>0），令 f(n)=∏p|n(1+a(p))。存在依赖 A、δ、a 的常数 C，使任意 W≥1 和有限 S⊂[1,W] 满足 ∑n∈S f(n)≤CW。标准推导是令 g 在平方自由整数 d 上为 ∏p|d a(p)，其他 d 上为零。则 f=1*g，且

\[
\sum_{n\le W}f(n)=\sum_{d\le W}g(d)\lfloor W/d\rfloor
\le W\sum_d g(d)/d
=W\prod_p(1+a(p)/p)<\infty\cdot W.
\]

最后一个乘积因 ∑n≥2 A/n^(1+δ) 收敛。有限子集版本由非负性得到。这是通用的经典卷积平均工具，不含本论文的模型或删除系数。

`ClassicalPositiveAbelTailInput`：任意 f≥0 若 F(t)=∑1≤n≤t f(n)≤Ct（t≥1），则对 s>1、W≥1，Abel 部分求和给

\[
\sum_{n>W}f(n)n^{-s}
\le sC\int_W^\infty t^{-s}\,dt
=\frac{sC}{s-1}W^{1-s}.
\]

Lean 输入使用任意有限尾子集，因此不把 tsum 的收敛偷放在解释里；需要无限和时另由非负有限子和界推出。上述两个通用工具及所述适配在经典上游边界，不在本项目重证。

`LogDeletionAverage.lean` 证明本论文的具体权 a(p)=2/√p+1/p 满足 a(p)≤3p^−1/2，并识别为实际删除乘积，推出线性平均及严格 v>W 的 W^−9 尾界。后续实际模型的删除系数仍须由已有系数 majorant 桥接，不属于本输入。
