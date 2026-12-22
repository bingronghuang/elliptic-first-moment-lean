# 精确对数证明的经典除数输入

`lean/EllipticFirstMoment/LogDivisorMeanInput.lean` 定义五项显式经典输入，不声明 `axiom`，也不在本轮重证其经典来源。它们只涉及整数的普通除数函数；椭圆曲线、导子、范数方程和本文尾计数均未出现在输入类型中。范数方程、大小平方因子和逐平方类估计仍由新 Lean 模块证明。

## 已读取的来源

Terence Tao, **254A, Notes 1: Elementary multiplicative number theory**, 23 November 2014，§3 “The number of divisors”：

<https://terrytao.wordpress.com/2014/11/23/254a-notes-1-elementary-multiplicative-number-theory/>

本轮通过 WordPress 公共 API 读取原文，保存为 `logs/tao_elementary_multiplicative_20261222.json`；保留公式的文本提取为 `logs/tao_elementary_multiplicative_20261222.txt`。这是一份经典分析数论课程讲义，不将其误称为研究论文。精确定位如下：

- 式 (38)：\(\sum_{n\le x}\tau(n)=x\log x+O(x)\)。
- 式 (39) 及 (46)：\(\sum_{n\le x}\tau(n)/n\ll\log^2 x\)，\(x\ge2\)。
- 式 (51)，取该式中的幂次参数为 2：\(\sum_{n\le x}\tau(n)^2\ll x\log^3x\)，\(x\ge2\)。前文 Exercise 35 陈述通用乘法函数的 \(x\log^{k-1}x\) 上界。
- Theorem 36(iii) 还给出适当 divisor-type 乘法函数的相应均值渐近式；这里只需要上述较弱上界。
- 式 (50) 后讨论显式使用 \(\tau(dn)\le\tau(d)\tau(n)\)。

这些是新输入的已核读出处；没有援引新的 RH、BSD 或其他深层条件结果。

## 输入与出处之间的适配

| 字段 | 通用输入内容 | 已核读来源及适配 |
|---|---|---|
| `squarefree_sum` | 任意平方自由有限集合 \(R\subset[1,Z]\)，\(\sum_{r\in R}\tau(r)^2\ll Z(1+\log Z)^3\) | 式 (51) 的 \(k=2\) 对全体整数成立；限制平方自由或任意子集只会减小非负和。平方自由时也有 \(\tau(r)^2=d_4(r)=4^{\omega(r)}\)。 |
| `squarefree_tail` | 任意平方自由有限集合 \(R\subset(T,\infty)\)，\(\sum_{r\in R}\tau(r)^2/r^2\ll T^{-1}(1+\log T)^3\) | 对式 (51) 使用 Abel 部分求和，或按 \((2^jT,2^{j+1}T]\) 分块；尾和中的 \(\sum_{j\ge0}2^{-j}(1+j)^3\) 收敛，常数不依赖有限集上端点。 |
| `cube_sum` | 固定任意正整数 \(q\)，\(\sum_{0<|a|\le A}\tau(q|a|^3)\ll_q A(1+\log A)^3\)，允许任意有限子集 | 用 \(\tau(qn^3)\le\tau(q)\tau(n^3)\le\tau(q)\tau(n)^2\) 及式 (51)。第二个不等式的局部比较是 \(3e+1\le(e+1)^2\)，\(e\ge0\)；有符号整数最多多一个因子 2。本文最终取 \(q=108\)。 |
| `divisor_sum` | 任意有限 \(R\subset[1,T]\)，\(\sum_{r\in R}\tau(r)\ll T(1+\log T)\) | 式 (38)、非负性及 \(1\le T\le2\) 的有限范围补充。 |
| `divisor_harmonic` | 同样的 \(R\)，\(\sum_{r\in R}\tau(r)/r\ll(1+\log T)^2\) | 式 (39)/(46)、非负性及有界范围补充。 |

源码采用 \(1+\log T\) 而非 \(\log(2T)\)。当 \(T\ge1\) 时二者相差固定比较常数。所有实数阈值和有限集合适配均写在显式输入类型里，尚未在 Lean 重证；来源核对不等于这些适配已经内核认证。

`LogDivisorMeanInput` 是一个通用输入记录，其五项并不逻辑独立。任何引用它的新终点都必须同时展示这个参数；即使 `#print axioms` 只列标准基础公理，也不能据此说该经典输入已经被 Lean 证明。
