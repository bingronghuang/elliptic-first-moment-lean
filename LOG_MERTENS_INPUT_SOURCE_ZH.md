# Mertens 乘积输入：来源与形式化边界

新增 LogPrimeProduct.lean 中的 ClassicalMertensProductInput 是一个显式命题参数：

\[
\exists C>0\ \forall x\ge2,\qquad
\prod_{p\le x}\frac p{p-1}\le C\log x.
\]

来源为 F. Mertens, *Ein Beitrag zur analytischen Zahlentheorie*, Journal für die reine und angewandte Mathematik **78** (1874), 46–62，DOI: [10.1515/crll.1874.78.46](https://doi.org/10.1515/crll.1874.78.46)。这是经典 Mertens 乘积公式
\(\prod_{p\le x}(1-1/p)^{-1}\sim e^\gamma\log x\) 的上界推论；有限的 \(2\le x\le x_0\) 区间可增大绝对常数覆盖。本项目按用户“经典上游不证明”的范围，暂不在 Lean 中重证该经典公式。

该输入只涉及普通素数乘积，不包含椭圆曲线局部矩、本文协方差、短二阶矩、导子或参数选择。模块没有声明 axiom，没有 sorry/admit；依赖该经典命题的结果在声明参数中保留 hMertens : ClassicalMertensProductInput。

模块实际证明了
\[
1+\frac1p+\frac{256}{p^2}
\le \frac p{p-1}\exp(256/p^2)
\]
及平方倒数可和性所给的统一误差乘积界，并据此得到任意 \(p\le M\) 的有限素数子集上的 \(O(\log M)\) 界。后续实际局部均值、CRT、两指数分配和共同复系数的估计仍须由本工程已有证明及新增连接证明导出，不作为输入假定。

本记录随新增源码保存；是否通过编译及公理审计以主代理统一生成的日志为准。
