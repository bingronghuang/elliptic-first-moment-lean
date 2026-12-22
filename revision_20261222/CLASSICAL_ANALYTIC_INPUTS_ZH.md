# 新版使用的经典分析输入

范围按用户要求：经典上游结果不在本项目重证，使用准确对象上的显式命题参数。本文的均值、协方差、导子尾界及高度族结论不能作为这些参数。

`ClassicalGammaVerticalLogInput` 是标准 Gamma 竖线质量界：存在绝对 C>0，对所有 0<σ≤1，∫ℝ|Γ(σ+it)|dt≤C(1+log(1/σ))。没有曲线、矩或高度参数。

权威来源为 NIST *Digital Library of Mathematical Functions*：§5.2 的原点简单极点及留数、[5.5.1](https://dlmf.nist.gov/5.5.E1) 的递推公式、[5.11.9](https://dlmf.nist.gov/5.11.E9) 的竖向 Stirling 公式（实部在紧区间内一致）。本输入是这些标准事实的积分推论，而不是声称 DLMF 原式逐字陈述该积分界：|t|≤1 用 Γ(1+σ+it)/(σ+it) 和紧集有界性，积分 (σ²+t²)^−1/2 给 1+log(1/σ)；|t|≥1 用一致竖向衰减。这个通用专门化明确在经典输入侧。

`GammaLogSmoothing.lean` 实际证明将该质量界应用于有限加权模型族的 Cauchy/积分重排；实际多项式矩须由后续项目证明供应，不包含在 Gamma 输入中。
