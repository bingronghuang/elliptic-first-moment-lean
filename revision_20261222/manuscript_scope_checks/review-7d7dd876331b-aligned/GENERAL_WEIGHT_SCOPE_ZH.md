# 新版 dyadic 引理的一般权范围

审查稿件 SHA256：`7d7dd876331bc9d555a314e7d04054410cf75b7a604cc5e17bd4fec896e26192`。本记录只说明 `lem:raw-fourier-block` 的量词与现有 Lean 接口的关系，不修改论文、Lean 证明或 `revision-main-017` 证书。

## 结论

论文上下界证明实际使用的 Poisson/Fourier 权已经由现有 Lean 证明链覆盖。新版将 dyadic 估计独立陈述为对任意三变量光滑权 `W(h,k,r)` 成立；这一额外一般性的完整 Lean 端点尚未实现。因此可以保留主定理及其所需实际证明链的认证，不能把新版引理的全部任意权量词标作已经形式化。

这里发现的是现有 Lean 声明的范围差异，未据此发现论文的数学错误。补齐一般权不能仅改变文档或把原实例重命名，但也不要求重新证明经典上游结果。

## 论文实际使用的权

本目录 `raw_section.new.tex` 第432行明确给出应用权：

$$
W(h,k,r)=(P/r)^{3/2}\widehat w(Ah/(cr),Bk/(cr))
$$

乘以光滑 dyadic 截断。`raw:essential-lengths` 给出重标导数的统一衰减。固定符号并令 $\kappa=|k|/K$ 后，这正是现有 `RawDyadic.amplitude` 所处理的形状：其参数为 $X=AH/(cP)$、$Y=BK/(cP)$，归一化变量为 $(|h|/H,r/P)$；$k$ 的截断因子在外层求和中保留。Gauss 因子和 $r^{-3/2}$ 的归一化在原有限和中也已经保留，不是只验证了最后的指数计算。

可直接定位到以下定义与定理：

| 内容 | Lean 位置 |
|---|---|
| 实际归一化振幅，含 Fourier 变换、$r^{-3/2}$ 和截断 | `RawDyadicAmplitude.lean:136`，`RawDyadic.amplitude` |
| 实际原 dyadic 有限和及其求和对象 | `RawPeriodicCharacterSplit.lean:213`、`:227`，`rawPeriodicOriginalDyadicTerm`、`rawPeriodicOriginalDyadicBlock` |
| 原有限和等于主字符与非主字符贡献之和 | `RawPeriodicCharacterSplit.lean:257`，`rawPeriodicOriginalDyadicBlock_eq_principal_add_nonprincipal` |
| 实际完整块的估计 | `RawOriginalDyadicBound.lean:30`，`rawPeriodicOriginalDyadicBlock_complete_bound` |
| 对实际块求和，保留所有四种符号和低于一的有效长度 | `RawOriginalDyadicSummation.lean:161`、`:315` |

`revision-main-017` 的 [构建结果](../../verification_runs/revision-main-017/result.json) 记录主目标与端点检查均退出0；该证书所冻结的导入图包含上述实际原块及求和链。本次未改变这些认证文件，也没有启动新的 Lean 编译。

## 已有的一般分析基础

一般权的主要分析工具已有相应声明，可在以后扩展时复用；它们本身不等于完整三变量有限和已经接通。

| 已有声明 | 一般性与依赖 |
|---|---|
| `YoungCubicGeneralKernel.lean:225`，`youngCubicMellinKernel_compact_bound_any_eta` | 任意二维光滑紧支函数 $F$；有限导数阶与常数先于 $F$、尺度、相位及频率选取。 |
| `YoungCubicRealPhase.lean:223`，`realCubicMellinKernel_compact_bound` | 同类三次相位积分的任意实相位版本，对应新版 `lem:raw-cubic-mellin`。 |
| `RawWeightedMellinKernel.lean:52`，`raw_weighted_mellin_vertical_bound` | 任意可测 Mellin kernel，在给定横向和纵向衰减下证明联合可积性及字符加权积分界；Dirichlet 均方是显式经典输入。 |
| `YoungCubicShiftedFormula.lean:63`，`youngCubicDirichlet_nonprincipal_hasSum_shifted_iterated` | 任意二维光滑紧支 $F$ 的实际格点和与移线积分恒等式；其中 kernel 输入可由 `youngCubicMellinKernelInput_proved` 供应。 |
| `RawNonprincipalCommonCoefficients.lean:133`，`youngCubic_lattice_range_sum_eq_tsum` | 一般 $F$ 的有限格点和与无穷和转换。 |
| `RawPrincipalFiniteSums.lean:146`，`raw_principal_finite_absolute_sum` | 任意有点态范数界的权；保留整除频率计数带来的长度增益。 |

这些声明在现有源码中已有证明体；各自编译归属以原构建及覆盖记录为准。本次范围审查没有重新执行这些模块，也不把局部积分界作为完整任意权引理的新证书。

## 仍须泛化的连接

现有最后端点 `rawNonprincipalPointwiseBlock_manuscript_bound`（`RawNonprincipalManuscriptBound.lean:115`）与 `rawPrincipalDyadicBlock_bound`（`RawPrincipalDyadicBlock.lean:387`）均量化 `w : 𝓢(ℝ × ℝ, ℂ)`，通过 `RawDyadic.amplitude w ...` 构造权，未量化任意 `W`。中间对象也保留这一专门形状：

| 连接步骤 | 仍使用专门振幅的模块或声明 |
|---|---|
| 原有限和及字符投影分解 | `RawPeriodicCharacterSplit.lean` |
| $h=Dz$、两次 gcd 分支及符号重排 | `RawNonprincipalReindex.lean:251`，`rawSignedCharacterLatticeSum`，及该文件后续重排定理 |
| 紧支撑与完整有限和接到无穷和 | `RawNonprincipalCompleteSupport.lean:112` |
| 有限和接到移线后的 Mellin 积分 | `RawNonprincipalMellinIdentity.lean:76` |
| 有限字符和、积分顺序与共同系数的连接 | `RawNonprincipalMellinIntegrability.lean:133`、`:173` |
| 实际产品积分与加权界的连接 | `RawNonprincipalMellinBound.lean:53`、`:93` |
| 除数分支及外层 $k$ 求和 | `RawNonprincipalDivisorTotal.lean:205`、`:279` |
| 主字符贡献及原块合并 | `RawPrincipalDyadicBlock.lean`、`RawOriginalDyadicBound.lean` |

未来可对固定 $k$ 使用归一化截面 $F_k(u,v)=W(\varepsilon_HHu,k,Pv)$，在 $h=Dz$ 后取 $U=H/D$。需要把它接入上述有限和和字符分解，并从原 $W$ 的重标导数条件证明截面的统一有限阶界；所有常数必须先于 $k,D,H,K,P$ 等参数选取。现有通用 kernel 和移线工具可以承接此截面，所以没有理由把缺口表述为“必须重建三变量 Mellin 理论”。实际剩余工作是多层对象与估计的泛化，规模超过一个端点别名或文档修正。

本次保留已认证的实际权证明链，在公开范围说明中明确列出这一一般性边界；未新增部分 kernel 模块，未将目标估计列为假设，也未缩小论文引理的陈述。

