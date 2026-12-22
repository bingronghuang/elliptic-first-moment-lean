# 优化后无条件上下界的 Lean 核查结果

版本提示：本说明记录 `revision-main-017`。后续 TeX `7d7dd8…` 的主定理陈述未变，但正文已重排，新增独立引理的范围须另看 [最新修订审核](manuscript_scope_checks/review-7d7dd876331b-aligned/ASSESSMENT_ZH.md)。下面关于“当前主稿只改变 GRH 和分页”的段落仅对应较早的 `6da996…` 快照。017 证书不覆盖后续新增源文件。

主定理上下界已完成本次范围内的形式化验证：本文的关键估计和推导均由项目定理供应，经典上游保留为明确、有来源的输入。GRH remark 按用户最新要求排除。

对实际原始非奇异整系数短模型高度族，已经验证

\[
\frac{X^{5/6}}{(\log X)^{101/18+\varepsilon}}
\ll_\varepsilon \sum_{E\in\mathcal E(X)} L(1/2,E)
\ll X^{5/6}\sqrt{\log X}\log\log X.
\]

这里每个 ε>0 均有明确量词的正下界常数和阈值；上界亦有正的常数与阈值。结论适用于每个充分大的实数 X。验证的 TeX 快照 SHA256 为 ecf949d30c51925347ea938d716bca12219f2966903be9ffb73713c17d9e362f。本项工作未修改原论文。

当前主稿已在其他工作中删除 GRH 证明，调整相应 remark 的引用文字和一处参考文献分页；它与认证快照并非同一文件。2026-12-22 的逐字比较确认：排除约定不验证的 GRH remark/证明及该分页指令、统一换行符后，其余全文完全相同。因此，无条件上下界的验证范围不变，无须补充 Lean 证明。新旧哈希、完整差异及当前稿件的补充快照见 [当前稿件对应记录](CURRENT_MANUSCRIPT_SCOPE_ZH.md)。原证书和认证快照均保持不变。

## 最终声明和实际证据

最终联合声明为 EllipticFirstMoment.actual_first_moment_logarithmic_statement。它的完整类型只有 16 项具名经典输入，不含本文的首矩、长均值、协方差、导子尾、signed dual、转移或参数选择等额外前提。来源、精确版本和适配见 [经典输入清单](UPSTREAM_REVISED_ZH.md)；各证明步骤见 [对应表](REVISED_PROOF_MAP_ZH.md)。

正式记录为 verification_runs/revision-main-017：

- [certificate.json](verification_runs/revision-main-017/certificate.json)：成功的机器核查记录及完整源码哈希。
- [result.json](verification_runs/revision-main-017/result.json)：构建和独立端点检查退出码均为 0。
- [build.log](verification_runs/revision-main-017/build.log)：真实 Lake 构建日志。
- [endpoints.log](verification_runs/revision-main-017/endpoints.log)：最终类型、经典输入定义及公理打印。
- [after.json](verification_runs/revision-main-017/after.json)：源码前后无变化，导入图无变化。

619 个项目模块的导入闭包已扫描，无 sorry、admit、未证明的 axiom 声明、unsafe 或 native_decide。8 个审计端点的公理均只有 propext、Classical.choice、Quot.sound。显式经典参数不由公理列表消除，须与完整类型一起阅读。

固定版本是 Lean 4.36.0（commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9）、mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842。全部依赖的锁定 commit 和工作区一致性已在构建前后检查。

## 复现和归档

使用固定版本的 Lean/Lake，在 lean 项目目录执行：

```text
lake build +EllipticFirstMoment.LogRevision
```

本机包含完整哈希、类型和环境检查的命令为：

```powershell
wsl.exe -d AQC-Ubuntu-24.04 -- env ELLIPTIC_USE_NATIVE=1 LEAN_NUM_THREADS=4 LEAN_IMPORT_WORKERS=2 python3 /mnt/c/Users/Bingrong/Documents/ChatGPT/L-functions/research/elliptic_height_20261217/lean_verification_20261220/scripts/verify_log_revision.py --tag rerun-001
```

每次使用新的 tag，脚本不覆盖旧记录。数学源码和审计证据已另存为 [源码归档](revision-main-017-verified-sources.zip)，629 个已认证文件在压缩包中重新核对过 SHA256；依赖包本体不打包，以锁定版本恢复。归档 SHA256 为 b40ed886759dd04c534a1c6c0dc68b07488498f3ebadc6443c99e70007cc8d7a。

## 范围边界

本文的精确系数、短矩、长均值、协方差、导子尾、全部实际对偶项、扭转重数、原始转移和最终参数选择都在主定理证明链中，不只是指数算术验证。

GRH remark 不在本次范围。PPVW/BSD 推论的形式化连接也通过，但仍保留原先写明的外部 Sha 群识别及 BSD/PPVW 输入边界；本记录不声称在 Lean 构造并识别了真实椭圆曲线 Sha 群。旧 phase2_007 证书和源码保持不变。
