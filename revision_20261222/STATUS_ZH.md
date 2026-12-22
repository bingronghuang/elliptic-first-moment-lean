# 优化稿无条件主定理：已通过编译和独立证书审计

本页是 017 阶段记录；下面 `6da996…` 的稿件比较已经是历史记录。最新 `7d7dd8…` 修订的主定理陈述未变，正文和新增引理的对应范围见 [最新审核](manuscript_scope_checks/review-7d7dd876331b-aligned/ASSESSMENT_ZH.md)。不得将这里的逐字一致判断推广到后续稿件。

用户最新范围是主定理的无条件对数上下界。GRH remark 及其无对数上界明确排除；其早期笔记和草稿仅保留，不进入本次聚合入口。本项工作未修改主稿。

认证对象是本目录 source_snapshot/elliptic_curve_first_moment.tex，SHA256 为 ecf949d30c51925347ea938d716bca12219f2966903be9ffb73713c17d9e362f。当前主稿的 SHA256 已变为 6da996317c5ce2178efa7ce87474edf5ec95e3ba173dfabe2c48aa8421877950：仅删除 GRH 证明、调整相应 remark 的引用文字和一处分页，无条件上下界陈述与证明未变。逐字范围比较及全部 629 个认证文件的哈希复核已通过，详见 [当前稿件对应记录](CURRENT_MANUSCRIPT_SCOPE_ZH.md)。原证书、清单和冻结快照保持不变，无须重新编译 Lean。

## 实际完成范围

revision-log-014 已成功完成全部 9661 个 Lake jobs，退出码 0，构建前后 changed_sources=[]。完整上界、下界及联合端点分别为 actual_first_moment_logarithmic_upper、actual_first_moment_logarithmic_lower 和 actual_first_moment_logarithmic_statement，给出实际原始非奇异整系数短模型高度族上的

\[
\frac{X^{5/6}}{(\log X)^{101/18+\varepsilon}}
\ll_\varepsilon \sum_{E\in\mathcal E(X)}L(1/2,E)
\ll X^{5/6}\sqrt{\log X}\log\log X.
\]

常数和阈值有明确量词，结论适用于每个充分大的实数 X。最终完整类型仅保留 16 项具名经典输入，没有把本文的长均值、协方差、导子尾、signed dual、转移或参数选择作为假设。来源、所用版本及适配见 UPSTREAM_REVISED_ZH.md。

下界已实际接入真实 raw-model signed dual 的完整分支、精确 AFE、中央大缩放尾、扭转重数、原始转移及最终高度替换。未扭转长均值的平滑、sharp 和正常数端点也通过。主定理端点的公理打印只有 propext、Classical.choice、Quot.sound。经典输入仍是显式参数，未声称在 Lean 重证。

## 独立复现和边界

新版入口为 EllipticFirstMoment.LogRevision，导入主定理审计和未扭转长均值，不导入 GRH 证明。专用脚本是 ../scripts/verify_log_revision.py；独立轮 revision-main-017 已全部成功，构建和端点审计退出码均为 0。verification_runs/revision-main-017/certificate.json 保存 619 个项目模块、全部经典输入定义、最终类型和公理、629 个认证文件的前后哈希、固定工具链和依赖检查。交付和复现说明见 RESULT_ZH.md。

旧根入口、旧 verify 脚本和 phase2_007 证书保持不变。旧证书不覆盖新版结论。

LogConsequences 也已证明强对数结论推出原 epsilon 结论，并接到具名 PPVW/BSD 输入。BSD 应用仍保留外部 Sha 群与真实椭圆 Sha 群的识别边界，不影响此次无条件主定理的完成范围。

## 开发记录

009、010、011、013 的失败日志和无源码变动记录均保留；错误是类型推断、自动展开或局部证明衔接，修复未改变数学陈述。012 独立流程构建失败，未生成证书。

012 的环境预检查耗时异常长且无分步计时，不能唯一归因。后续改用原生 Windows Git，保留全部依赖校验并记录逐步耗时。同一 mathlib 目录的完整差异检查实测约 0.55 秒。

015、016 的数学构建和 fresh Lean 检查均为退出码 0，但一条辅助常数定理的表达式头未完整显示，脚本拒绝发布证书。017 改用 Lean 的裸声明签名打印（保留全部显式和隐式参数），全部检查通过；数学证明未改动。
