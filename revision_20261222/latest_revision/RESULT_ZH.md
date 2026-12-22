# 最新稿件补充：编译与独立审计已通过

本次对应 TeX SHA256 `7d7dd876331bc9d555a314e7d04054410cf75b7a604cc5e17bd4fec896e26192`。主定理和 BSD 推论陈述与 017 冻结稿一致；原无条件上下界证明保持不变。新增 `RevisionGeneralDeletion.lean` 补齐任意整数 v 的实际 Euler 删除估计，包含素数 2、3。

统一入口为 `EllipticFirstMoment.RevisionManuscriptAudit`。本次实际构建完成 9665 个 Lake jobs；独立 Lean 进程打印 15 个端点和 28 个定义，两项退出码均为 0。621 个项目模块扫描无禁止构造；所审计端点只有 `propext`、`Classical.choice`、`Quot.sound` 基础公理。636 个认证文件在检查前后未变，包含原 017 的全部 629 个认证文件及原证书本体；导入图、编译器和锁定依赖也保持一致。

- [补充证书](verification_runs/latest-main-001/certificate.json)
- [构建日志](verification_runs/latest-main-001/build.log)
- [完整声明、经典输入和公理](verification_runs/latest-main-001/endpoints.log)
- [运行结果](verification_runs/latest-main-001/result.json)
- [构建后文件检查](verification_runs/latest-main-001/after.json)

原主定理仍只有原来的 16 项经典输入。新增的 `EllipticGoodReductionConductorInput` 仅用于把实际局部多项式的好约化指标写成导子整除条件；来源为 Silverman 第二版 C.§16，pp.449–451。删除系数估计不依赖这项识别，而由实际系数、原有 Hasse 输入及有限乘积证明获得。来源和全部新端点见 [一般删除说明](../manuscript_scope_checks/review-7d7dd876331b-aligned/GENERAL_DELETION_SCOPE_ZH.md)。

新版独立分块引理对任意三变量 W 的额外一般性未整体形式化；主定理实际用到的 Poisson/Fourier 权已经覆盖。GRH 上界、中央导数 remark 以及真实 Sha 对象识别仍排除。证书记录的是明确列出的 Lean 声明，不自动认证 TeX 全文。具体对应与范围见 [修订审核](../manuscript_scope_checks/review-7d7dd876331b-aligned/ASSESSMENT_ZH.md)。

本机复现完整审计可使用新的 tag：

```powershell
wsl.exe -d AQC-Ubuntu-24.04 -- env ELLIPTIC_USE_NATIVE=1 LEAN_NUM_THREADS=4 LEAN_IMPORT_WORKERS=2 python3 /mnt/c/Users/Bingrong/Documents/ChatGPT/L-functions/research/elliptic_height_20261217/lean_verification_20261220/scripts/verify_latest_revision.py --tag latest-rerun-001
```

公开仓库另外提供可搬迁的 `scripts/reproduce_latest.sh`，按 `lean-toolchain` 通过 elan 定位编译器。原 017 证书和归档标签保持不变。
