# 椭圆曲线第一矩的 Lean 形式化验证

本仓库用于私人保存论文 *Elliptic curve first moment* 的 Lean 源码、经典上游输入说明和可复现核查记录。2026-12-22 的 `revision-main-017` 已通过真实 Lake 构建、完整声明打印、公理检查及构建前后源码哈希核对。

## 已验证的结论

对论文采用的原始、非奇异整系数短模型
$E_{a,b}:y^2=x^3+ax+b$，取高度
$h(E)=\max(4\lvert a\rvert^3,27b^2)$。原始性指不存在素数 $p$ 同时满足 $p^4\mid a$、$p^6\mid b$。令 $\mathcal E(X)$ 为高度不超过 $X$ 的这一模型族，采用中心在 $1/2$ 的解析归一化。形式化结论为

$$
\frac{X^{5/6}}{(\log X)^{101/18+\varepsilon}}
\ll_\varepsilon
\sum_{E\in\mathcal E(X)}L(1/2,E)
\ll X^{5/6}\sqrt{\log X}\log\log X.
$$

下界对每个 $\varepsilon>0$ 成立；正的常数和阈值有完整量词，覆盖每个充分大的实数 $X$。实际中央值、局部系数、长均值、协方差、导子尾、对偶项、扭转重数及原始模型转移都已连接到最终声明：

```lean
EllipticFirstMoment.actual_first_moment_logarithmic_statement
```

证明保留 **16 项具名经典上游输入**，它们及所列标准适配没有在本项目重证，见 [上游结果与边界](docs/UPSTREAM.md)。最终声明没有将本文首矩、长均值、协方差、导子尾、对偶项估计或转移结论作为额外假设。

**GRH remark 及其无对数上界不在验证范围内。** BSD/PPVW 应用的条件连接已检查，但所供外部 Sha 群尚未在 Lean 中识别为真实椭圆曲线的 Tate–Shafarevich 群；本仓库不将该对象识别列为已完成。

## 核查证据

- [017 证书](revision_20261222/verification_runs/revision-main-017/certificate.json)：构建及独立端点检查均退出 `0`，含认证文件哈希。
- [构建日志](revision_20261222/verification_runs/revision-main-017/build.log)和[完整类型、公理输出](revision_20261222/verification_runs/revision-main-017/endpoints.log)。
- [证明与论文标签对应表](revision_20261222/REVISED_PROOF_MAP_ZH.md)。
- [当前稿件与认证冻结稿的对应](revision_20261222/CURRENT_MANUSCRIPT_SCOPE_ZH.md)：最近仅改变排除范围内的 GRH 内容及一处分页，无条件上下界正文相同。

017 审计扫描了 619 个项目模块，没有发现 `sorry`、`admit`、未证明的数学 `axiom`、`unsafe` 或 `native_decide`。8 个审计端点的基础公理仅为 `propext`、`Classical.choice`、`Quot.sound`。经典上游仍是定理的显式参数，应将公理输出与完整类型一并阅读。

## 版本与复现

| 组件 | 固定版本 |
|---|---|
| Lean | `leanprover/lean4:v4.36.0` |
| Lean commit | `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| mathlib commit | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |

在安装 elan 的 Linux 或 WSL 环境中，从仓库根目录执行：

```bash
cd lean
lake exe cache get
lake build +EllipticFirstMoment.LogRevision
cd ..
python3 scripts/check_archive.py
```

完整审计使用新的运行名称：

```bash
bash scripts/reproduce.sh rerun-001
```

依赖恢复、独立端点检查、生成证书的条件见 [复现说明](docs/REPRODUCING.md)。认证文件按原始字节保存；`.gitattributes` 禁止 Git 自动转换换行符。

仓库中的 `lean/` 是新版入口所需的认证源码闭包，`revision_20261222/` 保存稿件快照和证据，`docs/` 提供整理后的阅读入口。历史证据可能保留原运行机器的路径，它们用于记录当时环境；日常阅读和复现以本 README 及 `docs/` 为准。
