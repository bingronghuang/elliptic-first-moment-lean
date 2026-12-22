# 复现说明

本项目的认证入口是 `EllipticFirstMoment.LogRevision`。它导入无条件对数上下界、相关应用的条件连接和未扭转长均值，不导入 GRH 证明。现存成功记录为 `revision_20261222/verification_runs/revision-main-017/`。

当前稿件补充入口为 `EllipticFirstMoment.RevisionManuscriptAudit`。它保留原主定理，另导入任意整数的实际 Euler 删除模块；新版任意三变量权的额外一般性、GRH 和中央导数 remarks 仍排除。两个入口的范围见 [最新稿件说明](LATEST_MANUSCRIPT.md)。

## 环境和依赖

需要 Linux 或 WSL、Git、Python 3、Bash 和 elan。`lean/lean-toolchain` 固定 Lean 4.36.0；`lean/lakefile.toml` 与 `lean/lake-manifest.json` 固定 mathlib 及其全部依赖。认证配置按原样保留。

首次检出后，从仓库根目录执行：

```bash
cd lean
lake exe cache get
```

Lake 按提交中的依赖锁文件恢复包，mathlib 的 cache 命令获取预编译依赖。这个步骤需要网络。缓存缺失时，依赖可能需要本地编译。已下载的包与构建产物位于 `lean/.lake/`，不属于提交内容。

固定版本如下：

| 项目 | 值 |
|---|---|
| toolchain | `leanprover/lean4:v4.36.0` |
| Lean commit | `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| mathlib commit | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |

## 构建和独立声明检查

在 `lean/` 目录执行明确的模块目标：

```bash
lake build +EllipticFirstMoment.LogRevision
lake env lean ../revision_20261222/verification_runs/revision-main-017/AuditEndpoints.lean
```

第一条命令构建本次认证入口及依赖。第二条命令启动新的 Lean 进程，打印 24 个目标或输入定义、8 个端点的完整类型和 `#print axioms` 结果。旧配置的默认目标仍名为 `EllipticFirstMoment`，所以复现命令始终显式指定 `+EllipticFirstMoment.LogRevision`。

上游输入是最终声明的参数。基础公理只列 `propext`、`Classical.choice`、`Quot.sound`，不表示这些参数已由 Lean 证明。阅读 [输入清单](UPSTREAM.md) 和完整声明可以确定准确的条件范围。

## 核对原始归档

返回仓库根目录执行：

```bash
cd ..
python3 scripts/check_archive.py
```

这个步骤核对原认证文件的哈希、源码扫描及证据日志，不启动编译。017 证书覆盖 629 个文件，包括 619 个 Lean 模块、锁文件、认证脚本、冻结稿与审计入口；整理后的 README、文档和便携脚本另行保存。Git 通过 `.gitattributes` 的 `-text` 设置保留认证文件字节，以免换行转换使原 SHA256 失效。

## 生成一份新的完整记录

完成依赖恢复后，从仓库根目录执行：

```bash
bash scripts/reproduce.sh rerun-001
```

每次使用未占用的新名称。便携脚本从 `lean/` 中的 elan 配置定位固定版本的编译器，设置原审计程序支持的环境变量，再调用保留原样的 `scripts/verify_log_revision.py`。原始脚本中记录的作者机器默认路径由此被覆盖，不要求存在该目录。

完整流程检查冻结稿哈希、编译器版本与 commit、锁定依赖的 HEAD 和已跟踪文件差异、项目导入闭包及禁止构造；随后运行真实构建和独立声明检查，最后再次核对环境及源码。仅全部检查成功才生成新运行目录中的 `certificate.json`。输出位于：

```text
revision_20261222/verification_runs/rerun-001/
```

新记录与 017 原证据分别保存。跨操作系统的编译器可执行文件哈希和路径可以不同；每次运行内部仍要求环境在构建前后保持一致，并检查同一固定 Lean commit。运行失败时保留错误日志，不产生成功证书。

## 复现当前稿件补充

同样先在 `lean/` 中恢复依赖，然后从仓库根目录执行：

```bash
bash scripts/reproduce_latest.sh latest-rerun-001
```

该流程先核对 017 的所有认证文件未被改动，再对补充入口运行构建、完整类型和公理审计。最新 TeX 快照、新脚本、审计配置、旧证书本体及所有旧认证文件均进入前后哈希集合。新记录保存在 `revision_20261222/latest_revision/verification_runs/`，不覆盖 017。

只运行补充目标的编译时，在 `lean/` 中使用：

```bash
lake build +EllipticFirstMoment.RevisionManuscriptAudit
```

`scripts/check_archive.py --certificate <仓库内证书路径>` 可以核对任一成功记录，而不启动编译；追加 `--git-ref HEAD` 会逐个比较 Git 提交中的认证文件字节与证书 SHA256。

## 范围

复现检查的是上述模块的 Lean 证明及显式经典输入下的最终结论。源码与论文的数学对应仍需结合 [证明对应表](../revision_20261222/REVISED_PROOF_MAP_ZH.md) 阅读。GRH remark 排除；BSD/PPVW 连接继续保留外部 Sha 对象和相应条件的识别边界。稿件 PDF 作为阅读副本保存，本流程不编译论文 PDF。
