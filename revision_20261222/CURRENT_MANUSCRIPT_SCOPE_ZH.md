# 当前稿件与已认证上下界的对应

本文件是较早 `6da996…` 稿件的历史比较记录。它不适用于后续 `7d7dd8…` 稿件；后者已重排证明并补出独立引理，见 [最新修订审核](manuscript_scope_checks/review-7d7dd876331b-aligned/ASSESSMENT_ZH.md)。以下“当前稿件”均指表中固定的 `6da996…` 快照。

2026-12-22 核对结果：当前主稿的无条件上下界陈述与证明，与 `revision-main-017` 使用的冻结稿相同。当前主稿只改变了本次范围之外的 GRH 文字与证明，以及一处参考文献分页。因此，现有上下界验证适用于当前稿件的相应内容，无须补充 Lean 证明。

这次工作是文本比较和既有认证文件的哈希复核，没有再次运行 Lean，也没有修改主稿、Lean 源码、认证快照、`SOURCE_MANIFEST.json` 或 017 证书。

| 文件 | SHA256 |
|---|---|
| 017 认证 TeX 快照 | `ecf949d30c51925347ea938d716bca12219f2966903be9ffb73713c17d9e362f` |
| 本次读取的当前 TeX | `6da996317c5ce2178efa7ce87474edf5ec95e3ba173dfabe2c48aa8421877950` |
| 同时保存的当前 PDF | `62ce3e2a023a0a278529c4f99a86edf6124677669f8bef98926636f9063cb10e` |

完整差异只有三类：

1. `rem:rh-upper` 中调整 Soundararajan、Chandee、Harper 的引用文字，并删除指向 GRH 证明小节的句子。
2. 删除 `sec:grh-comparison` 的整个 GRH 证明小节。
3. 在 Silverman 书目后添加一个排版注释和 `\pagebreak`。

比较时，从两份文本中移除 `rem:rh-upper`，从冻结稿中移除 `sec:grh-comparison`，从当前稿中移除上述分页注释及指令。仅将 CRLF 换行统一成 LF，不忽略其他空白；其余全文逐字相同。比较后的共同文本 SHA256 为 `601712e03657c00454ba635d67bb5d52f03b8584bd47be5186b53429be8a9f7c`。同时复核了 017 证书记载的全部 629 个文件，无哈希不符项。

实际记录：

- [机器比较结果](manuscript_scope_checks/current-001/result.json)
- [完整文本差异](manuscript_scope_checks/current-001/manuscript.diff)
- [当前 TeX 补充快照](manuscript_scope_checks/current-001/elliptic_curve_first_moment.tex)
- [当前 PDF 补充快照](manuscript_scope_checks/current-001/elliptic_curve_first_moment.pdf)
- [比较脚本](../scripts/check_current_manuscript_scope.py)

PDF 仅作为同时保存的阅读副本；本次没有重新编译 PDF，不将它与 TeX 的对应作为此文本比较的认证结论。Lean 已验证声明与论文数学内容的对应，仍以 [证明对应表](REVISED_PROOF_MAP_ZH.md) 和 [正式结果说明](RESULT_ZH.md) 为准；文本比较本身不代替数学审核。

在本机复现比较时，使用未占用的新 tag：

```powershell
wsl.exe -d AQC-Ubuntu-24.04 -- python3 /mnt/c/Users/Bingrong/Documents/ChatGPT/L-functions/research/elliptic_height_20261217/lean_verification_20261220/scripts/check_current_manuscript_scope.py --tag current-002
```
