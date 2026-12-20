# Release notes

## v0.1.0-pre.1 · Research preview

This snapshot invites independent review of *Curve periods, Mahler values and the complexity of finite prefixes*. The arguments assume the curve-period Subspace Theorem (ST).

- English and Chinese manuscripts dated 19 December 2026, with sources and a guide to the different numbering systems.
- A partial Lean 4.34.1 library, an archived axiom report for 132 public theorems and the original verification script.
- A lightweight integrity check and a single-threaded Linux verification script.
- Finite checks of block compression, translations and Thue–Morse truncations. The truncation test now reports its loop count dynamically. The earlier message said 35 and the actual count is 40. The underlying identities and seven Lean files are unchanged.

**Scope.** The specific number-field and Mahler instances of the main theorems are still open formalization tasks. See [verification status](formal/STATUS.md). This preview has not been peer reviewed.

**中文说明**　这是供独立审阅的研究预览版。论文采用曲线周期子空间定理作为外部输入。已核验 7 个模块的 132 个公开定理，仍需补齐具体数域和 Mahler 函数实例。本版修正了有限测试的计数提示，Thue–Morse 截断共 40 组。
