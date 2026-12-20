# Verification record · 2026-12-19

**Partial formalization.** Lean checked the modules listed below. The full number-field statements of the paper still require additional proof development.

| Module | Public theorems | Main focus |
|---|---:|---|
| [Selection](CurveDraft/Selection.lean) | 9 | Subsequence selection, finite exceptional sets |
| [Pivot](CurveDraft/Pivot.lean) | 23 | Translated rows, independence and evaluation |
| [Prefix](CurveDraft/Prefix.lean) | 33 | Hamming distance, finite digit identities, conditional prefix bounds |
| [Words](CurveDraft/Words.lean) | 50 | Periods, shift classes, common denominators |
| [Factors](CurveDraft/Factors.lean) | 6 | Scale selection and degree-list estimates |
| [Amplification](CurveDraft/Amplification.lean) | 7 | Box ratios and conditional separation |
| [Descent](CurveDraft/Descent.lean) | 4 | Approximation and conditional preservation of independence |
| **Total** | **132** | **Seven modules** |

## Recorded build

The final clean run used Lean 4.34.1 on Linux x86-64, commit `5045d0056413266e57c625dcd7c365b10e377c52`, one module at a time. The verification script exited with code 0 and reported no errors or warnings. The [archived log](axioms.txt) lists only `propext`, `Classical.choice` and `Quot.sound` across the 132 declarations. It contains no `sorryAx`. The count excludes seven private helper theorems. It is not an estimate of the percentage of the paper verified.

The [manifest](sha256.json) pins the exact bytes of the seven Lean files, [verification script](verify_remote.py) and public axiom log. The [reproduction guide](README.md) distinguishes file inspection from a fresh Lean build.

## Outstanding proof obligations

1. Construct `HasFrames` using the actual number-field heights, unit elimination, product formula and the external `projective_subspace` theorem.
2. Formalize Mahler orbit and Laurent-jet estimates, supply `Approximable`, and obtain a tensor injection for the actual fields.
3. Build the marked factor graph and paths from an arbitrary word, then connect the finite combinatorial bounds to the complete rational coding table.
4. Supply `Coding` for the real digit expansions and for the explicit example involving the Thue–Morse constant.
5. Formalize the extensions to varying kernels, affine codings and gamma values.

No rebuild of Mathlib or the upstream number-theory development was part of this audit.

## 中文摘要

本次存档记录涵盖七个 Lean 模块中的 132 个公开定理，编译结果为零错误、零警告。公理清单中未检出 `sorryAx`。实际数域上的 `HasFrames`、`Approximable` 和 `Coding` 等输入仍需证明，主文的具体定理 A、B、C 尚未完成端到端形式化。

[中英文证明对照](BRIDGE.md) · [项目首页](../README.zh-CN.md)
