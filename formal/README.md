# Reproduce the partial Lean check

[Verification record](STATUS.md) · [Statement map / 中英附录](BRIDGE.md) · [Axiom log](axioms.txt) · [Hashes](sha256.json)

This directory holds a small Lean 4 library built against Init and Std. It does not require Mathlib, a checkout of the upstream proof, or a GPU. The complete arithmetic instantiation remains open in this project.

## Inspect the snapshot

Run from the repository root with Python 3.10 or later. No external Python packages are required.

```sh
python3 tools/check_snapshot.py
```

This checks the seven source hashes, the verification script, the archived log, the toolchain pin, declaration names and allowed axioms. Matching a manifest packaged with its own files checks internal consistency. It does not authenticate a publisher or compile the proofs.

## Rebuild in Linux

Use a fresh checkout and the [official Lean 4.34.1 distribution](https://github.com/leanprover/lean4/releases/tag/v4.34.1). With the pinned compiler on your PATH, run

```sh
python3 formal/verify_remote.py
python3 tools/check_snapshot.py --compare-rebuild
```

With another Lean version on your PATH, pass `--lean /path/to/lean-4.34.1/bin/lean` to the first command. The included compiler driver checks the version string and builds sequentially with `-j1`. It uses an isolated search path within `formal/.proof-cache/`. Rebuilds write `audit.json` and `axioms.txt` there. The second command compares those outputs to the published snapshot. The byte-level comparison is intended for this pinned release. Use a new checkout for experiments that change source files.

## Interpret the results

The archived log uses Lean's `#print axioms` on public declarations matched by the verification script. The count refers to this source layout. The script is not a general Lean parser. A valid proof of an implication does not construct its assumptions. In particular, see the types of the following declarations.

- [Pivot.exists_translated_system](CurveDraft/Pivot.lean) handles the finite matrix argument.
- [Words.denominator_bound](CurveDraft/Words.lean) uses a list of suitable witnesses.
- [Amplification.separation_of_frames](CurveDraft/Amplification.lean) takes `HasFrames` as a hypothesis.
- [Descent.preserve_independence](CurveDraft/Descent.lean) needs algebraic and simultaneous approximation data.
- [Prefix.mixed_example](CurveDraft/Prefix.lean) takes separation and coding hypotheses.

## 中文速查

在仓库根目录运行第一段命令只会校验已有文件。重新编译需要 Linux 和 Lean 4.34.1，使用第二段命令即可，串行执行。核验脚本没有重建上游证明库。请结合[证明接口与未完成步骤](BRIDGE.md)阅读带前提的定理。
