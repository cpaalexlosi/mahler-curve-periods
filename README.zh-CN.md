# 曲线周期与 Mahler 函数值的代数关系

[English](README.md) · [中文论文](papers/mahler-periods.pdf) · [英文论文](papers/mahler-periods-en.pdf) · [Lean 核验范围](formal/STATUS.md)

**研究稿 · 2026 年 12 月 19 日 · 部分 Lean 4 形式化**

假设一组 Mahler 函数值在代数数上没有多项式关系。把 $\pi$ 等曲线周期也放进系数域后，会不会出现新的关系？本文在采用曲线周期子空间定理（ST）的前提下，给出否定答案的候选证明，并研究它对数字展开的影响。

本文尚未经过同行评审，也不主张首证。**Lean 已核验部分引理和带假设的归约，论文的具体数论主定理仍待完整形式化。**

## 研究内容

用 $F$ 表示论文中的曲线周期域，用 $\mathcal M$ 表示在代数数域上加入所有 Mahler 函数在开单位圆盘内代数点处的有限值所生成的域。中文定理 A 主张乘法映射

$$
F\otimes_{\overline{\mathbb Q}}\mathcal M\longrightarrow\mathbb C
$$

是单射。不同的函数可以采用不同的幂次与取值点。论证中一条需要重点审查的估计，只把原始坐标的个数计入高度主项。

例如，令 $t_j$ 是整数 $j$ 的二进制数字和的奇偶性，取

$$
\tau=\sum_{j\geq 0}t_j2^{-j-1},\qquad x=\sqrt{\pi+\tau}.
$$

固定整数进制 $b\geq2$ 和正整数 $C$。若要把 $x$ 小数部分的前 $3000C^2n$ 位改成一个长度相同、至多含 $Cn$ 种长度为 $n$ 的连续数字块的词，文中推导出所需修改的最少位数随 $n$ 趋于无穷。论证未给出有效的起始下标。

## 从哪里开始复核

| 主题 | 中文稿 | 英文稿 |
|---|---|---|
| 两域的线性无交性 | [定理 A](papers/mahler-periods.pdf#page=1) | [Theorem 1](papers/mahler-periods-en.pdf#page=1) |
| 射影高度估计 | [第 2 至 4 页](papers/mahler-periods.pdf#page=2) | [Lemma 3](papers/mahler-periods-en.pdf#page=2) |
| 数字前缀复杂度 | [定理 B、C 的证明](papers/mahler-periods.pdf#page=10) | [Theorem 2 的证明](papers/mahler-periods-en.pdf#page=6) |
| 显式例子 | [第 11 页](papers/mahler-periods.pdf#page=11) | [第 5 节](papers/mahler-periods-en.pdf#page=6) |

[中文 Markdown](papers/mahler-periods.md) 与 [英文 LaTeX](papers/mahler-periods-en.tex) 是同一研究的两种编排。论文写于分模块核验之前。最新进度见[中英对照附录](formal/BRIDGE.md)及[复现说明](formal/README.md)。

## 如何复现

以下命令从仓库根目录执行，只需 Python 3.10 或更新版本。第一条校验已存档文件和公开声明清单，第二条运行有限组合检查。二者都不会启动 Lean。

```sh
python3 tools/check_snapshot.py
python3 tools/checks.py
```

如需重新编译，请在安装了 Lean 4.34.1 的 Linux 环境中运行以下命令。

```sh
python3 formal/verify_remote.py
python3 tools/check_snapshot.py --compare-rebuild
```

现有[公理记录](formal/axioms.txt)覆盖 7 个模块中的 132 个公开定理。数域中的 `HasFrames`、`Approximable`、`Coding` 三类具体输入仍待构造。请勿将这些定理的数量解读为整篇论文的完成比例。

## 来源与研究披露

上游输入是 [OpenAI 的曲线周期子空间定理](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L136-L182)。[Sutherland 的独立核验](https://math.mit.edu/~drew/leopoldt/)仅涉及上游工作。本文采用了 Chen 的因子图与指数箱方法。固定一对进制的自动数域以及 Thue–Morse 常数与 $\pi$ 的代数独立性已有[在先研究](https://zenodo.org/records/25297138)。详见[文献与版本说明](papers/README.md)。

本研究大量使用了 AI 工具进行推导、交叉检查、双语写作、有限检验和 Lean 代码编写。欢迎独立复核平移子式、奇异取值点的 Laurent 展开和周期相位共用分母的论证。反馈时请指出版本、页码或定理名，以及你认为需要核查的步骤。
