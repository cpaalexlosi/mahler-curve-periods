# 形式化附录 | Formalization companion

**核验对象**　中文研究稿《曲线周期与 Mahler 函数值的代数关系》和英文稿 *Curve periods, Mahler values and the complexity of finite prefixes*。本附录说明数学命题与 Lean 接口的对应关系。数域实例仍待构造。

**Scope.** The original paper uses the curve-period Subspace Theorem (ST) as an external input. The Lean library here checks parts of the reduction. An implication with formal hypotheses is a proof of that implication only. In particular, accepting the library does not certify the concrete field statements in the paper.

## 1　项目结构 | Proof map

| 文件 | 论文位置 | Lean 所处理的内容 | 仍需数学实例化的部分 |
| --- | --- | --- | --- |
| Selection | 中文 §§05–06，英文 §2 | 稳定子列、有限例外集、有限根的饱和性推论 | 具体指数商群、数域高度有限性、极大秩消元 |
| Pivot | §§07–08，英文引理 3 | 选主元、保持支撑、平移子矩阵的独立性、乘积求值 | 数域绝对值权重、所有格点的无重复枚举及高度代价 |
| Amplification | §§04–11，英文 §§2–3 | 指数箱体积比、整数预算、有限覆盖排除和有界代价 | 对具体数域构造满足 HasFrames 的数据 |
| Descent | §§10–14，英文定理 1 | 近似误差的有限线性组合、基展开与线性无关保持的条件性归约 | 正则与奇异轨道近似、真实系数域及乘法映射 |
| Factors | §§16–17，英文引理 4 | 望远镜选尺度、入度出度、切片数的算术估计 | 从任意词构造因子图，证明路径类型的边互不重复 |
| Words | §§17–18，英文引理 4 | 周期重叠、见证、轨道分组、分母预算、两个周期尾的整数恒等式 | 从整个因子图取得符合条件的路径和所有起点，构造有理坐标 |
| Prefix | §§19–23，英文定理 2 | 有限词覆盖、最小汉明距离、精确改位、Thue–Morse 截断、常数传递 | 实数取整及高度、将解析近似落实到 Coding 及其样本族 |

各模块中标题相近的定理应按完整类型解读。尤其是 Prefix.theoremB、Prefix.theoremC 和 Prefix.mixed_example 的前提包含 Separation 与 Coding。不能只看名称。有限带标集合使用列表表示，因此无重复性和覆盖性都是显式条件。

## 2　从对数到整数 | Passing from real costs to integer budgets

用 $s>0$ 表示对数尺度。取论文中的数据 $X,Y,U,\gamma$，令
$$
  p_*=-\log\frac{|\gamma\cdot Y|_{v_0}}{\|Y\|_{v_0}},\qquad
  H=\lceil h(X)/s\rceil,\quad U'=\lceil U/s\rceil,\quad
  P=\lfloor\max(0,p_*/s)\rfloor.
$$
取整后的坐标是非负整数。由于 $Y\ne0$ 且 $\gamma$ 在数域上独立，$p_*$ 有限。对固定 $\gamma$，三角不等式还给出 $p_*$ 的一致下界。因此即使 $p_*<0$，用 $P$ 替代 $p_*/s$ 的误差仍一致有界。**不能先假设 $p_*\ge0$。**

With $\epsilon=1/q$ for a positive integer $q$, the paper's separation bound implies
$$
 qP\le q rH+H+U'+K.
$$
The constant $K$ may depend on the fixed coefficient pattern and $q$, never on the scale index. If several finite tables are needed, take their maximum after fixing the base, the window parameter and the edit allowance. The projective bound alone does not control adjoining a coordinate $1$. The polynomial construction in the application uses the uniform affine height bound.

## 3　有限覆盖与平移 | What a frame must realize

对每个候选样本序列先选定它的实际数域见证和有限系数表，再按稿件第 5 至 8 节抽取子列、消元和固定主元。平移后只有在所有坐标和所有新形式均不为零的点上才用实数对数。这可以通过限制环境点集实现。非零性来自基坐标非退化、$D\ne0$ 以及 $\gamma\cdot Y\ne0$。记 $Z$ 为平移后向量，$\mathcal B$ 为含 $S$ 外贡献的对数和，$N$ 为坐标数，$b$ 为替换行数，$r$ 为原始维数。应取
$$
 H_Z=\lceil h(Z)/s\rceil,\qquad
 c_Z=\lceil\mathcal B(Z)/s\rceil=c_Z^+-c_Z^-.
$$
两个非负部分不要分别在每行取整。若 $a c_Z+H_Z<0$，则 $\mathcal B(Z)<-h(Z)/a$。因此在 $N\ge2$ 时，ST 给出覆盖所需的有限例外集。它们是定于原数域上的真子空间与环境点集的交。$N=1$ 时 $\mathcal B$ 为常数，应另用一维直接估计，或调整固定加法预算使归一化代价非负，并用空覆盖。

For an extracted sequence, the estimates needed in the frame hypothesis are
$$
  2qN\le (2qr+1)b,\qquad H_Z\le m(H+U'+1),\qquad
  c_Z^++bP\le c_Z^-+NH+bK_0
$$
for fixed positive $m,b$ and a constant $K_0$. The first is the box ratio. The second uses the height identity from the symmetric exponent box. For the third, at the coordinate frame the contribution is at most $Nh(X)$, since every unit cancels over $S$ and the remaining places contribute the coordinate maximum. A replacement changes the log product by at most $-p_*+O(1)$. The rounding cost and a bounded negative part of $p_*$ are absorbed into $K_0$. The auxiliary box and the extracted subsequence may depend on $q$ but not on the variable point along that subsequence.

这些比较解释了从真实数域实例到抽象框架的证明义务。写出相应的整数不等式，不能代替构造 $Z$、证明数域乘积公式适用、以及调用 ST 的 Lean 证明。

## 4　前缀应用 | Parameter dictionary

| 结论 | 对数单位 $s$ | 接近指数斜率 | 高度斜率 | 坐标数上界 |
| --- | --- | --- | --- | --- |
| 代数扩张的前缀，中文定理 B | $\omega\log b$ | $L$ | 固定整数上界 | $r_0(1+31C)^d$ |
| 纯曲线周期扩张，中文定理 C | $\log b/4$ | $4L$ | $5d$ | $(1+31C)^d$ |
| $x=\sqrt{\pi+\tau}$ | $\log b/2$ | $2L$ | $9$ | $\binom{31C+2}{2}+1$ |

For the last line the affine denominator is at most $Q^2 2^D$, with $Q^4\le b^{5n}$ and $D<2n$. Thus $(Q^2 2^D)^2\le b^{9n}$. The numerical comparison becomes $600C^2\cdot9<2\cdot3000C^2$. This gives the numerical gap once the record construction is provided. The code cannot turn a finite digit check into an assertion about all sufficiently large lengths.

## 5　上游与未完成的桥接 | External input

[OpenAI 的实际 Lean 证明](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L136-L182)中的 projective_subspace 是所需的上游定理。固定 Lean 4.34.1 和 Mathlib 提交 d13f23b723b8a846827a245b89c10fc7d3f11612。[Andrew Sutherland 的核验页面](https://math.mit.edu/~drew/leopoldt/)只涉及上游。本文组件没有把比较挑战中的空白题面当作定理。

The outstanding integration work includes instantiating the archimedean and finite-place weights, realizing the reduction with actual $S$-unit and number-field data, proving the Mahler orbit and Laurent-jet estimates in Mathlib, and supplying the code table from the actual factor graph and real expansions. These tasks require mathematical proof development in addition to machine time.
