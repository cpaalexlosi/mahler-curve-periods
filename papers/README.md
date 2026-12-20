# Manuscripts and prior work

[English PDF](mahler-periods-en.pdf) · [LaTeX](mahler-periods-en.tex) · [中文 PDF](mahler-periods.pdf) · [中文 Markdown](mahler-periods.md)

The manuscripts are dated 19 December 2026 and predate the [partial Lean audit](../formal/STATUS.md). Their mathematical content is preserved. The distribution copies of the PDFs omit machine-generated authorship, timestamps and application metadata. The two editions use different numbering and pagination.

Both papers assume the curve-period Subspace Theorem at the pinned [OpenAI revision](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L136-L182). No independent certification of the new number-theoretic conclusions is claimed.

## Reading the literature

- The digit-complexity background includes [Adamczewski and Bugeaud (2007)](https://annals.math.princeton.edu/2007/165-2/p04). The Mahler background includes [Adamczewski and Faverjon (2026)](https://annals.math.princeton.edu/2026/204-2/p01), their [addendum](https://annals.math.princeton.edu/2026/204-2/p02), and their [decomposition of Mahler algebras](https://arxiv.org/abs/2611.12396).
- [Krisman, p. 3](https://hexagonmath.org/pdf/2612.01588v1#page=3) discusses the automatic-number question. [Von Liechtenstein, version 2](https://zenodo.org/records/25297138) addresses individual automatic irrationals and the field for a fixed pair of bases. [Darling, Theorem A](https://hexagonmath.org/pdf/2612.03455v1#page=6) already implies the degree-one case of the Chinese Theorem C.
- [Chen, Lemmas 2.1 and 4.3 and Section 5](https://hexagonmath.org/pdf/2612.03991v1) supplies the factor-graph and exponent-box methods on which this draft builds.
- The references on power orbits include [Salp I, Proposition 7.5](https://doi.org/10.5281/zenodo.25258949) and [Power Orbits II, Section 8](https://doi.org/10.5281/zenodo.25259913). In Chinese §28, “第 12 页” refers to §§24–25 of the **Chinese manuscript**. That passage concerns complex values and the pairs involving the gamma function. It does not establish an E-function analogue.

## Building the English paper

With a standard LaTeX installation containing pdfLaTeX, amsmath, amssymb and url, run the following in this directory.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error mahler-periods-en.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error mahler-periods-en.tex
```

Build in a separate copy to preserve the distributed PDF. PDF metadata and exact layout can depend on the TeX distribution. The Chinese text can be read directly in Markdown or in the typeset PDF. The seven Lean files and the [verification script](../formal/verify_remote.py) have their own snapshot hashes.

[Back to the project](../README.md) · [中文说明](../README.zh-CN.md)
