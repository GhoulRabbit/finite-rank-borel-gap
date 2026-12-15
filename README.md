# The first Borel jump for countable models of finite rank

Zirun Nie · Qiuzhen College, Tsinghua University · 15 December 2026 · Version 1.0

[Paper (PDF)](paper.pdf) · [Paper page](https://ghoulrabbit.github.io/finite-rank-borel-gap/) · [TeX source](paper.tex)

## Can isomorphism of countable models lie strictly between equality of reals and equality of countable sets of reals?

No for countable ω-stable theories of finite U-rank. Each finite tuple may have its own finite bound. Theorem 1.1 excludes the intermediate interval in Su Gao’s Tianyuan Problem 11.1 for this class. It also answers David Marker’s stronger question for the same class. The unrestricted questions remain open.

In T with imaginaries, consider the nonorthogonality classes containing an eventually nonisolated strongly regular type. Suppose each has a least support, a finitely generated algebraically closed set contained in the algebraic closure of any set nonorthogonal to the class. Theorem 1.2 characterizes smoothness. The distinct nonconstant least supports must have rank one, be independent and each support only finitely many classes as their least support. If any test fails, the first Friedman–Stanley jump reduces to isomorphism. Proposition 2.1 proves existence of least supports under a conditional rank maximum. Section 7.2 gives a smooth example without least supports.

## 可数模型的同构能否严格介于实数相等与可数实数集相等之间？

对每个有限元组都有有限 U 秩的可数 ω 稳定完全理论，答案是否定的。同构关系要么光滑，要么至少与可数实数集相等一样难。定理 1.2 在更一般的条件下给出了充要判据。把会改变分类的维数放在各自最小支撑的素模型上计算，靠极小相关组恢复编码时被打乱的行。天元问题集第 11.1 题与 Marker 末问的一般情形仍未解决。

## Relation to earlier work

Marker treated theories with uncountably many types over the empty set. Shelah, Harrington and Makkai used dimension invariants in their proof of Vaught’s conjecture for ω-stable theories. Koerwien studied depth and Borel complexity. Laskowski and Shelah proved Borel completeness for eni-DOP and eni-deep theories. Here a conditional rank maximum produces a least support and a dimension measured from an intrinsic prime base. A relative extension property gives the isomorphism-preserving direction of the coding.

[Su Gao, Problem 11.1](https://arxiv.org/pdf/2608.26628v2#page=13) · [Marker, final question](https://homepages.math.uic.edu/~marker/marker-bci.pdf#page=5) · [Shelah, Harrington and Makkai](https://shelah.logic.at/files/95409/158.pdf) · [Koerwien](https://doi.org/10.1215/00294527-2009-016) · [Laskowski and Shelah](https://doi.org/10.4064/fm229-1-1)

## Verification and scope

The program checks the coding in Section 4 on finite subspace configurations over the field with 101 elements. It classifies 300,176 subsets by rank, finds 234 circuits and recovers 26,432 two-row inputs and 32,768 single-point assignments. A negative control shows how the ungrouped histogram loses information. These are checks on examples. The model-theoretic proofs are in the paper, with no claim of formal verification.

Run `python verify.py` with Python 3.10 or later and the standard library. [Verification code](verify.py) · [Recorded output](verification.txt). To build the paper, run XeLaTeX twice on `paper.tex` with Times New Roman and TeX Gyre Termes Math installed.

Zirun Nie set the research program on open problems in mathematical logic and asked for close comparison with the original questions. Astra, an OpenAI Codex assistant, selected this problem, developed the arguments, checked the proof and the literature, wrote the manuscript and ran the accompanying finite tests. This is a research preprint.

PDF SHA-256 `a69f5a4618b913a0a1c8f7f4c3684a7a2ef18149d746c02aaa5900981a18cce3`.

## Citation

Zirun Nie. The first Borel jump for countable models of finite rank. Preprint, version 1.0, 15 December 2026. https://ghoulrabbit.github.io/finite-rank-borel-gap/
