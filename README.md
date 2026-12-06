# The cost of hidden cycles in infinite Eulerian paths

Zirun Nie · Qiuzhen College, Tsinghua University · 6 December 2026 · Version 1.0

[Paper (PDF)](paper.pdf) · [Paper page](https://ghoulrabbit.github.io/eulerian-cycle-rank/) · [TeX source](paper.tex)

## Can a computer find an Eulerian path in an infinite graph when the number of independent cycles is finite?

For a locally finite graph presented by adjacency, with the existence of a suitable trail promised, an exact finite cycle rank makes a one-way trail with a given start, or a two-way trail, computable. An upper bound k costs k parallel instances of the limited principle of omniscience. A finite rank with no numerical bound costs closed choice on the natural numbers. Omitting the start of a one-way trail already costs closed choice on a ray.

Manlio Valenti studied the unrestricted locally finite problem after work of Bean, Gasarch and Hirst. This paper formulates the finite-cycle-rank refinement and classifies the effects of a supplied rank, a rank bound and a missing start. [Valenti, Well begun is half done](https://arxiv.org/abs/2611.00818) · [Gasarch and Hirst, Reverse mathematics and recursive graph theory](https://doi.org/10.1002/malq.19980440405).

## 无限图的欧拉道路能计算出来吗？知道独立环的个数，和只知道有有限多个环，有什么区别？

欧拉道路（欧拉迹）恰好经过每条边一次。在邻接关系给定的局部有限图上，若已知独立有限环的确切数目，给定起点的单向道路或双向道路都可计算。若只知环数至多为 k，恰需 k 个并行的二元判定，分别判断一个无限比特流是否曾出现 1。若只知环数有限，则达到自然数闭选择的难度。单向道路未给起点时，一条射线已经能达到这一难度。

## Verification

Python 3, standard library. The script checks 1,020 finite tours and 132 nested-change cores. Run `python verify.py`. [Script](verify.py) · [Recorded output](verification.txt). Version 1.0 contains the mathematical proofs and finite checks. Lean formalization and external peer review are pending.

PDF SHA-256 `2522528e992d07f47cbc2a68b292e7402b604f5031ca91e9a202dfeecad8484a`.

## Citation

Zirun Nie. The cost of hidden cycles in infinite Eulerian paths. Preprint, version 1.0, 6 December 2026. https://ghoulrabbit.github.io/eulerian-cycle-rank/
