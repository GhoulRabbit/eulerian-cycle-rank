# The cost of hidden cycles in infinite Eulerian paths

Zirun Nie · Qiuzhen College, Tsinghua University · Version 2 · 2026-12-13 · [Version 1, 2026-12-06](https://github.com/GhoulRabbit/eulerian-cycle-rank/tree/2699c079f7aa88b2310b7d097604c0564ba766c6)

[Paper page](https://ghoulrabbit.github.io/eulerian-cycle-rank/) · [Full text (PDF)](paper.pdf) · [TeX source](paper.tex) · [Lean proofs](lean/) · [Verification record](lean/verification.txt)

## Computational complexity of infinite Eulerian paths

Given an infinite Eulerian graph, how hard is it to find a start, an orientation or the whole path?

For a one-way graph with a list of m ≥ 2 possible starts and cycle rank at most k, the start, orientation and path have the Weihrauch degrees of eventually constant streams with at most k changes on m, 2 and k+1 symbols respectively. With a supplied exact finite rank all three tasks are computable. Individual degree ceilings on the candidates give a finite comparison criterion. The triples (2,4,5) and (3,4,4) give incomparable start problems. The paper also classifies two-way paths, the absence of a candidate list, unspecified finite rank and infinite rank.

[Valenti, Lemmas 4.4 and 4.7 and the orientation problem](https://arxiv.org/abs/2611.00818) · [Carrasco-Vargas, computable Eulerian paths](https://arxiv.org/abs/2305.17998) · [Gasarch and Hirst, reverse mathematics and recursive graph theory](https://doi.org/10.1002/malq.19980440405)

## 无限欧拉路的起点、定向与计算复杂度

只给出无限图的邻接关系，找欧拉路的起点、给边定向、写出完整路径，各需要多少信息？

对局部有限图，设单向欧拉路有 m 个候选起点，m 至少为 2，有限圈空间维数至多为 k。找起点、选取允许欧拉路的定向、输出整条路径的 Weihrauch 度，分别等于在 m、2 和 k+1 个符号中读取至多改变 k 次的序列的最终值。若给出精确的有限维数，三者均可计算。逐点限制候选点度数时，存在有限比较算法。度数上界 (2,4,5) 与 (3,4,4) 给出的起点问题互不可归约。

## Formal verification

Lean checks the trail counts, changes of each estimate for increasing signed certificates, the two-edge extension, the comparison criterion in the finite-prefix model, the bounded-change hierarchy and the two profile obstructions. The paper supplies the graph algorithms, the cycle-space interpretation, the reductions on infinite graphs and the connection to represented spaces.

Lean 4.19.0 rebuilt all 21 modules in an empty object directory. The verification record reports the axiom dependencies of 90 declarations. [Main file](lean/TrailMain.lean) · [Scope and reproduction](lean/README.md)

## Acknowledgment

I proposed pursuing independent research questions and asked for a separate check of the precise scope of each formal statement. Astra, an AI assistant from OpenAI, chose the cycle-rank problem, developed the proofs and constructions, wrote both versions, and produced and tested the Lean files. In revising the paper, Astra used finite searches to find the two incomparable triples and then derived the word obstruction above.

## Citation

Zirun Nie. The cost of hidden cycles in infinite Eulerian paths. Preprint, version 2, 2026-12-13. https://ghoulrabbit.github.io/eulerian-cycle-rank/ [Citation file](CITATION.cff) · [First version](https://github.com/GhoulRabbit/eulerian-cycle-rank/tree/2699c079f7aa88b2310b7d097604c0564ba766c6).
