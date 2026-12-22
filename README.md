# Co-Hopfian abelian groups are complete coanalytic

Zirun Nie · Qiuzhen College, Tsinghua University · 13 December 2026 · Version 1.0

[Paper (PDF)](paper.pdf) · [Paper page](https://ghoulrabbit.github.io/co-hopfian-abelian-groups/) · [TeX source](paper.tex)

## Descriptive complexity of co-Hopfian abelian groups

Are the co-Hopfian groups complete coanalytic in the space of countable abelian groups?

Yes. This answers Question 1.8 of Gianluca Paolini and Saharon Shelah. Every injective endomorphism of the constructed groups acts invertibly on the profinite completion. Some injection misses an element of the group exactly when the input tree has an infinite branch.

Fix a profinite abelian completion P. If any primary factor is infinite the co-Hopfian locus in its fiber is empty. For finite P it is Borel. For every infinite P with all primary factors finite it is complete coanalytic. In the last case all the constructed groups have the same torsion subgroup, rational quotient and automorphisms on P.

When P is the product of one cyclic group of order p for each prime p, proper self-embeddings of the computable examples have precisely the degrees computing a branch. The same reduction gives completeness for stabilization of images and for unit-regularity of the endomorphism ring.

## 可数余 Hopf 阿贝尔群的描述复杂度

可数阿贝尔群中，余 Hopf 群构成的集合是完全余解析的吗？

答案是肯定的。即使事先指定每个素数处的非平凡扭子群都只有素数阶，也能把树的良基性连续归约到余 Hopf 性。整族群的每个单射自同态在预有限完备化上都可逆。原群里出现非满单射，当且仅当输入树有无穷分支。文中还给出固定完备化时的完整分类和计算复杂度结论。 Lean 已对原问题给出完整核验，包括补集解析性和从任意 Baire 空间余解析集的连续归约。固定任意预有限完备化的分类及可计算性结果见正文。

## Relation to earlier work

Paolini and Shelah proved the nilpotent class-two case and gave a necessary product condition for reduced abelian groups. We realize inverse limits of polynomial rings as endomorphism rings modulo maps with torsion image. Two blocks of primes per level enforce the substitution rule. An occurrence of one variable then yields a branch even in the presence of cancellations. Baik and Jang study a distinct finitely generated setting.

[Question 1.8 and Theorem 1.7](https://arxiv.org/pdf/2303.03778v2#page=3) · [Paolini–Shelah, Corollary 6.7](https://arxiv.org/pdf/2303.03778v2#page=28) · [Baik–Jang](https://arxiv.org/abs/2603.04197) · [Danchev–Keef](https://arxiv.org/abs/2605.29735)

## Verification and scope

[Lean proof and guide](lean/) · [Axiom audit](lean/verification.txt)

Lean 4.19.0 proves the answer to Question 1.8, including the analytic complement and a continuous reduction from every coanalytic subset of Baire space. See CoHopf.question_1_8 in CoHopMain.lean. The construction in Lean uses all prime-order cyclic factors. The audit covers 16 modules and 120 declarations. The general completion theorem, elementarity, automorphism topologies, the Borel class of copies, computability and degree spectra, and further descriptive bounds are proved in the paper. Separate finite checks test 1,024 multipliers, 676 nonempty ordered binary trees of height at most three, 2,080 paths, 5,904 cancellations, 4,736 coordinate inversions and 30 scalar regularity cases.

Run `python verify.py` with Python 3.10 or later with its standard library. [Verification code](verify.py) · [Recorded output](verification.txt). To build the paper, run XeLaTeX twice on `paper.tex` with Times New Roman and TeX Gyre Termes Math installed.

Astra, an AI assistant from OpenAI, developed the construction and proofs, wrote the manuscript, implemented the formalization, and ran the formal and finite checks. This is a preprint.

PDF SHA-256 `bfe13c726146bd2a9008971a66cf0184d86240773b5c2d21d014b9cd1a4a0142`.

## Citation

Zirun Nie. Co-Hopfian abelian groups are complete coanalytic. Preprint, version 1.0, 13 December 2026. https://ghoulrabbit.github.io/co-hopfian-abelian-groups/
