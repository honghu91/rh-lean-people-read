# 抛物诱导与块平均的 Frobenius 互反

### L15 Hall.simClassOf_out_eq_one_iff

选定代表与原算子由线性同构交织。选定代表是恒等时，原算子也固定所有向量。反过来，恒等映射的任一共轭仍是恒等，得到等价。 [相似类代表与原算子的交织同构](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean#l87-exists_equiv_simclassof_out) · [Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FInductionMean.lean&view=source&end=16#L14)

### L18 Hall.rankInner_eq_classInner_simClassOf

给 $V$ 选基，线性共轭给出 $V$ 的可逆自映射与标准秩 $\dim V$ 的可逆自映射的双射。相似类在这次共轭下不变，所以两个字符内积的平均项逐一对应。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FInductionMean.lean&view=source&end=20#L18)

### L24 Hall.classInner_evalGL

矩阵一般线性群与对应标准向量空间的可逆线性自映射群同构。它把矩阵条目的评价函数送到 L18 的同一相似类取值，故两个均匀平均相等。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FInductionMean.lean&view=source&end=26#L22)

### L31 Hall.rankInner_mul_eq_sum_skew

设底域有限，$\langle-,-\rangle_n$ 为在秩 $n$ 的一般线性群上取均匀平均的内积。将 $\langle A*B,X\rangle_n$ 中的 $(A*B)(g)$ 按 $g$ 的稳定子空间展开。交换有限求和次序，先固定子空间 $U$，再令 $g$ 遍历 $U$ 的稳定子群。按 $i=\dim U$ 分组，同维子空间在一般线性群下成同一轨道。由轨道–稳定子公式，同维子空间数乘以固定 $U$ 的稳定子群阶等于全群阶。因此这一维数组的贡献等于在固定 $U$ 的稳定子群上取均匀平均。 [Lean 源码 · 交换有限和及选定子空间](/?file=src%2FLib%2FLocalGL%2FGreen%2FInductionMean.lean&view=source&end=44#L28)

给 $U$ 选补空间，稳定子群的每个矩阵由三个独立数据唯一确定，即 $U$ 上的可逆限制、商上的可逆映射、从商到 $U$ 的任意非对角块。先对非对角块平均，得到 $X$ 的块平均。再对商的可逆映射作秩 $j=n-i$ 的平均，并乘上 $\overline B$，得到 $\operatorname{skew}_j(B,X)$。最后在 $U$ 的可逆限制上平均并乘上 $\overline A$，得到 $\langle A,\operatorname{skew}_j(B,X)\rangle_i$。对 $i+j=n$ 求和即得 $\langle A*B,X\rangle_n$。 [块平均的相似类公式](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean#l253-hallblockaverage_simclassof) · [Lean 源码 · 块分解与三重平均](/?file=src%2FLib%2FLocalGL%2FGreen%2FInductionMean.lean&view=source&end=58#L43)

[Lean 源码](/?file=src%2FLib%2FLocalGL%2FGreen%2FInductionMean.lean&view=source&end=58#L31)
