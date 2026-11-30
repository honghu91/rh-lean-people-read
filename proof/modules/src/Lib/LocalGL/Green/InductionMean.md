# 抛物诱导与块平均的 Frobenius 互反

### L15 Hall.simClassOf_out_eq_one_iff

选定代表和原算子由线性同构交织。在代表上为恒等时，经同构后原算子也固定所有向量。反过来恒等映射的任一共轭仍是恒等，得到等价。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FInductionMean.lean&view=source&end=16#L14)

### L18 Hall.rankInner_eq_classInner_simClassOf

给 $V$ 选基，线性共轭给出 $V$ 的可逆自映射与标准秩 $\dim V$ 的可逆自映射的双射。相似类在这次共轭下不变，所以两个字符内积的平均项逐一对应。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FInductionMean.lean&view=source&end=20#L18)

### L24 Hall.classInner_evalGL

矩阵一般线性群与对应标准向量空间的可逆线性自映射群同构。它把矩阵条目的评价函数送到 L18 的同一相似类取值，故两个均匀平均相等。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FInductionMean.lean&view=source&end=26#L22)

### L31 Hall.rankInner_mul_eq_sum_skew

将 $(A*B)(g)$ 按稳定子空间展开，再与 $X$ 作一般线性群上的内积。先固定子空间 $U$ 求和，$g$ 现在遍历 $U$ 的稳定子群。按 $i=\dim U$ 分组，同维子空间在一般线性群下成一个轨道。由轨道–稳定子公式，同维子空间数乘固定 $U$ 的稳定子群阶等于全群阶。因此这一维数组的贡献等于在固定 $U$ 的稳定子群上取均匀平均。[Lean 源码 · 交换有限和及选定子空间](/?file=src%2FLib%2FLocalGL%2FGreen%2FInductionMean.lean&view=source&end=44#L28)

给 $U$ 选补空间，稳定子群的每个矩阵由三个独立数据唯一确定，包括 $U$ 上的可逆限制、商上的可逆映射、以及从商到 $U$ 的任意非对角块。对非对角块先平均，得到 $X$ 的块平均。再对商的可逆映射作秩 $j=n-i$ 的平均，并乘 $\overline B$，得到 $\operatorname{skew}_j(B,X)$。最后在 $U$ 的可逆限制上平均并乘 $\overline A$，得到 $\langle A,\operatorname{skew}_j(B,X)\rangle_i$。对 $i+j=n$ 求和即为原内积。[Lean 源码 · 块分解与三重平均](/?file=src%2FLib%2FLocalGL%2FGreen%2FInductionMean.lean&view=source&end=58#L43)

[Lean 源码](/?file=src%2FLib%2FLocalGL%2FGreen%2FInductionMean.lean&view=source&end=58#L31)
