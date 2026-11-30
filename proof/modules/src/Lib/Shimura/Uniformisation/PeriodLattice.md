# 阿代尔框架的整格与周期格

### L20 ker_frameTorsionClass_one

框架为 $1$ 时，$y$ 的有限阿代尔坐标就是其对角像。其挠商类为零恰当每坐标在有限端整，按整数环的刻画恰当每坐标在 $\mathcal O_E$，所以核为 $\mathcal O_E^n$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean&view=source&end=21#L20)

### L23 denseRange_frameCoords

$E^n$ 的对角像在有限阿代尔向量空间稠密，因为每坐标的包含稠密。乘可逆矩阵 $g^{-1}$ 是连续满射，故乘后仍有稠密像。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean&view=source&end=24#L23)

### L26 frameTorsionClass_surjective

给定挠商中的一点，取其阿代尔向量代表。该点在商映射下的原像是一个非空开集，因为整向量子群开。由 L23，此集含有某个框架坐标的像，故该挠点是 `frameTorsionClass` 的值。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean&view=source&end=27#L26)

### L38 toRealVectors_injective

CM 嵌入对每坐标单射，所以逐坐标施嵌入所得实向量映射单射。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean&view=source&end=39#L38)

### L42 toRealVectors_smul

第 $i$ 坐标上，CM 嵌入保持乘法，故 $(cy)_i$ 的像是 $c$ 的像乘 $y_i$ 的像。逐坐标合起来就是等式。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean&view=source&end=43#L42)

### L45 mem_classLattice

格由将满足框架挠类属于 $S$ 的有理向量，经 CM 嵌入和 $Q$ 取像而成。展开这个像的成员条件即得所列存在性。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean&view=source&end=46#L45)

### L48 realVecAction_toRealVectors

CM 嵌入保持矩阵乘向量中的有限和与乘积，故先在有理坐标施 $A$ 后取无穷像，与先取无穷像再施 $A$ 的像相同。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean&view=source&end=49#L48)

### L51 realVecAction_mem_frameLattice

取 $P$ 的有理代表 $y$，其 $g^{-1}y$ 在有限端整。$g'^{-1}Ag$ 的条目全整，因此它把 $g^{-1}y$ 送到整向量，即 $g'^{-1}Ay$ 整。于是 $Ay$ 的实像属于 $g'$ 的框架格。由 L48，该实像是对 $P$ 施给定实向量作用的结果。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean&view=source&end=52#L51)

### L54 realVecAction_apply

在矩阵乘向量的有限和中逐项取第 $v$ 个无穷坐标，使系数取 $\Phi_v$ 像，向量取对应坐标。取坐标与和交换，便得到右端。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean&view=source&end=55#L54)

### L58 denseRange_toRealVectors

$E$ 通过 CM 型的各嵌入在无穷向量空间中稠密。有限或任意指标的逐坐标映射，在乘积拓扑下有稠密像，由每个坐标的稠密性得到。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean&view=source&end=59#L58)

### L61 类型类实例 L61

取 $V$ 中任意紧集 $K$。若 $Q(y_\infty)\in K$ 且 $y$ 属于框架格，则 $y_\infty\in Q^{-1}K$，$y_f\in g\widehat{\mathcal O}_E^n$。两者皆紧，因此 $y$ 的全阿代尔对角像落在固定紧集。由 `isCovolOneLattice_ratVectors` 的有限原像性质，仅有限多个 $y$ 能出现。故该格与每个紧集的交有限，结合局部紧性与子空间拓扑，格为离散空间。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean&view=source&end=66#L61)

### L68 类型类实例 L68

任意有理向量 $y$ 的框架挠类被某个非零自然数 $m$ 杀掉，所以 $mQ(y_\infty)$ 已属于格，因为零类属于 $S$。在实线性张成内可除去 $m$，故 $Q$ 下的全部有理向量像都在张成内。由 L58 及 $Q$ 是同胚，该集合稠密。环境有限维，实子空间闭，因此这个张成是全空间。与已给的离散性一起即为所需整格实例。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean&view=source&end=72#L68)
