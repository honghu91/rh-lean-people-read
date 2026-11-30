# 阿代尔框架的整格与周期格

### L20 ker_frameTorsionClass_one

框架为 $1$ 时，$y$ 的有限阿代尔坐标就是其对角像。其挠商类为零恰当每坐标在有限端整，按整数环的刻画恰当每坐标在 $\mathcal O_E$，所以核为 $\mathcal O_E^n$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean&view=source&end=21#L20)

### L23 denseRange_frameCoords

$E^n$ 在有限阿代尔向量空间的对角像稠密，由每个坐标的稠密性和乘积拓扑得到。乘可逆矩阵 $g^{-1}$ 是连续满射，所以复合仍有稠密像。 [数域在有限阿代尔中的稠密性](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l134-denserange_algebramap_finadele) · [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean&view=source&end=24#L23)

### L26 frameTorsionClass_surjective

给定挠商中的一点，取其阿代尔向量代表。该点在商映射下的原像为非空开集，因为整向量子群开。框架坐标的稠密性使此集含某个框架坐标，所以该点是挠类映射的值。 [框架坐标的稠密性](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean#l23-denserange_framecoords) · [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean&view=source&end=27#L26)

### L38 toRealVectors_injective

CM 嵌入对每坐标单射，所以逐坐标施嵌入所得实向量映射单射。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean&view=source&end=39#L38)

### L42 toRealVectors_smul

第 $i$ 坐标上，CM 嵌入保持乘法，故 $(cy)_i$ 的像是 $c$ 的像乘 $y_i$ 的像。逐坐标合起来就是等式。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean&view=source&end=43#L42)

### L45 mem_classLattice

格由将满足框架挠类属于 $S$ 的有理向量，经 CM 嵌入和 $Q$ 取像而成。展开这个像的成员条件即得所列存在性。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean&view=source&end=46#L45)

### L48 realVecAction_toRealVectors

CM 嵌入保持矩阵乘向量中的有限和与乘积，故先在有理坐标施 $A$ 后取无穷像，与先取无穷像再施 $A$ 的像相同。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean&view=source&end=49#L48)

### L51 realVecAction_mem_frameLattice

取 $P$ 的数域向量代表 $y$，则 $g^{-1}y$ 在有限端整。矩阵 $g'^{-1}Ag$ 每项整，所以将 $g^{-1}y$ 送到整向量 $g'^{-1}Ay$。于是 $Ay$ 的实向量像属于 $g'$ 的框架格。由实向量作用与嵌入相容，这正是对 $P$ 施给定实向量作用的结果。 [实向量作用与嵌入相容](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean#l48-realvecaction_torealvectors) · [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean&view=source&end=52#L51)

### L54 realVecAction_apply

在矩阵乘向量的有限和中逐项取第 $v$ 个无穷坐标，使系数取 $\Phi_v$ 像，向量取对应坐标。取坐标与和交换，便得到右端。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean&view=source&end=55#L54)

### L58 denseRange_toRealVectors

$E$ 经 CM 型嵌入在无穷坐标空间中稠密。逐坐标取积，在乘积拓扑下仍有稠密像。 [无穷位嵌入的稠密性](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FMatrixApprox.lean#l35-denserange_%CF%86) · [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean&view=source&end=59#L58)

### L61 类型类实例 L61

先取 $S=0$。给定 $V$ 中紧集 $K$，若 $Q(y_\infty)\in K$ 且 $y$ 的框架挠类为零，则 $y_\infty\in Q^{-1}K$，$y_f\in g\widehat{\mathcal O}_E^n$。两者均紧，所以 $y$ 的全阿代尔对角像落入固定紧集。全阿代尔有理格的紧集原像有限，故这样的 $y$ 只有有限多个。框架格与每个紧集的交有限，在局部紧环境的子空间拓扑下因而离散。 [全阿代尔中的有理格](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean#l111-iscovolonelattice_ratvectors) · [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean&view=source&end=66#L61)

### L68 类型类实例 L68

现在设任意 $S$ 的类格已知离散。任意数域向量 $y$ 的框架挠类由某个非零自然数 $m$ 消去，故 $mQ(y_\infty)$ 属于类格，因为零类在 $S$ 中。在实线性张成中可除以 $m$，所以张成包含 $Q$ 下所有数域向量的像。由实向量像的稠密性及 $Q$ 为同胚，这些像稠密。环境有限维，实子空间闭，故张成是整个空间。结合所假设的离散性得到整格。 [阿代尔挠类由非零整数消去](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FModuliPoint.lean#l34-exists_nsmul_adelictorsion_eq_zero) · [实向量像的稠密性](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean#l58-denserange_torealvectors) · [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FPeriodLattice.lean&view=source&end=72#L68)
