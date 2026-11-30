# 代数闭域上的点与群概形的纤维

### L16 exists_point_mem

因 $X$ 在代数闭域 $k$ 上局部有限型，底空间是 Jacobson 空间，所以非空局部闭子集含一个闭点。其剩余域在 $k$ 上有限，由 $k$ 代数闭而等于 $k$。用 `pointOfClosedPoint_comp` 将该点取为 $\operatorname{Spec}k$ 上的截面，其像仍在给定子集中。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FSpecialisation.lean&view=source&end=18#L16)

### L22 exists_point_over

沿给定 $k$ 值点 $t$ 拉回 $f$。由 `range_snd`，$t$ 的闭点像属于 $f$ 的像，使纤维非空。该纤维在 $k$ 上局部有限型，由 L16 在其中取一个 $k$ 值点。沿第一投影送到 $X$，拉回方块的交换性给 $y\gg f=t$。 [非空局部闭子集中的有理点](/proof/notes?file=src%2FLib%2FShimura%2FAbelianScheme%2FSpecialisation.lean#l16-exists_point_mem) · [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FSpecialisation.lean&view=source&end=25#L22)

### L29 IsDenseFamily.of_fibres

光滑态射 $f$ 为开映射，故底空间中密集的 $\eta_i$ 的像的原像在 $A$ 中稠密。取该原像中的 $x$，使 $f(x)$ 是 $\eta_i$ 的像。对 $x$ 的任一开邻域 $U$，$\eta_i$ 的像属于 $U\to S$ 的像。用 L22 在 $U$ 中取位于 $\eta_i$ 上方的复点。将它视为 $A$ 的点，题设说明它是某个 $\xi_z$。故每个这样的 $x$ 都在 $\xi_z$ 的像的闭包中，稠密性随之成立。 [提升到底点上方的纤维](/proof/notes?file=src%2FLib%2FShimura%2FAbelianScheme%2FSpecialisation.lean#l22-exists_point_over) · [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FSpecialisation.lean&view=source&end=33#L29)

### L38 AddObj.of_chart

设 $P$ 为由环同态的性质诱导的态射性质。由 L16，交换群概形的非空开子概形的像含一个 $k$ 值点 $y$。对 $X$ 的每个 $k$ 值点 $z$，考虑沿 $z$ 平移这张开图所得的开子概形。若这些开集的并有非空补集，补集是闭集，由 L16 含一个 $k$ 值点 $x$。但平移 $x-y$ 把 $y$ 送到 $x$，矛盾，故它们覆盖 $X$。每次平移都是 $k$ 上的同构，故平移后开图的结构态射仍满足 $P$。用 `IsZariskiLocalAtSource.of_openCover` 得到 $P(s)$。 [闭子集取代数闭底域上的点](/proof/notes?file=src%2FLib%2FShimura%2FAbelianScheme%2FSpecialisation.lean#l16-exists_point_mem) · [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FSpecialisation.lean&view=source&end=44#L38)

### L49 AddObj.smoothOfRelativeDimension_of_fibres

在 $A$ 的任意点附近，取 `Smooth.exists_isStandardSmooth` 给出的仿射图，取其标准光滑表示的相对维数 $n$。由 $y_i$ 的稠密性，有一个 $y_i$ 落在源图内。该图基变换到 $\eta_i$ 后是整个复纤维的非空开子概形，点 $y_i$ 见证非空。原仿射图在底仿射开上相对维数为 $n$，底仿射开到 $S$ 的开浸入相对维数为零。相对维数 $n$ 的光滑性在这种复合及基变换下保持，所以纤维的这张开图相对维数为 $n$。整个纤维有基变换所得的群结构，由 L38 将该性质传遍纤维。于是题设关于纤维的条件给 $n=g$。每个点附近原先选的标准光滑图因而都给维数 $g$。 [用平移把开图的性质推广到整个群概形](/proof/notes?file=src%2FLib%2FShimura%2FAbelianScheme%2FSpecialisation.lean#l38-addobjof_chart) · [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FSpecialisation.lean&view=source&end=59#L49)

### L65 AllSpecializeTo

对 $S$ 的每个底空间点 $s$，要求存在一个代数闭域 $k$ 和 $k$ 值点 $t$，使 $s$ 特殊化到 $t$ 的闭点像，且 $t$ 满足 $Q$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FSpecialisation.lean&view=source&end=66#L65)

### L68 类型类实例 L68

概形茎的谱到概形的自然态射可经一个包含给定点的仿射开分解。到该仿射开的态射由其坐标环到茎的局部化给出，所以平坦。仿射开的包含是开浸入，也平坦。由平坦态射对复合封闭，得到所需实例。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FSpecialisation.lean&view=source&end=69#L68)

### L71 stalkMap_injective_of_flat

平坦态射在 $y$ 处的茎映射是平坦的局部环同态，故由 `of_flat_of_isLocalHom` 忠实平坦。忠实平坦环同态单射，得到结论。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FSpecialisation.lean&view=source&end=72#L71)
