# 真概形点函子的开集与有限图册

### L18 isOpenSub_of_landsIn

对固定的 $A$ 与 $x$，$t(x)^{-1}V$ 是 $\operatorname{Spec}A$ 的开集。写其补集为某个理想 $I$ 的零点集。沿 $\operatorname{Spec}\phi$ 拉回时，补集变为由 $\phi(I)$ 生成的理想的零点集。由 $t$ 的自然性，$\phi(x)$ 落入 $U(B)$ 当且仅当这个补集为空，由 `zeroLocus_empty_iff_eq_top`，也就是延拓理想等于 $B$。这正是开子函子的判据。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProperAtlas.lean&view=source&end=21#L18)

### L26 isSepFunctor_algPoints

将两个 $A$ 值点合成到 $W\times_R W$ 的一点。$W$ 在 $\operatorname{Spec}R$ 上真，故其对角态射是闭浸入。由 `isProperOver_pointsToBase` 的等值理想条件，存在理想 $J$，使给定的 $A\to B$ 将两个点变为同一点恰当且仅当它消去 $J$。点函子中的等式与原概形态射的等式等价，故同一个 $J$ 见证分离性。 [真概形点函子的等值理想条件](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FProperSchemes.lean#l36-isproperover_pointstobase) · [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProperAtlas.lean&view=source&end=28#L26)

### L32 hasAtlas_algPoints

设 $W$ 在 $\operatorname{Spec}R$ 上真，且其基变换 $Y=W\times_{\operatorname{Spec}R}\operatorname{Spec}k$ 光滑、相对维数为 $d$。拉回的泛性质使每个 $k$ 代数 $A$ 上的 $W$ 点唯一对应一个 $Y$ 点 $t(x)$，且这个对应对 $A\to B$ 自然。

在 $Y$ 的每个点选相对维数 $d$ 的标准光滑图。该图在某个底仿射开上标准光滑，而该底开到 $\operatorname{Spec}k$ 是 étale，因而把图看成 $k$ 上的仿射图仍标准光滑且相对维数 $d$。由 `exists_etale_mvPolynomial` 取得 $d$ 个 étale 坐标。它的开浸入由某个 $W$ 点表示。开浸入的单性和 $t$ 的自然性使坐标环映射由给出的点唯一确定。又 $t(x)$ 落进这个开集恰好等价于 $t(x)$ 经过该仿射开，故等价于 $x$ 在这张图的像内。由 L18，这给出开图。

$Y$ 由真性及仿射底的准紧性而准紧。用 `finite_cover_nhds` 取这些开集的有限子覆盖。对域值点，其谱只有一个点，故底空间的有限开覆盖已保证整张谱经其中一开集，得到所需有限图册。分离性由 L26。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProperAtlas.lean&view=source&end=53#L32)

### L58 isAffinelyCovered_algPoints

设 $W$ 真，且每个测试环 $\iota(c)$ 满足 `IsComparableRing`。先把 $W$ 基变换到 $k$，所得 $Y$ 仍真。由 `exists_finiteType_atlas`，取一个仿射概形 $\operatorname{Spec}T$ 和到 $Y$ 的态射，使任一这样的测试环上的 $Y$ 点都经它分解。到 $\operatorname{Spec}k$ 的复合给 $T$ 一个 $k$ 代数结构，且该态射给出 $W$ 的一个 $T$ 值点。给定测试 $c$ 上的 $W$ 点，通过拉回把它视为 $Y$ 点。取上述分解，得到保持 $k$ 结构的映射 $T\to\iota(c)$ 并复原该点。这给出逐测试满射。所需分离性由 L26。 [真概形在比较环上的有限型仿射图册](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FProperSchemes.lean#l17-exists_finitetype_atlas) · [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProperAtlas.lean&view=source&end=66#L58)
