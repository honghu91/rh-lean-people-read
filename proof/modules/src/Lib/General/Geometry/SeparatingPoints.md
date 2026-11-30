# 稠密复点、一般成员与坐标刻画

### L14 countable_sections

仿射开集 $W$ 的坐标环对 $R$ 是有限型，因仿射开浸入与给定的局部有限型态射之复合仍局部有限型。用 `FiniteType.iff_quotient_mvPolynomial` 表成有限变量多项式环的商。单项式组成可数集，有限支集的系数族也可数（$R$ 可数），故多项式环和其商均可数。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FSeparatingPoints.lean&view=source&end=17#L14)

### L21 exists_countable_residue_point

由 `SpecToEquivOfField`，域值点从其像点 $z$ 的剩余域分解，得到 $\kappa(z)\to K$。取包含像点的仿射开 $W$。L14 给坐标环可数，茎是其局部化，元素由分子与分母表示，故可数。$\kappa(z)$ 是该茎的商，因而可数。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FSeparatingPoints.lean&view=source&end=24#L21)

### L29 exists_generic_member

先给出局部构造。任取开集 $V$ 和 $c\in\overline V\cap U$。在 $\phi(c)$ 周围取仿射开 $W$，用全纯性和局部连通性选 $c$ 的连通开邻域 $N\subset U$，使 $\phi(N)$ 落在 $W$，且每个 $f\in\Gamma(W,\mathcal O)$ 沿 $\phi$ 的取值在 $N$ 全纯。非零值集合 $D_f$ 开，由 `closure_residualEq`，在余稠密集上 $D_f$ 与其闭包的成员条件一致。L14 给这些 $f$ 可数，由 Baire 性可选 $b\in N\cap V$ 同时满足所有条件。若 $f$ 在 $N$ 某处非零，恒等定理使它在 $b$ 的每个邻域某处非零，故 $b\in\overline{D_f}$，继而 $b\in D_f$。因此每个包含 $\phi(e)$ 的基本开集（$e\in N$）也包含 $\phi(b)$，即 $\phi(b)$ 的像点专化到这些 $\phi(e)$ 的像点。

以 $V=U$ 先得到一个 $b\in U$。固定此 $b$，令 $G$ 为满足「在自身某个开邻域上所有像点都是 $\phi(b)$ 的专化」的点集。$G$ 开且与 $U$ 相交。对任意 $c\in\overline G\cap U$，用局部构造并取 $V=G$，得到 $b'\in G$，它的像点专化到 $c$ 附近的像点。$\phi(b)$ 的像点又专化到 $\phi(b')$ 的像点，故由传递性 $c\in G$。连通性给 $U\subseteq G$，即结论。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FSeparatingPoints.lean&view=source&end=48#L29)

### L53 IsDenseFamily.surjective

普遍闭态射的像是闭集。每个稠密族的点由相应 $y_z$ 提升，故在该闭像内。闭像包含稠密集所以是全空间。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FSeparatingPoints.lean&view=source&end=55#L53)

### L61 IsSeparatingFamily.pointFn_ext

由正则性在 $U$ 上把两函数表示为结构层截面 $a,b$。若 $a-b$ 非零，约化性使其非消失基本开集非空，稠密性使某个 $\xi_z$ 落在其中。此处 $a-b$ 的值可逆，可是两函数在 $\xi_z$ 上相等，差值为零，矛盾。由 $a=b$ 得在所有落入 $U$ 的环值点上取值相等。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FSeparatingPoints.lean&view=source&end=66#L61)

### L72 IsSeparatingFamily.hom_ext

因 $G$ 在 $S$ 上分离，$f,g$ 的等化子是 $X$ 的闭子概形。每个 $e_z$ 由给定等式通过等化子，所以 L53 给等化子到 $X$ 满射。约化源上的分离外延引理 `ext_of_isDominant_of_isSeparated` 将等化子上的等式传到整个 $X$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FSeparatingPoints.lean&view=source&end=74#L72)

### L79 IsSeparatingFamily.exists_map_of_coords

用 `exists_hom_projSpace` 将 $W$ 写成超平面束沿 $f:X\to\mathbb P^\iota_S$ 的拉回，用 `exists_isClosedImmersion` 将 $M$ 写成同束沿闭浸入 $j:G\to\mathbb P^\iota_S$ 的拉回。对应复点坐标相同，且基点在 $S$ 上相同，所以 $f(e_z)=j(p_z)$。由复点稠密，$f^{-1}(j(G))$ 稠密。约化性及 `exists_lift_of_dense_preimage` 让 $f$ 经 $j$ 分解为 $d$。消去单态射 $j$ 得 $d(e_z)=p_z$，并由拉回复合得 $d^*M=W$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FSeparatingPoints.lean&view=source&end=87#L79)
