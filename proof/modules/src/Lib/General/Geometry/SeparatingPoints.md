# 稠密复点、一般成员与坐标刻画

### L14 countable_sections

仿射开集 $W$ 的坐标环对 $R$ 是有限型，因仿射开浸入与给定的局部有限型态射之复合仍局部有限型。用 `FiniteType.iff_quotient_mvPolynomial` 表成有限变量多项式环的商。单项式组成可数集，有限支集的系数族也可数（$R$ 可数），故多项式环和其商均可数。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FSeparatingPoints.lean&view=source&end=17#L14)

### L21 exists_countable_residue_point

由 `SpecToEquivOfField`，域值点经过其像点 $z$ 的剩余域分解，给出 $\kappa(z)\to K$。取包含像点的仿射开 $W$，其坐标环可数。茎是坐标环的局部化，元素由分子和分母表示，所以可数。$\kappa(z)$ 是该茎的商，因而可数。 [仿射开集的截面环可数](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FSeparatingPoints.lean#l14-countable_sections) · [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FSeparatingPoints.lean&view=source&end=24#L21)

### L29 exists_generic_member

设复点族在非空连通开集 $U$ 上全纯。任取开集 $V$ 和 $c\in\overline V\cap U$。在 $\phi(c)$ 周围取仿射开 $W$，选 $c$ 的连通开邻域 $N\subset U$，使 $\phi(N)$ 落在 $W$，且每个 $f\in\Gamma(W,\mathcal O)$ 沿 $\phi$ 的取值在 $N$ 全纯。每个非零值集合 $D_f$ 开，其闭包与自身之差是无处稠密集。仿射截面环可数，由 Baire 性可取 $b\in N\cap V$ 同时避开这些差集。若 $f$ 在 $N$ 某处取值非零，恒等定理使其在 $b$ 的任意邻域某处非零。于是 $b\in\overline{D_f}$，进而 $b\in D_f$。所以每个包含 $\phi(e)$ 的基本开集（$e\in N$）也包含 $\phi(b)$，即 $\phi(b)$ 的像点专化到各 $\phi(e)$ 的像点。 [仿射开集的截面环可数](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FSeparatingPoints.lean#l14-countable_sections)

以 $V=U$ 用局部构造取 $b\in U$。固定此点，令 $G\subseteq U$ 为满足「在某个开邻域上所有像点都是 $\phi(b)$ 的专化」的参数集。它非空且开。对任意 $c\in\overline G\cap U$，用局部构造并取 $V=G$，得 $b'\in G$，其像点专化到 $c$ 附近的像点。$\phi(b)$ 的像点专化到 $\phi(b')$ 的像点，由传递性得 $c\in G$。所以 $G$ 在 $U$ 中也闭，连通性给 $G=U$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FSeparatingPoints.lean&view=source&end=48#L29)

### L53 IsDenseFamily.surjective

普遍闭态射的像是闭集。每个稠密族的点由相应 $y_z$ 提升，故在该闭像内。闭像包含稠密集所以是全空间。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FSeparatingPoints.lean&view=source&end=55#L53)

### L61 IsSeparatingFamily.pointFn_ext

由正则性在 $U$ 上把两函数表示为结构层截面 $a,b$。若 $a-b$ 非零，约化性使其非消失基本开集非空，稠密性使某个 $\xi_z$ 落在其中。此处 $a-b$ 的值可逆，可是两函数在 $\xi_z$ 上相等，差值为零，矛盾。由 $a=b$ 得在所有落入 $U$ 的环值点上取值相等。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FSeparatingPoints.lean&view=source&end=66#L61)

### L72 IsSeparatingFamily.hom_ext

因 $G$ 在 $S$ 上分离，$f,g$ 的等化子是 $X$ 的闭子概形。每个 $e_z$ 由给定等式经等化子分解，故由稠密族的满射判据，等化子到 $X$ 满射。$X$ 约化，等化子到 $X$ 占优，因而由 `ext_of_isDominant_of_isSeparated`，$f,g$ 在整个 $X$ 上相等。 [普遍闭态射的稠密族满射判据](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FSeparatingPoints.lean#l53-isdensefamilysurjective) · [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FSeparatingPoints.lean&view=source&end=74#L72)

### L79 IsSeparatingFamily.exists_map_of_coords

线性系 $W$ 是标准超平面线性系沿 $f:X\to\mathbb P^\iota_S$ 的拉回，给出射影嵌入的线性系 $M$ 是标准线性系沿闭浸入 $j:G\to\mathbb P^\iota_S$ 的拉回。对应复点的齐次坐标相同，且在 $S$ 上有同一基点，所以 $f(e_z)=j(p_z)$。由复点稠密，$f^{-1}(j(G))$ 稠密。$X$ 约化，故 $f$ 经 $j$ 分解为 $d$。消去单态射 $j$ 得 $d(e_z)=p_z$，由拉回复合得 $d^*M=W$。 [线性系给出到射影空间的态射](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean#l290-linebundleislinearsystemexists_hom_projspace) · [射影嵌入给出闭浸入](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FTensorPowers.lean#l36-linebundleisprojembeddingexists_isclosedimmersion) · [约化源上的稠密逆像与分解](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FReducedClosure.lean#l105-exists_lift_of_dense_preimage) · [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FSeparatingPoints.lean&view=source&end=87#L79)
