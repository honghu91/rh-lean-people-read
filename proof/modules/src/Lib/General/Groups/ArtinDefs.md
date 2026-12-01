# 连续特征、拓扑阿贝尔化和 Artin 映射

### L18 QZChar.ofZModCocycle

设 $n\ne0$。将平凡作用下的连续一上闭链 $G\to\mathbb Z/n$ 与整数线性映射 $\bar a\mapsto a/n+\mathbb Z$ 复合。系数作用平凡，上闭链条件就是加法同态条件，复合后得到连续的 $\mathbb Q/\mathbb Z$ 值特征。此构造对上闭链也保加法。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FArtinDefs.lean&view=source&end=19#L18)

### L23 QZChar.类型类实例 L23

核是离散群 $\mathbb Q/\mathbb Z$ 中单点 $\{0\}$ 的原像。由特征连续及单点开，核是开的。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FArtinDefs.lean&view=source#L23)

### L25 QZChar.abelianLift_mk

将 $g$ 投影到拓扑阿贝尔化再施提升。按商提升定义，其在代表元上的值就是 $\chi(g)$ 写成乘法记号。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FArtinDefs.lean&view=source#L25)

### L27 QZChar.continuous_abelianLift

提升与商投影的复合是连续的原特征。由商拓扑的连续性判据 `quotient_lift`，提升连续。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FArtinDefs.lean&view=source#L27)

### L30 QZChar.isOpen_ker

这里的核正是 L23 已由类型类提供开性证据的核，直接取该证据。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FArtinDefs.lean&view=source#L30)

### L32 QZChar.exists_apply_ne_zero_of_notMem_ker

因 $\ker f$ 闭且不含 $\sigma$，取开子群 $V$ 使 $\sigma V$ 与核不交。$f(\sigma)\notin f(V)$，否则由某个 $v\in V$ 得 $f(\sigma v^{-1})=1$，矛盾。故 $f(\sigma)$ 在阿贝尔商 $C/f(V)$ 中非平凡。由 `QZ.eq_zero_of_forall_hom_eq_zero`，取到 $\mathbb Q/\mathbb Z$ 的同态检测该元素。沿 $G\to C\to C/f(V)$ 拉回，所得特征消掉 $\ker f$ 和 $V$，并在 $\sigma$ 非零。核包含开子群，故核开，再由 `Continuous.of_isOpen_ker` 得连续性。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FArtinDefs.lean&view=source&end=38#L32)

### L42 QZChar.类型类实例 L42

紧全不连通拓扑群的开闭邻域在 $1$ 处构成邻域基。每个含 $1$ 的开闭邻域包含一个开子群（`IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one`）。因此每个单位元邻域都包含开子群。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FArtinDefs.lean&view=source&end=43#L42)

### L47 QZChar.mem_of_forall_abelianLift

把 $G$ 投影到 $G^{\mathrm{ab}}/H$，其核是闭子群 $H$ 的原像，故闭。若 $\sigma\notin H$，任取代表元 $g$，则 $g$ 不在此核中，L32 给消掉此核而在 $g$ 非零的特征。其在阿贝尔化上的提升消掉 $H$（取各元素的代表元即可），却在 $\sigma$ 非平凡，与假设矛盾。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FArtinDefs.lean&view=source&end=50#L47)

### L54 QZChar.abelianization_ext

对 $g(g')^{-1}$ 应用 L47，取闭子群为平凡子群。每个提升都把这个商送到单位，因为它在 $g,g'$ 的值相同。于是商在平凡子群中，故 $g=g'$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FArtinDefs.lean&view=source&end=55#L54)

### L60 QZChar.exists_hom_abelianLift_eq

固定 $x$，要求在紧群 $G$ 中同时满足 $\chi(g)=s(x)(\chi)$。每一条件是闭集，故检验有限交非空即可。任取有限多特征，以 $T$ 为它们生成的加法群。每个连续特征的开核因 $G$ 紧而有限指数，相应指数消去该特征，故 $T$ 是有限生成挠阿贝尔群，因而有限。

设 $E$ 是 $T^\vee=\operatorname{Hom}(T,\mathbb Q/\mathbb Z)$ 中由在 $g\in G$ 处求值得到的子群。$T\to E^\vee$ 单射，因为两个特征在所有求值上一样就处处相等。用 `card_hom_QZ` 得 $|T^\vee|=|T|\le |E^\vee|=|E|$，故 $E=T^\vee$。因此 $s(x)|_T$ 可由求值实现，有限交非空。由紧性，对每个 $x$ 选同时实现全部特征的 $g_x$，令 $f(x)$ 为其阿贝尔化的类。由 $s$ 可加，$f(xy)$ 与 $f(x)f(y)$ 具有相同的所有特征值，由 L54 相等。此乘法性也迫使单位映到单位，得到所需同态。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FArtinDefs.lean&view=source&end=69#L60)

### L71 QZChar.continuous_iff_isOpen_ker

将拓扑阿贝尔化通过所有提升嵌入离散群的乘积。映射由 L27 连续，由 L54 单射。定义域紧、目标 Hausdorff，故为闭嵌入。于是 $f$ 连续等价于每个特征分量的复合连续。对离散值同态，连续性给开核，反向用 `Continuous.of_isOpen_ker`。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FArtinDefs.lean&view=source&end=75#L71)

### L79 star_locIdele

将有限 idèle 的共轭展开为其底层有限阿代尔的共轭。由 `star_singleAdele`，非平凡分量从 $v$ 移到 $\bar v$，并施局部共轭 `conjLoc`，其余仍为 $1$。用单位外延性得到 idèle 等式。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FArtinDefs.lean&view=source&end=81#L79)

### L87 algHeckeChars

载集要求有限 idèle 特征的核开，且在每个主 idèle 上的值为 $\prod_\sigma \sigma(x)^{-n_\sigma}$。单位满足两条件。两个这样的特征之商的核包含其开核的交，所以开。在主 idèle 上取值相除，整数指数相减就是无穷型相减。由对单位及除法的封闭性得到子群。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FArtinDefs.lean&view=source&end=90#L87)

### L94 AlgHeckeChar

取 L87 子群的元素类型。元素由有限 idèle 特征、无穷型及满足所列条件的证据组成。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FArtinDefs.lean&view=source#L94)

### L100 artinAt

取所选的 $v$ 上方位点的局部 Artin 同态，值在分解群的拓扑阿贝尔化。分解群的包含将交换子映入全群的交换子。由连续性，交换子子群的闭包也映入相应闭包，故包含诱导两个拓扑阿贝尔化之间的同态。将此同态与局部 Artin 同态复合。 [局部 Artin 同态的定义](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FLocalDefs.lean#l92-localartin) · [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FArtinDefs.lean&view=source&end=103#L100)

### L107 artinMap

用经典选择取得从有限 idèle 群到 $\Gamma^{\mathrm{ab}}$ 的同态。定义的选择条件是，对每个 $\chi,a$，提升特征在 $f(a)$ 的取值等于各局部 Artin 值经该特征求值所得的有限支撑乘积。用加法记号时该乘积写成有限支撑和。所引存在性证明说明这一条件确有同态实现。 [满足局部乘积公式的全局同态存在](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean#l147-abelianlift_artinmap_eq_finprod) · [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FArtinDefs.lean&view=source&end=108#L107)
