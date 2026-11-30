# Hodge 上同调中的点类与切除

### L22 EtaleChart.isCohomEquiv_univPoint

用平展图的通用点取坐标环 $R$ 到平方零扩张 $R\oplus R^e$ 的映射 $\mu$。底代数投影是其左逆，通用点映射逐点双射。若某个 $\mu(f_i)$ 在测试上为单位，其底代数分量也是单位，故 $f$ 的像生成单位理想。生成单位理想的条件也沿底代数投影保持，因此可用单位轨迹的上同调等价引理，将某个分量为单位的子函子包含到较大的轨迹中。通用点的逐点双射性与相对切除给出第二个等价。复合即得图上的相对上同调等价。 [某个分量为单位的轨迹给出的上同调等价](/proof/notes?file=src%2FLib%2FCohomology%2FHodge%2FDepthVanishing.lean#l77-iscohomequiv_someunitlocus) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FPointClass.lean&view=source&end=29#L22)

### L31 EtaleChart.symbolClass_eq_of_cutsOutLocus

对任意理想 $I$ 检验商映射 $R\to R/I$。两族切出同一条件，故各自生成的理想包含于 $I$ 的条件等价，由此两理想相同。取矩阵 $A$ 使 $f_i=\sum_j A_{ij}g_j$。沿上条的通用截面拉回，此拉回在所需次数单射。其第二分量满足 Leibniz 法则，所以 $df-Adg$ 的各坐标都在两族共同生成的理想里，剩余项是 $\sum_j(dA_{ij})g_j$。在拉回上应用 symbolClass_transformation，两个矩阵都取 $A$，比例标量为 $1$。得到两符号类相等，再由拉回单射性传回。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FPointClass.lean&view=source&end=43#L31)

### L48 hodge_excision

考察像开子函子与 $U$ 合成的覆盖条件。域值点若在像内，用这个开像；若不在像内，按假设取一个包含它且包含于 $U$ 的开子函子。由 isLocallyEverything_of_open_cover 得所需的局部覆盖，再由 hasZariskiDescent_hodgeCoeff 得上同调稠密性。最后对逐点单射的态射应用 relFreeAb.excision，逆像相对条件由 $U'=u^{-1}U$ 识别。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FPointClass.lean&view=source&end=52#L48)

### L54 HodgeH.map_comp

HodgeH 的拉回就是 H.map。上同调对第一变量反变，因此 H.map_comp 将沿复合的拉回写成先沿 $\beta$ 再沿 $\alpha$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FPointClass.lean&view=source&end=55#L54)

### L57 HodgeH.map_zero

关于第一变量的拉回同态由 H.mapHom 给出，固定 $\xi$ 后对态射仍加性，所以零态射给出零类。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FPointClass.lean&view=source#L57)

### L61 IsLocalSymbol

要求 $g$ 切出 $y$ 满足 $P$ 的位置，它的补集经 $y$ 落入 $U$，且 $\xi$ 沿 $y$ 的相对拉回等于 $m$ 倍的 $g$ 所给符号类。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FPointClass.lean&view=source&end=62#L61)

### L64 IsLocalSymbol.map

任一后续测试环态射与 $\phi$ 复合，给出原先的切出判据；因为理想由坐标生成，变换后判据正对应 $\phi\circ g$。点态射的复合与换环相容，所以相对包含条件可以拉回。再沿 $\phi$ 拉回假设中的符号等式，用点态射复合及拉回的线性，得到新的局部符号等式。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FPointClass.lean&view=source&end=67#L64)

### L71 IsPointSum

要求每个 $z\in s$ 都在某张 $d$ 维平展图上，并可在图上取切出 $z$ 的函数族 $g$，使相对类在图上是 $n(z)$ 倍的局部符号。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FPointClass.lean&view=source&end=72#L71)

### L76 pointClass

用 epsilon 选一个在 $z$ 处重数为 $1$、支撑在 $z$ 的相对类，然后沿相对商的投影 $\pi$ 拉回到绝对上同调。若选择条件为空，epsilon 按定义给出指定类型中的任意值。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FPointClass.lean&view=source&end=77#L76)

### L79 exists_isOpenSub_le_offPoints

因为 $z\in U(k)$，其在 $K$ 的像属于 $U(K)$。给定点 $x$ 在 $U(K)$ 外，故与该像不同。域值态射在分离函子上保持这种不同（mem_offPoints_iff），所以 $x$ 属于 offPoints $\{z\}$。这个子函子由 isOpenSub_offPoints 开，直接取作 $O$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FPointClass.lean&view=source&end=81#L79)

### L86 EtaleChart.exists_isLocalSymbol

图的像包含 $z$。用 exists_isOpenSub_le_offPoints 给图像外的域值点找所需开邻域，故 hodge_excision 对支撑在 $z$ 的相对上同调是双射。取图上 $g$ 的符号类的原像 $\xi$，其局部等式正是重数 $1$。对单点集合，以同一张图和同一组函数给出 IsPointSum。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FPointClass.lean&view=source&end=89#L86)

### L91 IsPointSum.map_eq_smul_pointClass

由给定的局部符号数据和 exists_isLocalSymbol，先保证重数 $1$ 的相对类存在，再由 epsilon_spec 取得 pointClass 所选相对类 $\xi_0$ 的图数据。在两张图的交上用 exists_locus_eq_inf 取同一张图。沿坐标环的两个态射拉回原局部符号等式（IsLocalSymbol.map）。两组函数都切出同一点，故 symbolClass_eq_of_cutsOutLocus 使它们的符号相等。于是 $\xi$ 与 $n(z)\xi_0$ 在交图的限制相同。该图含 $z$，由 hodge_excision 的单射性推出两个相对类相等。再沿 $\pi$ 作线性拉回得所求。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FPointClass.lean&view=source&end=99#L91)

### L103 IsPointSum.map_eq_sum_pointClass

对有限集归纳。空集的补集为全函子，相对商的映射 $\pi$ 为零。加入 $z\notin s$ 时，令 $V=\mathrm{offPoints}(s)$，则 $U=\mathrm{offPoints}(\{z\})\cap V$。因为 $V$ 含 $z$，切除将支撑在 $z$ 的类双射地限制到 $V$ 上相应的相对上同调。取其中的类 $x$，使它与 $\xi$ 在 $V$ 上限制相同。二者的差限制为零，三重对象 $U\subseteq V\subseteq X$ 的长正合列给出支撑在 $s$ 的类 $y$，使 $\xi$ 是 $x,y$ 的相对像之和。

对任一点 $w$ 取原假设给出的局部图和函数。若另一项的支撑集合不含 $w$，它在这张图的相对限制为零。确实，沿任意到域的取值，若图中点的像来自该支撑集合，它就不同于 $w$ 的像。由分离性，在进一步的域取值后仍不同，故属于图上避开该点的子函子。依局部符号的相对包含条件，这个域值点应落在 $U$ 中，却又属于被 $U$ 排除的支撑，矛盾。因此每次域值取值都避开该支撑，对应的相对自由阿贝尔群映射逐生成元为零。于是 $x$ 在 $z$ 的重数等于原类在 $z$ 的重数，$y$ 在每个 $w\in s$ 的重数等于原类在该点的重数。分别应用单点公式与归纳假设，再沿 $\pi$ 线性相加。 [单点类的重数公式](/proof/notes?file=src%2FLib%2FCohomology%2FHodge%2FPointClass.lean#l91-ispointsummap_eq_smul_pointclass) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FPointClass.lean&view=source&end=121#L103)
