# 抽象预有限 Galois 群的对应、嵌入与限制

### L13 类型类实例 L13

$\Omega$ 本身代数闭。它在 $\mathbb Q$ 上代数，故由塔式性质，它在特征零域 $K$ 上也代数。结合给定的 $K$ 代数结构得所需代数闭包实例。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source&end=14#L13)

### L17 Ω.fieldEmb

数域有限扩张于 $\mathbb Q$，故可嵌入固定的 $\mathbb Q$ 代数闭包 $\Omega$。从所有这种嵌入中选定一个。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source#L17)

### L25 类型类实例 L25

开子群已自带其底层子群为开的证明，直接把它装入 `Fact` 实例。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source#L25)

### L27 类型类实例 L27

通常的 Galois 群带 Krull 拓扑，具有所需的紧性、完全不连通性和拓扑群结构。由 `stabilizer_isOpen_of_isIntegral`，每个代数元素的稳定子群开，于是得到 `IsProGalois`。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source#L27)

### L29 类型类实例 L29

开子群的每个陪集开，其补集是其余陪集的并，故此子群闭。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source#L29)

### L31 类型类实例 L31

闭子集在紧空间中紧。给 $H$ 子空间拓扑，便得到紧空间实例。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source#L31)

### L39 类型类实例 L39

闭子群 $H$ 作用在 $\Omega$ 上，固定域按定义是 $\Omega^H$，作用仍忠实。$\Omega/\Omega^H$ 继承 Galois 性，而 $H$ 的子空间拓扑保有拓扑群、紧性和完全不连通性。任意元素在 $H$ 中的稳定子群是原稳定子群沿包含的逆像，所以开。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source#L39)

### L43 isLocallyConstant_smul

轨道映射 $g\mapsto gx$ 在点稳定子群的左陪集上恒定。稳定子群开使陪集空间离散，因此该轨道映射局部常值。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source&end=44#L43)

### L47 isClosed_setOf_smul

沿 L43 的轨道映射，任何谓词的逆像都开。将这一事实用于 $P$ 的补谓词，得 $P$ 的逆像闭。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source&end=48#L47)

### L55 continuous_of_equivariant_emb

设 $j:\Omega\hookrightarrow\Omega'$ 为域嵌入，$\varphi:\Gamma'\to\Gamma$ 与作用相容。给 $\Omega$ 离散拓扑。忠实作用将 $\Gamma$ 连续单射到函数空间 $\Omega^\Omega$，坐标为 $g\mapsto gx$，由 L43 连续。源紧、目标 Hausdorff，故为闭嵌入。于是只需验证 $\varphi$ 与各坐标复合连续。对固定 $x$，$g\mapsto g\,j(x)$ 局部常值。由 $j(\varphi(g)x)=g\,j(x)$ 与 $j$ 的单射性，$g\mapsto\varphi(g)x$ 在相同邻域中恒定，故连续。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source&end=59#L55)

### L63 toAlgAut_surjective

作用给 $\Gamma\to\operatorname{Gal}(\Omega/K)$ 的同态。由 L55，它连续，像因紧而闭。其固定域等于 $\Gamma$ 的固定域 $K$。对通常的 Galois 群应用闭子群固定域对应，固定域为 $K$ 的闭子群就是全群，所以同态满射。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source&end=65#L63)

### L67 DiscreteUnits.ofBase_bijective

$K\hookrightarrow\Omega$ 单射，故在单位上亦单射。若 $\Omega^\times$ 的单位被 $\Gamma$ 固定，固定域公理给它来自某个 $x\in K$。因其像非零，$x\ne0$，所以它来自 $K^\times$ 的单位，得到满射。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source&end=69#L67)

### L73 exists_smul_emb_eq

通过 $j$ 将 $\Omega'$ 视为 $K$ 的扩域。$j'$ 与 $j$ 在 $K$ 上相同，所以 $j'$ 对此结构是 $K$ 嵌入。由正规性与 `Normal.algHomEquivAut`，存在 $\Omega/K$ 的自同构 $a$ 使 $j'=j\circ a$。L63 使 $a$ 由 $\Gamma$ 的元素实现。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source&end=77#L73)

### L82 exists_galois_restrict

对每个 $g\in\Gamma'$，$x\mapsto g\,j(x)$ 是一个与 $j$ 在 $K$ 上一致的嵌入。L73 给 $\varphi(g)$，使 $j(\varphi(g)x)=g\,j(x)$。由 $j$ 单射和 $\Gamma$ 作用忠实，该元素唯一。对乘积逐次使用等变式并用唯一性，得 $\varphi(gh)=\varphi(g)\varphi(h)$。L55 给连续性。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source&end=86#L82)

### L94 isClosedEmbedding_galois_restrict

相容性与 L55 给 $\varphi$ 连续，$\Gamma'$ 的作用忠实给 $\varphi$ 单射。由紧性及 Hausdorff 性，它是闭嵌入。其每个像元素固定 $L$。反过来，若 $g\in\Gamma$ 固定 $L$，则 $x\mapsto gx$ 与恒等嵌入在 $L$ 上一致。对 $\Gamma'$ 用 L73，把该嵌入表示为 $\Gamma'$ 一个元素的作用，再由忠实性得到 $g$ 属于 $\varphi$ 的像。于是像为逐点固定 $L$ 的子群。由 L63，沿 $\Gamma$ 到通常 Galois 群的满射拉回该稳定子群，指数保持。通常固定子群的指数等于 $[L:K]$，无限情形采用源码的自然数基数约定。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source&end=101#L94)

### L105 isOpenEmbedding_galois_restrict

由 L94，像闭且指数为 $[L:K]$。因扩张有限，指数有限，像的补集是有限个闭陪集的并，故像开。结合 L94 的拓扑嵌入性质，得到开嵌入。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source&end=107#L105)

### L109 fixedFieldOf_fixingSubgroup

L63 允许把 $\Gamma$ 中逐点固定 $L$ 的条件直接写成通常 Galois 群中逐点固定 $L$ 的条件，故两者固定域相同。由 `fixedField_fixingSubgroup`，这个固定域就是 $L$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source&end=111#L109)

### L115 eq_fixingSubgroup_of_isProGalois

用子群包含 $V\hookrightarrow\Gamma$ 作为 L94 的 $\varphi$。其像是 $V$，原作用和限制作用相容，所以 L94 给所求的固定子群等式与指数等式。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source&end=117#L115)

### L121 fixingSubgroup_fixedFieldOf

由 L39，闭子群 $H$ 是 $\Omega/\Omega^H$ 的抽象 Galois 群。将 L115 用于这一结构，$H$ 恰等于逐点固定 $\Omega^H$ 的子群。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source&end=122#L121)

### L124 finrank_fixedFieldOf

给 $H$ 用 L39 的 Galois 结构，再取 L115 的指数等式，得到 $[\Omega^H:K]=[\Gamma:H]$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source&end=125#L124)

### L127 finiteDimensional_fixedFieldOf

$U$ 开，所以 $\Gamma/U$ 有限且非空，指数为正。由 L124，固定域的有限秩为正，故该扩张有限维。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source&end=128#L127)

### L130 类型类实例 L130

$K$ 在 $\mathbb Q$ 上有限维，L127 给 $U$ 的固定域在 $K$ 上有限维。由维数塔式公式，它在 $\mathbb Q$ 上有限维，是数域。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source#L130)
