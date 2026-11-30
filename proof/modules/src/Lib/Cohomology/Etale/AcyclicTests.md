# 相对仿射条件、测试环无环性与滤过余极限

### L19 IsRelAffine

IsRelAffine 是可表函子嵌入下的相对可表性。给目标任意点 $h_A\to Y$，要求拉回的源由某个 $h_B$ 表示。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FAcyclicTests.lean&view=source#L19)

### L21 IsRelAffine.baseChange

基变后的任一点 $h_A\to W$ 可复合到原目标 $Y$。两个拉回由拉回粘合律同构，因此原态射的相对可表性给所需表示（IsRelAffine.of_isPullback）。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FAcyclicTests.lean&view=source&end=22#L21)

### L24 IsRelAffine.comp

先沿到复合目标的点拉回 $p$，得到可表函子，再沿该可表函子给出的点拉回 $v$。第二次仍可表，拉回粘合律将结果识别为沿复合的拉回（IsRelAffine.comp_mem）。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FAcyclicTests.lean&view=source&end=25#L24)

### L27 unitPoints_le_range_reprMap

$R\to B$ 若把 $M$ 中各元素变为单位，局部化的 lift 使它经 $R\to L$ 分解（lift_comp）。因此该点属于 reprMap 的像。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FAcyclicTests.lean&view=source&end=29#L27)

### L31 isRelAffine_of_zero_unit_locus

固定 $y\in Y(R)$，将题设中的 $N$ 生成乘法子幺半群，先局部化得到 $L$，再将 $A$ 的像生成的理想取商得到 $C$。$R\to C$ 杀掉 $A$ 且把 $N$ 送为单位，因此将 $y$ 送进 $U(C)$，给出候选拉回方块。任一相容点的数据给出 $f:R\to B$，使 $f$ 杀掉 $A$ 并将 $N$ 送为单位。局部化性质使它唯一经 $L$ 分解，随后因为杀掉该生成理想而唯一经 $C$ 分解。自然性保证对应的 $U$ 中点是指定点。故方块满足拉回普遍性质。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FAcyclicTests.lean&view=source&end=40#L31)

### L42 isRelAffine_zeroPoints

对点 $y\in X(R')$，沿该点的结构环映射把 $I$ 送到 $R'$，将所得子集作为零化条件，并取空的单位条件。零点子函子的定义正给出该判据。由零化与单位轨迹的相对仿射性，零点子函子的包含相对仿射。 [由零化和单位条件得到相对仿射性](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FAcyclicTests.lean#l31-isrelaffine_of_zero_unit_locus) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FAcyclicTests.lean&view=source&end=43#L42)

### L50 isFilteredColimit_locConstSpec

先证消失检测。给第 $j$ 阶段的局部常值函数 $x$，设其在余锥顶点拉回为零。$x^{-1}(0)$ 是开闭集，可写成一个幂等元 $e$ 的零点集。对顶点的每个素理想，沿谱映射得到的点都落在该零点集，因此 $e$ 的像在所有素理想中，故幂零。它又幂等，所以等于零。由假设 $e$ 在某个后继阶段已等于零，所以上述函数在那里拉回为零。

再证满射。谱上的局部常值函数由开闭集上的常值指示函数生成。给顶点幂等元取一个阶段代表 $d$。关系 $d^2-d=0$ 在顶点成立，故在某个后继阶段已成立。在该阶段由所得幂等元取开闭集指示函数，它拉回为对应的顶点指示函数。于是比较映射满射，每个原像又有阶段代表。连同消失检测即得滤过余极限。 [局部常值函数由开闭集指示函数生成](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FTestRings.lean#l21-locallyconstant_mem_of_indicator) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FAcyclicTests.lean&view=source&end=58#L50)

### L62 locConstClass

零次时把谱上的局部常值函数沿 $q$ 的各个点拉回，得到从测试自由阿贝尔群到局部常值系数的自然同态，再用 mk₀ 取零次上同调类。正次定义为零同态。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FAcyclicTests.lean&view=source&end=64#L62)

### L68 IsAcyclicOver

要求零次的 locConstClass 单射，且所有次数都满射。由于正次的比较映射是零，后者在正次正好说上同调群为零。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FAcyclicTests.lean&view=source&end=69#L68)

### L73 map_locConstClass

在零次，mk₀_comp_mk₀ 把上同调映射化为自然同态的复合。比较自由阿贝尔群各生成元，其值按 $q\circ e$ 与 $q'$ 拉回并由假设相等。正次两边都是零，映射保持零。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FAcyclicTests.lean&view=source&end=76#L73)

### L78 bijective_const_of_isDomain

对两个常值函数在整环谱的泛点取值，得单射。整环谱连通，所以任一局部常值函数等于其在泛点的常值（LocallyConstant.eq_const），得满射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FAcyclicTests.lean&view=source&end=80#L78)

### L82 IsAcyclicOver.isCohomEquiv

在零次，两个整环的谱都由常值函数给出全部局部常值函数（bijective_const_of_isDomain），而 acyc 条件把它们双射地送到零次上同调。常值沿任意环态射仍为同一常值，由 map_locConstClass 比较在这些识别下是恒等，故双射。在正次，两边的 locConstClass 都为零且满射，故两组均为零，比较也双射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FAcyclicTests.lean&view=source&end=87#L82)

### L90 IsTest.filtered_colimit

滤过性保证有限组元素能在一个共同阶段取代表。对首一正次数多项式将有限个系数同时提升，利用该阶段的绝对整闭性给其在余极限中取根。对任意两个元素，也在同一阶段取代表，取得将整除性分成两个方向的幂等元并映到余极限。若某元素在余极限幂零，则其代表的某次幂在某个后继阶段已等于零。该阶段为约化环，故代表本身变成零。三条性质给出测试环。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FAcyclicTests.lean&view=source&end=99#L90)

### L103 IsAcyclicOver.of_bijective

$B$ 是测试环且测试嵌入充分忠实，因此 $h_B$ 的恒等点给出可表对象上的双射比较（isBijective_of_repr）。用 $q$ 的逐点双射将比较预合成到 $T$ 上。由 isBijective_reprBy_iff，零次值经 mk₀_bijective 给出双射，而正次群为零。于是 locConstClass 满足定义中的单射和满射条件。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FAcyclicTests.lean&view=source&end=107#L103)

### L111 onTests

沿测试环到全体交换环的包含作预合成。这在对象和态射上都取原函子的限制。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FAcyclicTests.lean&view=source#L111)

### L115 continuousUpTo_locConstCoeff

由测试环对滤过余极限封闭，所有阶段及余极限均为测试环。对各环对应的可表函子用 L103，取恒等为点态双射。正次上同调都为零，自动满足滤过余极限判据。零次比较双射地识别成谱上的局部常值函数，且 L73 使识别与阶段间的映射相容。环余极限的元素都可在阶段提升，映为零的元素在后继阶段已消失。L50 将这些性质传给局部常值函数，再传回零次上同调。由滤过余极限的双射判据，逐次比较均为双射，故在每一级都连续。 [滤过余极限的逐元素双射判据](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FFilteredColimits.lean#l39-isfilteredcolimit_iff_bijective) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FAcyclicTests.lean&view=source&end=124#L115)
