# 辅助层的 Hecke 代数

### L16 BaseLevel.类型类实例 L16

由基准层数据选开子群 $K$ 和特征标 $\chi$，使 $D.Y$ 中的形式在 $S$ 分量的平移下具有这个特征标。将 $\chi$ 限制到 $K\cap\operatorname{levelOf}(L,\bot)$。此交是开子群。对交中的 $k$，按 $S$ 一侧与共轭闭包之外分解 $k$。在 $D.\mathrm{formsOfLevel}(L)$ 上，后一因子平移不动形式，前一因子按 $\chi(k)$ 乘标量。因此该空间包含于这个交及其限制特征标的层空间。由 `finite_formTranslation_levelSpace`，后者有限维，其子空间也有限维。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FHeckeAlgebra.lean&view=source&end=20#L16)

### L22 BaseLevel.类型类实例 L22

对每个特征值系统 $x$ 选一个非零形式 $f_x$，同时属于其同型空间和 $D.\mathrm{formsOfLevel}(L)$。`Isotypic.iSupIndep_val` 使这些非零向量在整个形式空间中线性无关。它们在层空间中的像经包含映射就是原向量，因而在层空间中也线性无关。由 L16 的有限维性，指标集有限，由此取其有限类型结构。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FHeckeAlgebra.lean&view=source&end=24#L22)

### L30 BaseLevel.eventually_isOffLevel

由 `eventually_notMem_star_notMem`，除了有限多个 $w$，有 $w,\bar w\notin S$ 且 $w\nmid\ell$。给定系统 $x$，它的同型空间与层空间的交由有限多个向量生成，因为层空间有限维。由 `Isotypic.mem_iff_eventually`，每个生成元的球形性与指定特征值等式在余有限多个 $w$ 成立。取有限个生成元的共同余有限集，利用各局部特征空间是子空间，等式延及整个交。再对 L22 的有限多个系统取共同余有限集，得到 `IsOffLevel`。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FHeckeAlgebra.lean&view=source&end=34#L30)

### L36 BaseLevel.formsOfLevel_le_levelSpace

设 $f$ 属于给定层空间，且 $k$ 在 $K_f$ 内并在 $L$ 的值域和 $S$ 上平凡。它在各辅助处分量平凡，故属于 `levelOf L ⊥`，层条件给出 $D.\mathrm{repOff}(k)f=f$。它在 $S$ 上也平凡，由 `repOff_eq_of_mem_trivialOn`，该算子就是原平移。故 $f$ 属于所述不变空间。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FHeckeAlgebra.lean&view=source&end=38#L36)

### L42 BaseLevel.diagOp

令 $j$ 为各同型空间的外直和到全形式空间的求和映射。取其线性左逆，再用映射 $(f_x)_x\mapsto\sum_x\iota_\ell^{-1}(t(x))f_x$ 求和，得到复线性自同态。由 `Isotypic.iSupIndep_val`，$j$ 单射，所以这一步可以取左逆。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FHeckeAlgebra.lean&view=source&end=43#L42)

### L46 BaseLevel.diagOp_apply

将 $f\in x$ 看作直和中只有 $x$ 分量非零的向量。求和映射把它送到 $f$。由同型空间的独立性和 `leftInverse_apply_of_inj`，L42 的左逆在 $f$ 上恢复这个单分量向量。因此加权求和等于 $\iota_\ell^{-1}(t(x))f$。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FHeckeAlgebra.lean&view=source&end=48#L46)

### L52 BaseLevel.formsOfLevel_le_of_eigensystem

L36 把层空间置于在 $L$ 的值域和 $S$ 外的球形层空间内。给定避开这些处及其共轭的分裂处，局部球形 Hecke 算子与集中在 $S$ 的平移交换，故由 $D.\mathrm{map\_mem\_Y}$ 保持 $D.Y$。它与辅助层的平移在该处的分量也交换，因为形式在那里球形，且层元素的该分量属于最大紧子群。于是这些算子保持原层空间。

应用 `le_span_isSphericalOff`，该空间由同时球形特征形式张成。每个生成元非零，由 `exists_isotypic_of_isSphericalOff` 落在一个同型空间里。它本身也在给定层空间中，因而见证该同型空间是一个 $D.\mathrm{Eigensystem}(L)$。假设将每个这样的交包含于 $N$，所以张成空间也在 $N$ 中。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FHeckeAlgebra.lean&view=source&end=57#L52)

### L59 BaseLevel.formEnd_ext

把两算子的等值子空间 $\ker(a-b)$ 通过包含映射放到全形式空间中。假设说明它含有每个同型空间和层空间的交。由 L52，它含有层空间的全部元素。因此任意层形式上两算子取值相等。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FHeckeAlgebra.lean&view=source&end=61#L59)

### L65 BaseLevel.systemAction

由 L46，对角算子在各同型分量与层空间的交上按复标量作用，因而把该交送回层空间。由 L52 可将算子限制到全层空间。对零、单位、加法、乘法和 $O$ 的结构映射，逐一在同型分量上检验。L46 将这些等式化为各点的标量等式，$\iota_\ell^{-1}$ 保持环运算，且按 `iota_ell_algebraMap` 与 $O$ 的结构映射相容。L59 将等式延及全层空间，从而得到 $O$-代数同态。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FHeckeAlgebra.lean&view=source&end=68#L65)

### L72 BaseLevel.heckeAlgebra

沿 L65 的代数同态取整形式保持子代数的原像。即特征值系统上的函数 $t$ 属于这个 Hecke 代数，当且仅当相应的对角算子把所有整层形式送回整层形式。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FHeckeAlgebra.lean&view=source#L72)

### L76 BaseLevel.heckeAction

先把 Hecke 代数包含进所有系统函数，再施加 L65 的同态。按 L72 的成员条件，像保持整形式，因此可以把余域限制为 $D.\mathrm{integralEnd}(L)$，得到所需的 $O$-代数同态。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FHeckeAlgebra.lean&view=source&end=77#L76)

### L80 BaseLevel.isClosed_heckeAlgebra

把保持整形式的条件对整层形式 $f$、在 $\ell$ 上方整的点 $g$、坐标 $i$ 展开。每一个条件是算子输出在该坐标经 $\iota_\ell$ 后范数至多 $1$。固定 $f,g,i$，L42 的左逆给出一组与 $t$ 无关的有限支撑分量，所以经 $\iota_\ell$ 后的坐标是各 $t(x)$ 的有限线性组合，系数来自这些分量在 $g,i$ 处的值。因此在系统函数的逐点拓扑下，该坐标及其范数连续。每一个范数不等式定义闭集，任意交仍闭。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FHeckeAlgebra.lean&view=source&end=83#L80)
