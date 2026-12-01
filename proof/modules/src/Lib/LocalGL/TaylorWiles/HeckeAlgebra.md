# 辅助层的 Hecke 代数

### L16 BaseLevel.类型类实例 L16

由基准层数据取开子群 $K$ 和特征标 $\chi$，使 $D.Y$ 中的形式在 $S$ 分量的平移下按该特征标变换。将 $\chi$ 限制到开子群 $K\cap\operatorname{levelOf}(L,\bot)$。其中每个 $k$ 分解为 $S$ 一侧和其共轭闭包之外的分量。对 $D.\mathrm{formsOfLevel}(L)$ 中的形式，后一因子作用平凡，前一因子按 $\chi(k)$ 乘标量。因此所求空间包含于这个开子群按限制特征标变换的空间，后者有限维。 [开层级的形式空间有限维](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FFormRepresentation.lean#l29-spacefinite_formtranslation_levelspace) · [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FHeckeAlgebra.lean&view=source&end=20#L16)

### L22 BaseLevel.类型类实例 L22

对每个特征值系统 $x$，取其同型空间与 $D.\mathrm{formsOfLevel}(L)$ 交中的非零形式 $f_x$。同型空间独立，故这些非零向量在全形式空间中线性无关。层空间经包含映射给出同一族向量，所以它们在层空间中也线性无关。层空间有限维，故系统的指标集有限。 [同型空间的独立性](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean#l107-isotypicisupindep_val) · [层空间有限维](/proof/notes?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FHeckeAlgebra.lean#l16-baselevel%E7%B1%BB%E5%9E%8B%E7%B1%BB%E5%AE%9E%E4%BE%8B-l16) · [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FHeckeAlgebra.lean&view=source&end=24#L22)

### L30 BaseLevel.eventually_isOffLevel

去掉有限多个位，便有 $w,\bar w\notin S$ 且 $w\nmid\ell$。每个系统 $x$ 的同型空间与层空间的交有限维，取有限个生成元。对每个生成元，由同型空间的余有限刻画，除有限多个 $w$ 外它具有要求的球面不变性和特征值。在生成元的公共余有限集上，各局部特征空间为子空间，故条件延及整个交。再对有限多个系统取共同余有限集，得到 IsOffLevel。 [余有限地避开坏位](/proof/notes?file=src%2FLib%2FGaloisRep%2FMain%2FSplitPlaceCount.lean#l16-eventually_notmem_star_notmem) · [同型空间的余有限刻画](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean#l84-isotypicmem_iff_eventually) · [离层条件](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean#l178-baselevelisofflevel) · [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FHeckeAlgebra.lean&view=source&end=34#L30)

### L36 BaseLevel.formsOfLevel_le_levelSpace

设 $f$ 属于给定层空间，且 $k$ 在 $K_f$ 内并在 $L$ 的值域和 $S$ 上平凡。它在各辅助处分量平凡，故属于 `levelOf L ⊥`，层条件给出 $D.\mathrm{repOff}(k)f=f$。它在 $S$ 上也平凡，由 `repOff_eq_of_mem_trivialOn`，该算子就是原平移。故 $f$ 属于所述不变空间。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FHeckeAlgebra.lean&view=source&end=38#L36)

### L42 BaseLevel.diagOp

令 $j$ 为各同型空间的外直和到全形式空间的求和映射。取其线性左逆，再用映射 $(f_x)_x\mapsto\sum_x\iota_\ell^{-1}(t(x))f_x$ 求和，得到复线性自同态。由 `Isotypic.iSupIndep_val`，$j$ 单射，所以这一步可以取左逆。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FHeckeAlgebra.lean&view=source&end=43#L42)

### L46 BaseLevel.diagOp_apply

将 $f\in x$ 看作直和中只有 $x$ 分量非零的向量。求和映射把它送到 $f$。由同型空间的独立性和 `leftInverse_apply_of_inj`，L42 的左逆在 $f$ 上恢复这个单分量向量。因此加权求和等于 $\iota_\ell^{-1}(t(x))f$。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FHeckeAlgebra.lean&view=source&end=48#L46)

### L52 BaseLevel.formsOfLevel_le_of_eigensystem

由层空间的不变性，它在 $L$ 的值域、$S$ 及其共轭之外球面。给定这样的分裂位，局部球面 Hecke 算子与 $S$ 一侧的平移交换，故由 $D.\mathrm{map\_mem\_Y}$ 保持 $D.Y$。它也与辅助层平移交换，因为这些平移在该位的分量属于最大紧子群，而形式在那里球面不变。因此算子保持层空间。 [球面算子与最大紧分量的平移交换](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean#l72-heckesplit_comm_of_atplace_mem)

右平移的酉性及层空间的球面谱分解表明，此空间由在相应分裂位同时球面且为本征向量的非零形式张成。每个这样的生成元落在一个同型空间中，且它本身在层空间，故给出一个 $D.\mathrm{Eigensystem}(L)$ 的见证。假设每个这样的交都包含于 $N$，所以张成空间也包含于 $N$。 [层空间由球面特征形式张成](/proof/notes?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean#l46-le_span_issphericaloff) · [球面特征形式所属的同型空间](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean#l100-exists_isotypic_of_issphericaloff) · [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FHeckeAlgebra.lean&view=source&end=57#L52)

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
