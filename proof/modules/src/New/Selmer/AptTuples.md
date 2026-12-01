# 适配标签的群阶、格和投影

### L15 g_pow_sub_one_dvd_chosenGroupOrder

对 $1\le d\le D.rD.t$，规格中的 $M_k=D.\mathrm{chosenGroupOrder}$ 吸收各选定位点的 $\mathrm{GL}_d$ 群阶之积。固定 $g_i$ 上方一个所选位点，它的剩余域大小是 $g_i$。在 $|\mathrm{GL}_d(\mathbb F_{g_i})|=\prod_{j=0}^{d-1}(g_i^d-g_i^j)$ 中取 $j=0$ 因子，得 $g_i^d-1\mid M_k$。 [Lean 源码 · 取有限一般线性群阶的因子](/?file=src%2FNew%2FSelmer%2FAptTuples.lean&view=source&end=20#L14)

### L24 ellVal_le_crudeUnit

整除关系给 $v_\ell(g_i^d-1)\le v_\ell(M_k)$。再加上预算中的非负项 $2^{-\ell}$，得所求界。 [Lean 源码 · 从整除到赋值](/?file=src%2FNew%2FSelmer%2FAptTuples.lean&view=source&end=26#L22) · [群阶整除](#l15-g_pow_sub_one_dvd_chosengrouporder)

### L28 card_le_of_subset_placesAboveG

任一指定素数之上的位点或者被选中，或者其共轭被选中。将全体选定位点及其另一份副本分别映到位点及共轭位点，所得像覆盖 $T$。选定位点有 $2D.f$ 个，故 $|T|\le4D.f$。 [Lean 源码 · 用两份选定位点覆盖](/?file=src%2FNew%2FSelmer%2FAptTuples.lean&view=source&end=31#L28)

### L33 exists_chosen_notMem_placesDividing

两个指定有理素数互异，选其中 $g_i\ne\ell$ 的一个，再取该素数上方由数据给出的选定位点 $w$。其剩余特征为 $g_i$，故不在 $\ell$ 之上，且因分裂而有 $q_w=g_i$。 [Lean 源码 · 选择避开 $\ell$ 的位点](/?file=src%2FNew%2FSelmer%2FAptTuples.lean&view=source&end=36#L33)

### L44 IsLatticeIn.exists_algHom

稳定格条件给换基矩阵 $P$，使各 $u(g)$ 在扩张系数后经同一个共轭变成 $R(g)$。将逐项嵌入 $M_n(O)\to M_n(\overline{\mathbb Q}_\ell)$ 与此共轭复合，得单射的 $O$ 代数映射 $F$，且 $F(u(g))=R(g)$。迹和行列式都与系数嵌入相容，并在共轭下不变，所以 $F$ 保持这两项。 [Lean 源码 · 系数嵌入和共轭](/?file=src%2FNew%2FSelmer%2FAptTuples.lean&view=source&end=48#L41)

### L50 IsLatticeIn.continuous

$O$ 的拓扑由嵌入 $\overline{\mathbb Q}_\ell$ 诱导，矩阵空间也如此。将 $R$ 作固定换基仍连续，而所得正是 $u$ 的逐项嵌入，所以 $u$ 连续。 [Lean 源码 · 在诱导拓扑下检验连续性](/?file=src%2FNew%2FSelmer%2FAptTuples.lean&view=source&end=51#L50)

### L53 IsLatticeIn.eq_one

用上述单射 $F$。若 $R(g)=I$，则 $F(u(g))=I=F(I)$，故 $u(g)=I$。 [Lean 源码 · 将恒等矩阵降到格](/?file=src%2FNew%2FSelmer%2FAptTuples.lean&view=source&end=54#L53) · [单射 $F$ 的构造](#l44-islatticeinexists_alghom)

### L56 IsLatticeIn.trace_eq

取稳定格给出的单射 $F$。因 $F$ 保迹且 $F(u(g))=R(g)$，将 $\operatorname{tr}u(g)$ 嵌入 $\overline{\mathbb Q}_\ell$ 即得 $\operatorname{tr}R(g)$。 [稳定格的矩阵代数嵌入](/proof/notes?file=src%2FNew%2FSelmer%2FAptTuples.lean#l44-islatticeinexists_alghom) · [Lean 源码 · 将迹送到扩张系数域](/?file=src%2FNew%2FSelmer%2FAptTuples.lean&view=source&end=57#L56)

### L64 IsApt.card_le

辅助对适配时 $\#n=\#r+O.\mathrm{rankDiff}\le D.r+D.t$。数据满足 $D.r+1=D.k+D.m$ 和 $D.m\ge1$，所以 $D.r+D.t\le D.k+D.m(D.t+1)=D.n(D.m)$。这给出所需的较宽上界 $2D.n(D.m)$。 [Lean 源码 · 比较秩和秩差](/?file=src%2FNew%2FSelmer%2FAptTuples.lean&view=source&end=65#L64) · [秩的定义](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l116-datan)

### L67 IsApt.isSymmetric_tupleProj

标签张量积是有限群代数中的中心投影。有限群作用酉，中心投影的作用对类和内积自伴，因此 $\operatorname{tupleProj}(O,c)$ 是对称算子。 [Lean 源码 · 将中心投影的自伴性用于标签](/?file=src%2FNew%2FSelmer%2FAptTuples.lean&view=source&end=68#L67) · [有限群投影的伴随公式](/proof/notes?file=src%2FNew%2FSelmer%2FFitTwists.lean#l86-auxpairinnerat_groupalgaction)

### L70 IsApt.tupleProj_eq_self_of_mem_range

群代数作用保乘法，故标签幂等元的像 $e_c$ 满足 $e_c^2=e_c$。每个 $y$ 在其值域中都有 $y=e_cx$，从而 $e_cy=e_c^2x=y$。 [Lean 源码 · 幂等算子固定其值域](/?file=src%2FNew%2FSelmer%2FAptTuples.lean&view=source&end=71#L70)

### L73 IsApt.range_tupleProj_mem_invtSubmodule

在层外位点，球形 Hecke 算子只用该位点的平移。标签群元的提升支撑在选定层位点，因支撑不交，两种平移交换，故 Hecke 算子与标签群作用及其线性组合 $e_c$ 都交换。于是若 $y=e_cx$，则 $H_w(X)y=e_cH_w(X)x$ 仍在投影像内。 [Lean 源码 · 支撑不交和像的不变性](/?file=src%2FNew%2FSelmer%2FAptTuples.lean&view=source&end=77#L73)

### L79 frequently_isSplit_notMem_places

有素数范数的有限位点在余有限滤子中频繁出现。删去辅助对有限多个层位点及其共轭后，仍频繁出现。在本数据的域中，若一个位点被复共轭固定，其范数是平方数，故素数范数保证分裂。这些位点即给所需的无限族。 [Lean 源码 · 对余有限滤子应用素数范数结论](/?file=src%2FNew%2FSelmer%2FAptTuples.lean&view=source&end=81#L79) · [素数范数的频繁性](/proof/notes?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean#l274-frequently_prime_q) · [共轭固定时的平方范数](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FInertResidue.lean#l23-stablyunramexists_sq_eq_q_of_inert "从这组定义或引理的第一条中文小节开始")
