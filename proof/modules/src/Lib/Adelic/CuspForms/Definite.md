# 首极小值、高度与快速衰减自守函数

记 $\lambda_1(g)$ 为 $g$ 移动后有理格的首极小值，取长度与 $1$ 的下确界。因此 $0<\lambda_1(g)\le1$，高度为 $\operatorname{ht}(g)=1/\lambda_1(g)$。 [数学证明 · 截断首极小值的定义和正性](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean#l85-firstminimum_pos)

### L13 inf_le_firstMinimum_sum

直和移动后的格等于两边移动格的直和。对任一非零直和格向量，至少有一个分量非零。其欧氏范数不小于该分量的范数，故不小于该分量所处格的首极小值，也不小于两边首极小值的最小值。再将长度与 $1$ 一同取下确界，得到直和首极小值至少为这个最小值。 [Lean 源码 · 将格坐标分成两部分并逐分量比较范数](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDefinite.lean&view=source&end=19#L11)

### L25 Space.one_le_height

$0<\lambda_1(g)\le1$，所以正倒数 $\operatorname{ht}(g)$ 至少为 $1$。 [Lean 源码 · 对截断首极小值取正倒数](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDefinite.lean&view=source&end=25#L25)

### L27 Space.height_pos

由 L25，高度至少为正数 $1$，因此严格正。 [Lean 源码 · 高度的正性](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDefinite.lean&view=source&end=27#L27)

### L32 Space.exists_height_le_mul

设 $K$ 为群中的紧集，且 $u=g^{-1}\gamma k\in K$，其中 $\gamma$ 有理。紧性给出统一的无穷算子范数界 $R$，也让有限矩阵分量的分母可由一个统一正整数 $c$ 清除。对 $k$ 移动格中的有理向量 $v$，取 $c\gamma v$。它在 $g$ 的标准坐标等于 $c\,u$ 作用于 $v$ 在 $k$ 的坐标，因此有限处分量整，无穷长度至多为原长度的 $cR$ 倍。非零向量仍非零。

故 $\lambda_1(g)\le C\lambda_1(k)$，可取 $C=\max(1,cR)$ 以兼顾截断值 $1$。取正倒数得 $\operatorname{ht}(k)\le C\operatorname{ht}(g)$。 [数学证明 · 紧集作用的统一分母与格范数控制](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean#l54-exists_smul_mulvec_mem_latticeball) · [Lean 源码 · 用有理平移和紧集算子界比较两格高度](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDefinite.lean&view=source&end=39#L31)

### L41 Space.exists_mul_height_pow_le

若存在有理 $\gamma$ 使 $\gamma g\in K$，在 L32 中以单位群元作比较基点，得 $\operatorname{ht}(g)\le C_K\operatorname{ht}(1)$。所以固定常数乘 $\operatorname{ht}(g)^B$ 在这些 $g$ 上统一有上界。 [Lean 源码 · 用紧集中的有理代表给高度幂定界](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDefinite.lean&view=source&end=43#L41)

### L45 Space.IsRapid.bounded

快速衰减条件为对每个整数阶 $B\ge0$，$|F(g)|\operatorname{ht}(g)^B$ 都有统一上界。取 $B=0$ 得 $F$ 有界。 [Lean 源码 · 取衰减阶为零](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDefinite.lean&view=source&end=45#L45)

### L47 Space.IsRapid.mul

若 $|M(g)|\le C\operatorname{ht}(g)^A$，则 $|M(g)F(g)|\operatorname{ht}(g)^B\le C |F(g)|\operatorname{ht}(g)^{A+B}$。右侧由 $F$ 的 $A+B$ 阶快速衰减有界，所以 $MF$ 仍快速衰减。 [Lean 源码 · 在原衰减阶中加上适度增长阶](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDefinite.lean&view=source&end=48#L47)

### L50 Space.IsRapid.comp_mul_right

固定右因子 $x$。对紧集 $\{x^{-1}\}$ 应用 L32，得 $\operatorname{ht}(g)\le C_x\operatorname{ht}(gx)$。所以 $|F(gx)|\operatorname{ht}(g)^B$ 由 $C_x^B$ 乘 $F$ 在 $gx$ 的 $B$ 阶有界量控制，右平移仍快速衰减。 [Lean 源码 · 由单点紧集界控制右平移后的高度](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDefinite.lean&view=source&end=52#L50)

### L54 Space.IsRapid.integrable

连续的快速衰减函数有界并可测。自守商测度总质量有限，所以其绝对值积分至多为该质量乘统一上界，因而可积。 [Lean 源码 · 在有限商测度上由有界性得到可积](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDefinite.lean&view=source&end=55#L54)

### L59 Space.rapidFunctions

取连续、左有理不变、在某个有限阿代尔开子群右作用下不变且快速衰减的函数。两个函数的线性组合由其开稳定子的交固定。三角不等式保留每个固定衰减阶的有界性，所以这些函数构成复子空间。有限阿代尔群右平移保持自守性，因为开右稳定子平移后变成其共轭。右平移也保持快速衰减，故此空间是有限阿代尔群右平移表示的子表示。 [右平移保持快速衰减](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FDefinite.lean#l50-spaceisrapidcomp_mul_right) · [Lean 源码 · 验证线性组合和有限右平移封闭性](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDefinite.lean&view=source&end=63#L57)

### L69 Space.isRapid_of_isCocompact

假设 $F$ 连续且左有理不变，有理自守商紧。取一个紧集 $K$ 含每个有理左轨道的一个代表。对任意 $g$，选 $\gamma$ 使 $\gamma g\in K$。则 $|F(g)|=|F(\gamma g)|$ 由紧集上的连续有界性控制，而 $\operatorname{ht}(g)^B$ 由 L41 控制。对任意 $B$ 合并两界，即得快速衰减。 [Lean 源码 · 将取值移到紧代表集，再控制原高度](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDefinite.lean&view=source&end=72#L69)

### L74 Space.IsAutomorphic.mem_rapidFunctions

当签名全一致，Hermitian 型定号，其有理自守商紧。自守函数已连续且左有理不变，故 L69 给出快速衰减。连同原来的自守性，函数属于 L59 的快速衰减空间。 [数学证明 · 定号酉群的有理商紧性](/proof/notes?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean#l156-spaceexists_iscompact_of_definite) · [Lean 源码 · 由定号酉群的紧商给自守函数加上快速衰减](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDefinite.lean&view=source&end=76#L74)
