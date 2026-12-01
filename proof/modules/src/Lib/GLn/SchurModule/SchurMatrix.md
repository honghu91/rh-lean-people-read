# Schur 标准基、矩形作用与 Weyl 特征公式

对每个位点 $\tau$，$\kappa_\tau(h)$ 指定填表中高度为 $h$ 的列数。每个填表给出一个子式乘积。取标准填表的乘积作为多位点基，矩阵 $Z$ 对行变量的代换可在该基中展开。所得系数定义为 Schur 矩阵。矩形代换时，源秩处的整块行列式也进入展开。

单个位点选定的基来自首指数归纳，换系数环时使用同一批填表。 [通用子式基的逐行构造](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FMinorBasis.lean#l20-polyrepexists_minorproduct_basis)

## 标准基和带行列式因子的展开

### L25 prod_tableauPoly_mem_nabla

将各位点的填表合并为一族按位点着色的列。各填表多项式的乘积就是这族列的子式乘积。其列权在给定颜色和高度坐标 $p$ 上计入该颜色中高度严格大于 $p$ 的列，恰为图形权。由子式乘积的半不变性，整个乘积属于图形权的半不变模。 [子式乘积的半不变性](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean#l81-polyrepminorproduct_mem_nabla) · [Lean 源码 · 将各位点的填表乘积识别为带图形权的子式乘积](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=27#L24)

### L29 isStdTableauSet_epsilon

对一个位点的全部列应用通用子式乘积基定理，取它给出的有限填表族。在线性无关的整数系数情形，两份族成员若对应同一填表就会给同一个基元，所以可以用填表本身标号。该定理对任意交换环给出线性无关性和张成性，并且对单个位点给出权单项式和的交替式恒等式。因此存在满足标准填表条件的有限集合，源码的选择取的正是这样一个集合。 [Lean 源码 · 从通用子式乘积基取得所选标准填表](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=36#L29) · [通用子式乘积基定理](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FMinorBasis.lean#l20-polyrepexists_minorproduct_basis)

### L42 linearIndependent_nablaBasis

对位点数归纳。无位点时只有基元 $1$。否则取一个位点 $\tau$，把其余位点的变量放进系数环的一侧，按 $\tau$ 的标准填表对线性关系分组。由于单个位点的标准填表多项式在任意交换系数环上独立，每组所带的其余位点多项式之和都为零。归纳假设使每组中的原系数全为零，故多位点乘积独立。 [Lean 源码 · 将变量按一个位点和其余位点拆分后归纳](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=48#L38)

### L50 isRegular_detPow

用变量代换 $X\mapsto P-X$，其中 $P$ 是按固定编号取出的置换阵。这一代换是对合，故单射。再嵌入形式幂级数环，每个位点的整块行列式在该代换后常数项为单位。因此各行列式幂的乘积在幂级数环中可逆，乘法是单射。沿单射将这一性质拉回，得到原行列式幂乘积的正则性。 [Lean 源码 · 移到置换阵后利用幂级数的常数项](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=53#L50)

### L56 PolyRep.rowSubst_minor

取高度等于源秩的一列子式，行指标由 $I$ 提供。代换后该方阵是 $Z$ 的 $I$ 行方块乘以源变量的整块方阵。取行列式即将它写成前一块的行列式乘以源变量的整块子式。 [Lean 源码 · 将满高度子式写成两个方阵乘积](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=58#L55)

### L60 rowSubst_detPow

对每个位点的整块变量行列式应用 L56。源行代换 $g_\tau$ 令其多一个因子 $\det(g_\tau)$。分别取 $e_\tau$ 次幂再相乘，得到全体额外因子 $\prod_\tau\det(g_\tau)^{e_\tau}$。 [Lean 源码 · 对逐位行列式幂应用满高度代换](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=61#L60)

### L66 nabla_le_span_nablaBasis_mul_detPow

将基础列数据在每个位点增加 $e_\tau$ 列，每个新增列都有源秩的高度。它们恰在该位点的全部源列坐标上给原权增加 $e_\tau$。对增加后的列数据应用通用子式乘积基定理，所给的半不变多项式由其子式乘积张成。

将每个这类乘积拆成原列与新增列。新增列的子式由 L56 在恒等代换的情形给出，都是源整块行列式的标量倍数。原列的各位点子式乘积由 L29 的标准填表线性展开。乘回各位点的整块行列式幂，就得到 $b_j\prod_\tau\det(y_\tau)^{e_\tau}$ 的张成关系。 [Lean 源码 · 增添满高度列并分解它们的子式](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=76#L63)

### L78 PolyRep.nablaCombination_injective

由 L42，有限基族线性无关，故两个基系数族给同一线性组合时，逐项相减得到各系数之差为零。因此取线性组合的映射单射。 [Lean 源码 · 用线性无关性取得坐标映射的单射](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=79#L78)

### L84 span_nablaBasis

由 L25，基元都位于图形权对应的半不变模内。反向对 L66 取所有附加指数 $e_\tau=0$，即得每个半不变多项式在这些基元的张成内。 [Lean 源码 · 合并基元的半不变性与无额外列时的张成](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=86#L81)

### L88 sum_coords_nablaBasis

若 $f$ 属于半不变模，则 L84 说明它在基坐标映射的像内。取该映射在 $f$ 处的原像，再按坐标求线性组合，恢复 $f$。 [Lean 源码 · 由像的成员关系应用所选逆映射](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=89#L88)

### L93 PolyRep.linearIndependent_nablaBasis_mul_detPow

乘上固定的行列式幂乘积是线性映射，且由 L50 单射。L42 的线性无关族经此映射后仍线性无关。 [Lean 源码 · 沿乘正则多项式的单射传递线性无关性](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=94#L91)

### L98 PolyRep.coord_mem_of_coeff_mem

设 $f=\sum_j x_j b_jD$，其中 $D$ 是统一的行列式幂乘积，$f$ 的每个多项式系数都属于 $R$ 的加法子群 $A$。$R/A$ 只需作为加法群使用。将它放入平方零扩张 $\mathbb Z\oplus(R/A)$ 的第二分量，乘法为 $(u,a)(v,b)=(uv,ub+va)$。

各 $b_jD$ 的系数都来自通用整数多项式。因此用 $(0,[x_j])$ 作线性组合系数时，每个结果系数就是 $(0,[f_\alpha])=0$。L93 在该交换环上仍成立，故每个 $(0,[x_j])$ 都为零，即所有 $x_j\in A$。 [Lean 源码 · 用平方零扩张检验坐标在加法商中为零](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=104#L96)

### L107 FitsRanks.refl

源秩与目标秩相等时，大小不等式成立，两秩之间的开区间为空，因此自动满足列高度条件。 [Lean 源码 · 消去相等秩之间的开区间](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source#L107)

### L110 schurDetExp_self

附加行列式指数只在源秩严格小于目标秩时取源秩高度的列数。当秩相等时，每个位点的指数按定义为零。 [Lean 源码 · 在等秩情况下选取指数的零分支](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source#L110)

### L112 PolyRep.schur_eq_of_expansion

若矩阵 $M$ 的每一行都给出对应代换后基元在 $b_jD$ 中的展开，则每行系数由 L93 唯一。Schur 矩阵按定义选取这些展开的坐标，故等于 $M$。 [Lean 源码 · 逐行用带行列式因子的基坐标唯一性](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=115#L112)

## 对角矩阵与特征

### L117 schur_diagonal_eq_prod

对角代换把填表的一次行出现乘以该行的对角元。因而每个填表多项式都变为自身乘以全体出现行的对角元之积。由 L112，Schur 矩阵对角，且该积就是相应对角元。 [Lean 源码 · 逐个填表条目提出对应的行缩放因子](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=119#L117)

### L124 weyl_character

对位点 $\tau$，记其秩为 $n_\tau$，对角参数按所选编号写为 $x_i$，并令 $\lambda_\tau(p)=\sum_{p<h<n_\tau}\kappa_\tau(h)$。L117 表明，Schur 矩阵迹是各填表权单项式的和。位点彼此独立，因此总和分解为各位点的单项式和的积。

L29 的交替式恒等式把每个位点的单项式和乘以 Vandermonde 行列式，得到

$$
\det\bigl(x_i^{\lambda_\tau(n_\tau-1-j)+j}\bigr)_{0\le i,j<n_\tau}.
$$

再对位点相乘，就得到源码中的 Weyl 特征公式。等式保留 Vandermonde 因子，因此重复对角参数也可代入。 [Lean 源码 · 将对角迹分解为各位点填表和，再应用交替式](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=128#L121)

### L130 schur_one

若各位点矩阵都是单位，行代换保持每个基元。等秩附加指数为零，所以在原基中的展开是单位矩阵。 [Lean 源码 · 对恒等代换应用展开唯一性](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=131#L130)

### L135 schur_diagonal

在 L117 的对角系数中，按行归并同一个对角元。给定行出现的次数就是填表权，故该行的对角元以填表权为指数。 [Lean 源码 · 按填表所用的行归并乘积](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=136#L133)

## 矩形代换的乘法及基变换

### L140 PolyRep.diagramWeight_eq_of_fitsRanks

在源秩 $n_\tau$ 与目标秩 $m_\tau$ 之间，假设没有严格居中的列高度。对 $p<n_\tau$，从源图形权改为目标图形权，唯一可能新增的是高度 $n_\tau$ 的一批列。若 $n_\tau<m_\tau$，它为每个合法源坐标加上 $d_\tau=\kappa_\tau(n_\tau)$。若两秩相等，则 $d_\tau=0$。对 $p\ge n_\tau$，目标权为零。于是目标权等于源权再加上各位点的满高度权 $d_\tau$。 [Lean 源码 · 将两种图形权的列高和按源秩拆开](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=143#L140)

### L148 sum_schur_smul_nablaBasis

把目标基元 $b'_i$ 的行变量代为 $Zy$。行代换保持半不变性，由 L140，它在源变量中的权恰等于源图形权加满高度权 $d_\tau$。L66 给出在 $b_j(y)\prod_\tau\det(y_\tau)^{d_\tau}$ 中的展开，L93 给出系数唯一性。这些系数正是 Schur 矩阵的第 $i$ 行。 [Lean 源码 · 将代换后的基元放入带满高度权的张成空间](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=151#L145)

### L155 schur_map

沿环同态对 L148 的展开逐项映射系数。基子式、行列式幂和矩阵代换均由整数系数运算构成，因此得到目标环中关于 $Z$ 的像的同一个展开。由 L112 的唯一性，$S_\kappa(Z)$ 的像等于 $S_\kappa$ 在 $Z$ 的像处的值。 [Lean 源码 · 映射基展开的系数并用唯一性](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=156#L153)

### L158 map_schur

在 L155 两边取第 $(i,j)$ 个条目。矩阵的系数映射是逐项的，所以得到单条目上的基变换等式。 [Lean 源码 · 取矩阵基变换等式的对应条目](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=159#L158)

### L163 schur_mul_left

在较大秩上先作等秩行代换 $g$，其基系数是 $S_\kappa(g)$，且没有额外行列式因子。再在每个基元上作矩形代换 $Z$，乘上 $S_\kappa(Z)$ 的系数并引入共同的源行列式因子。线性组合的系数是 $S_\kappa(g)S_\kappa(Z)$，而复合代换是 $gZ$。用展开唯一性可得左乘公式。 [Lean 源码 · 将等秩与矩形代换的两层展开合并](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=164#L161)

### L168 schur_mul_right

在 $b'_i(Zy)$ 的矩形展开中将 $y$ 代为 $gy$。源基元的等秩代换给出 $S_\kappa(g)$，而公共的行列式幂由 L60 多出 $\prod_\tau\det(g_\tau)^{d_\tau}$。因此

$$
S_\kappa(Zg)
=\left(\prod_\tau\det(g_\tau)^{d_\tau}\right)S_\kappa(Z)S_\kappa(g).
$$

[Lean 源码 · 将源行代换作用于基元和公共行列式因子](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=170#L166)

### L174 schur_apply_eq_prod

每个位点的行代换只涉及该位点变量。对每个位点分别写标准基展开，再把这些等式相乘。分配律把局部指标的选择组合成全体位点的填表族，给定一对填表族的总系数便是对应局部系数的乘积。由展开唯一性，这就是多位点 Schur 矩阵条目。 [Lean 源码 · 将单个位点的展开按独立变量逐位相乘](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=177#L172)

### L179 schur_smul

将 $Z_\tau$ 乘以 $t_\tau$，等价于在目标位点左乘标量对角矩阵 $t_\tau I$。L163 和 L117 给出其作用因子。任一目标填表在位点 $\tau$ 恰有 $\sum_{h<m_\tau}h\kappa_\tau(h)$ 个条目，因此该对角矩阵在所有基元上有同一标量。对位点相乘，就是 Schur 矩阵整体缩放的因子。 [Lean 源码 · 以标量对角左乘并计算各位点填表大小](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean&view=source&end=180#L179)
