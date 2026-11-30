# 用代数末端周期构造整行并控制其共轭

把任意起始行写成大侧正定形式的下降和限制，再把它的提升链配对移到两个网格的末行。末端是正定的，可将周期写成有限的代数配对之和。清除每一步的分母并估计这个和，就得到主不等式所用的整行族。[首列层平均](/proof/notes?file=src%2FNew%2FExchange%2FGridFirstColumns.lean#l242-dataexists_istidy_diagonalperiodform_eq) · [大侧限制的非退化性](/proof/notes?file=src%2FNew%2FExchange%2FRowsReached.lean#l142-dataeq_zero_of_orthogonal_gridlevelforms)

### L23 Data.exists_isTidy_integral_eq_gridPeriod

取一个能检测所有小侧形式的实点 $g$。在该点作限制并投影到 $Y_0$ 的所选层，得线性映射 $r_0$。在大侧 $Z$ 先用首列无扭转下降 $I^Z_0$，再作限制，令 $r=r_0 I^Z_0$。大侧下降满射，所以若 $y$ 与 $r$ 的像正交，则由限制的配对恒等式，$y$ 与大侧同层所有形式的限制正交。$g$ 的选择给出 $y=0$。小侧所选层有限维，故 $r$ 满射，而且 $r$ 的两个构造步骤都与扭转无关。[首列下降满射](/proof/notes?file=src%2FNew%2FExchange%2FRowsReached.lean#l39-datagridlevelforms_eq_map_iotaplus) · [限制的配对恒等式](/proof/notes?file=src%2FNew%2FExchange%2FGridFirstColumns.lean#l47-dataexists_restrict_bordered) · [Lean 源码 · 从正交补为零得到满射](/?file=src%2FNew%2FExchange%2FCrudeRows.lean&view=source&end=33#L19)

将 $\Xi$ 和 $r\phi$ 的提升链配对。用首列的双线性伴随恒等式把提升换到 $\Xi$ 一侧，得到 $Y_0$ 上 $I^V_0\Xi$ 与 $r\phi$ 的配对。层指数补足三角形群阶的权，并由层不变性可在限制恒等式中以 $\overline{I^V_0\Xi}$ 作测试。这样配对化为两条首列下降在原点的限制周期。再用首列层平均，将数据写为阶数 $4m$ 的 $\Lambda_\vartheta$，其余归一化合为与 $\vartheta$ 无关的 $\alpha$，从而

$$
[K_0:\mathrm{levelY}(\vartheta,m)]\!
\int \Xi\,\mathrm{liftChainY}_\vartheta(r\phi)
=\alpha\,\mathrm{gridPeriod}(\Lambda_\vartheta;\Xi,\phi;g).
$$

[首列提升与下降的伴随性](/proof/notes?file=src%2FNew%2FExchange%2FRowsReached.lean#l21-dataiotaplus_adjoint_weightedchain) · [Lean 源码 · 合成两侧周期恒等式](/?file=src%2FNew%2FExchange%2FCrudeRows.lean&view=source&end=40#L34)

[Lean 源码](/?file=src%2FNew%2FExchange%2FCrudeRows.lean&view=source&end=40#L23)

### L44 Data.HasRoute

从路径 $i$ 到路径 $j$ 的代价为 $k$，表示存在一族非零分母 $d(\vartheta)$，平方代价至多 $k$。每个阶数 $n$ 的起点短数据族都能换成阶数 $n+k$ 的终点数据族。若对每个实点 $g$，终点周期都等于 $\beta(g)T(\vartheta,\Xi,\phi)$，其中 $\beta(g)$ 对整族输入相同，那么在起点周期得到相同形式的公式，其中 $T$ 换成 $T/d(\vartheta)$，并允许比例常数改变。[平方代价](/proof/notes?file=src%2FNew%2FExchange%2FCostOfSquares.lean#l17-datacostssquares) · [Lean 源码 · 路径关系的量词](/?file=src%2FNew%2FExchange%2FCrudeRows.lean&view=source&end=47#L42)

### L52 Data.hasRoute_succ

设 $j<m$。首先在两个网格各将一个下降移过第 $j$ 行的 $j$ 次提升。每个网格增加 $2j$ 阶，分母 $c_1^V,c_1^Z$ 的成本各至多 $j$。两个下降现在紧邻第 $j$ 层的对角周期。利用次对角线上 $V_{j+1,j}$ 和 $Z_{j,j+1}$ 的空间识别及对角上的添线识别，可将剩下的积分按 seesaw 公式换边。位置重编号保持高度，调和多项式可展开为两边多项式乘积的有限和，故在带中度增长权的周期中可逐项应用该公式。[下降穿过一行](/proof/notes?file=src%2FNew%2FExchange%2FRowLadder.lean#l40-datadescent_past_gridpathmap) · [Lean 源码 · 重编号、增长条件及第一次换边](/?file=src%2FNew%2FExchange%2FCrudeRows.lean&view=source&end=85#L53)

移到另一侧的秩一核须反转。反转公式把有限点数据 $\mathbf1_{\{x\}}$ 换成 Fourier 变换 $\sum_k\psi(\operatorname{tr}(kx))\mathbf1_{\{k\}}$，无穷位多项式换成带符号的共轭转置，额外的线坐标乘上给定的模数单位。比例 $c_{\rm flip}$ 满足 $|c_{\rm flip}|^2=|R|^{-n_{\rm mid}}$，其中 $R$ 是网格剩余环，$n_{\rm mid}$ 是所识别空间的秩。其平方代价为零。由线性性，Fourier 有限和可以移出周期积分。使用剩下的方块换边恒等式，将带 Fourier 块的点数据换成第 $j+1$ 层的数据，增加两阶，另有分母 $c_3$，成本至多一。第二次 seesaw 识别相应的对角周期，所有与扭转无关的系数并入新的 $\beta(g)$。所以总分母及其成本为

$$
d(\vartheta)
=c_1^V(\vartheta)c_1^Z(\vartheta)c_3(\vartheta)c_{\rm flip}(\vartheta)^{-1},
\qquad
\operatorname{cost}(d)\le 2j+1\le4j+2 .
$$

阶数恰按上界增 $4j+2$。由此得到 L44 的路径关系。[秩一核反转](/proof/notes?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean#l342-exists_modkernel_flip_line) · [点数据换边](/proof/notes?file=src%2FNew%2FExchange%2FGridMove.lean#l242-dataistidyexists_square_move) · [Lean 源码 · Fourier 展开与周期换边](/?file=src%2FNew%2FExchange%2FCrudeRows.lean&view=source&end=104#L86)

[Lean 源码](/?file=src%2FNew%2FExchange%2FCrudeRows.lean&view=source&end=104#L52)

### L109 Data.gridPeriod_climb

从路径 $0$ 到自身时取恒等数据变换、分母 $1$、代价零。已到路径 $j$ 时，再应用 L52。先用最后一步将终点的 $T$ 换成 $T/d$，再用归纳假设换成 $(T/d)/c=T/(dc)$。平方代价及数据阶数的增量都按上界相加，归纳给 $2j^2+(4j+2)=2(j+1)^2$。于是可到任一 $j\le m$，总代价为 $2j^2$。[Lean 源码 · 路径合成和代价递推](/?file=src%2FNew%2FExchange%2FCrudeRows.lean&view=source&end=114#L106)

[Lean 源码](/?file=src%2FNew%2FExchange%2FCrudeRows.lean&view=source&end=116#L109)

### L120 Data.exists_mul_endPeriod_mem_embValRing

固定阶数任意的末端短数据，设两个输入都被各自末端层固定，并且在嵌入 $\mathbb C_p$ 后，所有 Weyl 坐标都有规范范数至多一。假设 $p\nmid q_\vartheta$，其中 $q_\vartheta=\mathrm{levelNorm}(\vartheta)$。要选一个只依赖 $D$ 的正整数 $N$，使 $N\,\mathrm{endPeriod}$ 在所有这样的嵌入下整。

**逐级去分母。** 令 $a=g_{\rm prod}^{b_1}$，则 $q_\vartheta a$ 落在网格模数中。若一条边的秩为 $n,n'$、高度截断的图形盒数为 $B_j$，真空单点数据乘 $a^{2fnn'}$ 后落入标准数据模。再乘 $(aP.d)^{B_j}$，theta 的 jet 矩阵就将具有整 Weyl 坐标的向量送到整向量。秩和盒数有统一上界，可选一个 $J$ 同时被这些整数整除，对所有边均适用。归纳时在第 $j$ 级保持 $J^j$ 倍输出的坐标整。[有限数据的清分母](/proof/notes?file=src%2FNew%2FExchange%2FCrudeModularData.lean#l121-parameterssmul_vacuumdatum_mem_standarddata) · [jet 保持 Weyl 整性](/proof/notes?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean#l148-parametersmem_raises_of_dvd) · [Lean 源码 · 两条链用同一个整数](/?file=src%2FNew%2FExchange%2FCrudeRows.lean&view=source&end=135#L124)

**最后的代数配对。** 用整数分支矩阵配对两端向量。把区块点的 Weyl 坐标与小侧对应的坐标比较，额外一维的单位产生行列式因子，其指数为 $mL_\tau$，$L_\tau$ 来自分支配对的变换式。翻转单位形如元素除以其共轭；指数为正或负分别用相应方向的整性。基本模数及导子的因子 $(g_{\rm prod}^{b_1}N_1)^{m|L_\tau|}$ 清除这一分母，扭转模数的范数在 $p$ 处为单位。故取

$$
N=J^{2m}\prod_\tau(g_{\rm prod}^{b_1}N_1)^{m|L_\tau|}.
$$

由秩、盒数、分支指数与基本模数的界，$\log N\le x^{99}b^2$。末端周期的类和展开中，短数据系数为单位根，每项乘 $N$ 后整，所以其有限和也整。[末端周期的类和展开](/proof/notes?file=src%2FNew%2FExchange%2FGridFirstColumns.lean#l138-dataendperiod_mem) · [Lean 源码 · 配对、两种指数符号及去掉扭转范数](/?file=src%2FNew%2FExchange%2FCrudeRows.lean&view=source&end=151#L136)

[Lean 源码](/?file=src%2FNew%2FExchange%2FCrudeRows.lean&view=source&end=151#L120)

### L156 Data.endPeriod_le

取平凡扭转和任一域自同构 $\sigma$，假设两边输入每个值经 $\sigma$ 后的 Weyl 平方范数至多 $B_V,B_Z$。令 $G=\exp(x^{99}b^2)$。每个末行层包含合适的主同余层，故其标准双陪集数至多 $G$。在任一边上，点数据的有限 Fourier 展开给真空平移的有限组合，其共轭系数绝对值总和至多剩余环矩阵的个数。将该组合界代入 jet 的共轭范数估计，再用权的盒数和尺度界，每一步对 Weyl 范数至多乘 $G$。所以在第 $j$ 步，两边的每个向量范数分别至多 $G^j\sqrt{B_V}$、$G^j\sqrt{B_Z}$。

整数分支配对在所有 $\sigma$ 下保持同一矩阵，其范数界再乘这两个末端范数。L138 展开的项数由短数据阶数 $4m+2m^2$ 和各层的双陪集数控制。用 $G$ 给后者逐一作界，将阶数、配对矩阵界和两条链的增长计入对数，合计至多 $x^{200}b^2$。三角不等式给

$$
|\sigma(\mathrm{endPeriod})|
\le \exp(x^{200}b^2)\sqrt{B_V}\sqrt{B_Z}.
$$

[真空组合的共轭系数界](/proof/notes?file=src%2FNew%2FExchange%2FCrudeModularData.lean#l133-parametersisadmissiblecomb_vacuumdatum) · [Lean 源码 · 逐级范数、末端配对及计数](/?file=src%2FNew%2FExchange%2FCrudeRows.lean&view=source&end=184#L153)

### L191 Data.crude_rows

**将提升配对化为代数周期。** 应用 L23 得满射 $r$ 和起点周期式。用 L109 将起点数据移到路径 $m$，得末端数据 $\Phi_\vartheta$ 和非零分母 $c(\vartheta)$，代价 $2m^2$。由正定端的周期比较，末端网格周期是代数周期乘一个公共常数。因此原提升配对乘层指数后等于 $\beta\,\mathrm{endPeriod}(\Phi_\vartheta;\Xi,\phi)/c(\vartheta)$，$\beta$ 独立于扭转和测试输入。正定大侧的层上取处处整且各共轭平方范数至多 $G=\exp(x^{99}b^2)$ 的张成族 $\phi$。这可用主同余深度给出的自由类作用和已证的短基引理。[末端周期的比较](/proof/notes?file=src%2FNew%2FExchange%2FGridFirstColumns.lean#l110-datagridperiod_eq_endperiod) · [整且有界的张成族](/proof/notes?file=src%2FNew%2FColumns%2FChainValuation.lean#l105-span_isshort_eq_top) · [Lean 源码 · 选取数据和张成族](/?file=src%2FNew%2FExchange%2FCrudeRows.lean&view=source&end=214#L186)

**分别测试每个输出坐标。** 令 $A$ 是相反权的整数对偶配对矩阵，选整数矩阵 $C$ 使 $CA=H I$，其中 $H>0$ 是钩长数。固定输出代表 $h$ 和对偶向量 $v$，取支撑在 $h$ 双陪集上的代数 delta 形式，并换成小侧测试形式 $\Xi=\Xi(\vartheta,h,v)$。它满足末端层条件。将 Petersson 积分改成代数类积分，乘已带的层指数，再在 delta 函数的唯一支撑类求和，就得到 $v^{\mathsf T}A$ 对输出值的配对。取非零 $t$ 使 $t\beta=\beta/\beta$，其中 $\beta=0$ 时按 Lean 约定比值是零。令 $d_W$ 为 Weyl 坐标的个数，$N$ 为 L120 的分母。对整数 $\eta$ 定义 $y_\eta=(t c(1)\eta N/d_W)r\phi$。计算出的等式是

$$
v^{\mathsf T}A
\bigl[(c(\vartheta)/c(1))\,\iota_\vartheta y_\eta\bigr](h)
=\eta(\beta/\beta)N\,\mathrm{endPeriod}(\Phi_\vartheta;\Xi,\phi).
$$

[整数对偶配对及等距性](/proof/notes?file=src%2FLib%2FGLn%2FDual%2FDualWeights.lean#l14-exists_dual_pairing_of_ishcparam) · [Lean 源码 · delta 形式的层及类和求值](/?file=src%2FNew%2FExchange%2FCrudeRows.lean&view=source&end=228#L215)

**整性与共轭界。** 固定 $\eta=H$。在每个 $p\nmid q_\vartheta$ 的嵌入下，用 $C$ 的整数行在相应 Weyl 坐标中构造测试向量。delta 形式的规范范数界使 L120 适用，所以等式右端属于赋值环。由 $CA=HI$，消掉两侧的 $H$，得到每个 Weyl 坐标都整。现在令 $\vartheta=1$。设给定 $\sigma,h$ 时，共轭输出向量的 Weyl 范数为 $s$。由对偶配对的等距性，可取范数同为 $s$ 的 $w$，使 $w$ 与共轭输出的 $A$ 配对为 $s^2$。在上式取 $v=\sigma^{-1}w$ 并应用 $\sigma$，L156 中两边输入的范数上界分别为 $s,\sqrt G$。所以

$$
s^2\le HN\,\exp(x^{200}b^2)\sqrt G\,s .
$$

当 $s>0$ 时除以 $s$，将钩长数、$N$ 和 $G$ 的界代入，即得 $s^2\le\exp(x_1^2 b^2)$；$s=0$ 时此式直接成立。缩放 $y_H$ 的系数非零，而 $r$ 满射，故这些整且有界的行张成小侧所选层。[Lean 源码 · 由配对取回整坐标](/?file=src%2FNew%2FExchange%2FCrudeRows.lean&view=source&end=235#L229) · [Lean 源码 · 用同范数向量测试和最后的界](/?file=src%2FNew%2FExchange%2FCrudeRows.lean&view=source&end=247#L236)

[Lean 源码](/?file=src%2FNew%2FExchange%2FCrudeRows.lean&view=source&end=247#L191)
