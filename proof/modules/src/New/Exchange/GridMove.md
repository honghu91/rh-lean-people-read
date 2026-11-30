# 双网格的有限数据、方块换边和末端周期

路径上的每条边用一个剩余矩阵作点数据。证明跟踪这些矩阵的有限群变换和支撑。在换过一个方块后，仍可将新数据写成受控数量的点评价，并在最后的正定节点通过分支矩阵计算周期。[沿整行移动下降](/proof/notes?file=src%2FNew%2FExchange%2FRowLadder.lean#l40-datadescent_past_gridpathmap)

### L21 Data.EdgeTuple

对每一有序节点对 $e=(p,q)$，指定一个剩余环矩阵 $S_e$，列以 $p$ 的基编号，行以 $q$ 的基编号。这样的矩阵族就是路径计算的点数据。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=22#L19)

### L26 Data.GridDatum

网格数据是矩阵族上复值函数的复线性泛函。点评价或它们的有限线性组合都给出这样的泛函。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=26#L24)

### L30 Data.IsMuEdge

携带扭转的边按网格和第一坐标的变化判断。在 $Z$ 中第一坐标须变化，在 $V$ 中第一坐标须保持。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=30#L28)

### L34 Data.edgeChar

若第一坐标保持，令 $l$ 为出发节点第二坐标加一，否则取第一坐标加一。该边的剩余角色是 $\omega^l$，在携带扭转的边上再乘 $\vartheta^l$。将逐位点角色合成网格模数上的乘法角色。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=35#L32)

### L39 Data.IsAdmissibleFamily

每个节点选一个剩余环可逆矩阵 $g_p$。要求两网格在 $(0,m)$ 的矩阵各属于其指定层。在对角节点 $(a,a)$，$Z$ 的矩阵必须等于 $V$ 的矩阵在附加一维上扩充恒等后的值。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=41#L37)

### L44 Data.tupleAction

更换边 $e=(p,q)$ 两端的基后，边矩阵变为 $g_q^{-1}S_e g_p$。逐边应用得到整个矩阵族的新值。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=44#L43)

### L48 Data.edgeCharProd

对边集 $w$，在每条边的行列式比 $\det(g_q)/\det(g_p)$ 上评价对应的剩余角色，再把所有值相乘，得到边集的总角色。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=49#L46)

### L53 Data.tupleBound

设网格剩余环为 $R$，记 $B=|R|^{(2n_m)^2}$。合法网格节点的秩至多 $2n_m$，因此 $B$ 可作为任一边上可选矩阵数的上界。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=53#L51)

### L57 Data.LeftInvOnMuEdges

在指定边集中，只对携带扭转的边要求其矩阵有左逆。这个条件用来应用相配核的互补块结论。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=58#L55)

### L62 Data.IsShortSum

阶数为 $n$ 的短和是至多 $B^n$ 项的点评价线性组合。每个非零系数是单位根，并且在对应矩阵族上，各指定扭转边的矩阵都有左逆。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=64#L60)

### L68 Data.GridDatum.bind

将每个原矩阵族 $S$ 替换为由有限指标 $x$ 参数化的新矩阵族 $t(S,x)$，并赋予系数 $\kappa(S,x)$。对测试函数 $f$，先取 $\sum_x\kappa(S,x)f(t(S,x))$，再作用原泛函 $\Lambda$，就是新泛函。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=69#L66)

### L73 Data.IsTidy

数据要同时满足短和条件与等变性。对任一容许的节点矩阵族 $g$，把测试函数沿 $S_e\mapsto g_q^{-1}S_e g_p$ 拉回，泛函的值只乘 L48 的边角色积。[Lean 源码 · 结构](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=76#L71)

### L80 Data.IsLevelTidy

同样要求短和，再检查在两网格的 $(0,i)$ 节点各满足层条件的族。对每一个这样的族，测试函数的拉回使泛函乘边角色积。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=81#L78)

### L84 Data.verticalEdge

竖边的两个端点是 $(a,b)$ 与 $(a,b+1)$，网格标记相同。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=84#L83)

### L88 Data.rowEdge

行边的两个端点是 $(a,b)$ 与 $(a+1,b)$，网格标记相同。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=88#L86)

### L91 Data.legEdges

从第 $b$ 层到第 $m$ 层，在第一坐标为零的列上取所有相邻竖边。下降链按反方向使用这些边。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=91#L90)

### L95 Data.gridPath

连接 $(0,m)$ 与 $(a,b)$ 的边集由两部分组成。先列出 $b$ 至 $m$ 的首列竖边，再加入从 $(0,b)$ 到 $(a,b)$ 的 $a$ 条行边。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=95#L93)

### L99 Data.path

第 $n$ 阶段的边集是在 $V,Z$ 两网格分别取终点 $(n,n)$ 的 L95 路径，再取并集。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=99#L97)

### L104 Data.legDescents

从 $(0,m)$ 出发，当 $b=m$ 时取恒等。当 $b<m$ 时，先降到 $(0,b+1)$，再用该竖边的矩阵数据下降一次。对 $b>m$ 定义为零。[Lean 源码 · 递归定义](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=106#L102)

### L113 Data.gridPathMap

先用 L104 降到 $(0,b)$。再依次用 $b$ 行上前 $a$ 条行边的矩阵数据提升，得到从 $(0,m)$ 到 $(a,b)$ 的线性映射。[Lean 源码 · 递归定义](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=114#L111)

### L118 Data.diagonalPeriodForm

在对角节点，$Z_{j,j}$ 是 $V_{j,j}$ 与一个带符号的线的直和。按该识别将 $x\in U(V_{j,j})$ 嵌成 $x\oplus u^j$，其中 $u$ 为反转 datum 的有限标量。双线性周期对 $f,F$ 取商积分 $\int f(x)F((x\oplus u^j)g)\,dx$。构造中使用共轭核型与直和高度界保证该配对定义良好。[对角直和空间](/proof/notes?file=src%2FNew%2FSeesaw%2FPairTensorData.lean#l132-datagridspace_diag) · [Lean 源码 · 周期配对](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=121#L116)

### L125 Data.gridPeriod

对给定扭转的两份起始形式，先把 $V$ 侧形式乘该点的层指数。对同一个矩阵族 $S$，沿两条路径送到 $(j,j)$，再取 L118 的周期。将这个关于 $S$ 的函数送给 $\Lambda_\vartheta$，得到阶段 $j$ 的周期。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=127#L123)

### L129 Data.edgeCharProd_mul

节点矩阵族逐点相乘，行列式比也逐边相乘。每条边角色保乘法，再重排各边的乘积，即得总角色保乘法。[Lean 源码 · 证明](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=130#L129)

### L134 Data.legDescents_congr

对下降链的长度归纳。恒等或零的分支与数据无关。其余分支中，当前一条竖边上的矩阵相同，递归链由归纳假设相同，故复合相同。[Lean 源码 · 逐条下降归纳](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=135#L134)

### L137 Data.gridPathMap_congr

若两矩阵族在 L95 路径上逐边相同，L134 先使首列下降相同。对水平提升次数归纳，每次最后一条边的数据相同，所以路径映射相同。[Lean 源码 · 证明](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=138#L137)

### L143 Data.IsShortSum.bind

将 $\Lambda$ 展开为至多 $B^n$ 项的点评价和，再用 L68。新指标对由一个旧点评价与一个替换指标构成，至多 $B^nB^k$ 项。若乘积系数非零，旧系数与替换系数都是单位根，故其积也是单位根。替换假设保所需边的左逆性，于是新数据的阶数至多 $n+k$。[Lean 源码 · 复合两层有限和](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=147#L140)

### L149 Data.card_matrix_le_tupleBound

尺寸为 $u\times v$ 的剩余矩阵有 $|R|^{uv}$ 个。两节点都在网格边界内，故 $u,v\le2n_m$。代入指数得矩阵数不超过 L53 的 $B$。[节点秩界](/proof/notes?file=src%2FNew%2FExchange%2FGridParameters.lean#l146-datacard_gridindex_le) · [Lean 源码 · 基数计算](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=152#L149)

### L156 Data.EndIndex

固定网格和末行 $b=m$，取 $(a,m)$ 的基编号作为末端提升链的第 $a$ 个指标集。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=156#L154)

### L161 Data.endWeightData

记 $N_j$ 为 $(j,m)$ 的秩，递增步长为 $t+z$。在 $N_0$ 以上指定图形列数，只在各层秩 $N_j$ 处有列，数目为 $h-t-z$。首节点的负网格参数有间隙。第一条边的正号匹配又使所选基指数 $\mathrm{gridWeight}(z,0,N_1)$ 至多为首节点各项参数的一半加秩的一半，按源码取整。因而可以从首节点的相邻参数差恢复 $N_0$ 以下的列数，同时用高度 $N_0$ 的列把基指数调整为该节点的实际指数 $e_0$。高于 $N_0$ 的指定列数保持。[从参数恢复图形的引理](/proof/notes?file=src%2FNew%2FRows%2FMemberKernels.lean#l98-exists_ishcparam_of_le) · [Lean 源码 · 构造首节点权](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=170#L158)

在每一相邻秩之间没有中间高度的列，故图形满足提升秩条件。目标指数取 $\mathrm{gridWeight}(z,j,N_j)$。对 $j\ge1$，由两级秩差与相邻 $w_j$ 的差，源的实际指数和该边基指数之差恰是 $h-t-z=\kappa(N_j)$。这就是提升权所需的指数等式。用每条边的参数匹配和正定提升权判据归纳，得到 $j\le m$ 时每个节点的负网格参数确为这组列数与 $e_j$ 的 Harish–Chandra 参数。[正定提升的参数判据](/proof/notes?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean#l39-ishcparamparamscorrespond_iff) · [Lean 源码 · 按节点归纳](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=174#L171)

[Lean 源码](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=174#L161)

### L178 Data.endDetExp

取 L161 数据中的行列式指数族 $e_j$。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=178#L176)

### L182 Data.endLevel

在有限整群中，沿网格模数约化取节点剩余层的原像。约化核是开紧层，有限原像仍给该节点的层。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=183#L180)

### L185 Data.endLevel_le_principalLevel

按节点层定义，节点的剩余矩阵在忽略扭转部分后约化为单位。将这次约化与原有限整群的约化复合，得到主同余层所需的模 $\mathrm{gridLevelGen}$ 约化为单位。因此末端层包含于该主同余层。[Lean 源码 · 分解约化同态](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=188#L185)

### L192 Data.endKernel

对末端相邻节点，用 L161 的提升权、相应网格角色及层，构造 jet 尺度为 $\mathrm{per}$ 的 theta 核。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=193#L190)

### L195 Data.boxes_endWeightData_le

节点秩由 L149 使用的同一秩界给出。由 L161，负网格参数是对应权的双倍 Harish–Chandra 参数，其绝对值至多 $\lceil20b\rceil$。权的盒数可用各位点的参数界乘秩求和来控制，最低参数也给行列式指数的同一个绝对值界。代入秩和数据的尺度关系，盒数至多为 $b_1r^4$。[权的盒数估计](/proof/notes?file=src%2FNew%2FRows%2FMemberKernels.lean#l92-boxes_le_of_ishcparam) · [Lean 源码 · 代入参数和秩界](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=200#L195)

### L204 Data.endBranching

在 $(m,m)$，两个网格都正定，$Z$ 比 $V$ 多一维。末端参数满足交错条件，L161 给两边的权。由整数分支配对定理，从这些权选择一个整数配对矩阵。[整数分支配对](/proof/notes?file=src%2FNew%2FSeesaw%2FPairTensorData.lean#l22-exists_branching_pairing) · [Lean 源码 · 选择矩阵](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=206#L202)

### L209 Data.endPairing

将整数分支矩阵 $B$ 视作复矩阵。两列向量的双线性配对为 $(v',v)\mapsto (v')^{\mathsf T}Bv$。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=209#L208)

### L211 Data.endBlockPoint

把 $V$ 的最后节点群点 $h$ 扩展到 $Z$ 的最后节点，在附加线上取标量 $u^m$，再沿对角识别重编号。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=211#L211)

### L213 Data.isStd_gridSpace

末行的网格符号全正。$V$ 的 $(0,m)$ 已是标准空间 $Y_m$，其余节点由全正符号的标准对角空间给出，因此各节点都满足标准空间实例。[Lean 源码 · 分支检查](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=215#L213)

### L219 Data.endToAlgForm

将 $(0,m)$ 的型核形式沿标准正定空间的等价变成光滑代数形式。所用权与指数由 L161 在 $j=0$ 的结论给定。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=219#L217)

### L222 Data.FixedByEndLevels

分别在两网格，将 $(0,m)$ 的形式转成代数形式后，要求其受该点末端层的作用固定。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=223#L221)

### L227 Data.endDatum

沿末行从第 $j$ 节点提升到第 $j+1$ 节点，在该边的剩余矩阵处取单点指示函数，与真空向量组成 datum。再乘真空尺度 $\kappa_0^{N_jN_{j+1}}$。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=228#L225)

### L230 Data.endChain

将起始形式送到代数形式，再用 L192 的核和 L227 的点数据依次提升，在末行走到第 $j$ 节点。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=230#L230)

### L234 Data.endPeriod

固定矩阵族后，取两网格的最后代数提升。在 $V$ 侧于 $h$ 评价，在 $Z$ 侧于 L211 的块嵌入点评价。用 L209 配对，按 $V$ 的末端层取类积分。最后对矩阵族作用 $\Lambda$，得到末端周期。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=235#L232)

### L242 Data.IsTidy.exists_square_move

设原边为 $(p,v),(Q,U)$，新边为 $(U,R),(v,r)$，并有额外保持的边集 $w$。假设原、新两路线的函数满足有限环方块关系，角色 $\chi$ 是原两边角色积的逆，且相对的边角色相同。容许节点换基保持所需块嵌入，也允许在 $p$ 和 $Q$ 联动修改第一块。边的左逆条件保证至少一个原边可在相配核公式中使用。

对原矩阵族 $S$，把 $S_{Q,U}$ 按指定分拆写成列块 $(C_1,C_2)$，令 $y=(S_{p,v};C_1)$。对两个新矩阵 $A,B$，将 $A$ 拆为行块 $(A_1;A_2)$，令 $x=(B,A_1)$。新矩阵族 $t(S,A,B)$ 沿 $w$ 保持 $S$，其两条新边取 $A,B$。定义新泛函为

$$
\Phi(f)=\Lambda\left(S\mapsto
\sum_{A,B}\delta_\chi(x,y)\,
\psi(\operatorname{tr}(A_2C_2))\, f(t(S,A,B))\right).
$$

其中 $\delta_\chi$ 是有限环相配核。它将旧的上下块与新的左右块联系起来。[有限相配核](/proof/notes?file=src%2FNew%2FExchange%2FSquareLawFourier.lean#l171-exists_partner_kernel) · [Lean 源码 · 构造新泛函](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=261#L242)

**验证等变性和短和。** 对容许节点族，在旧 $p$ 端再选择一个可逆矩阵 $k$，并把它嵌到 $Q$ 的第一块。旧堆叠矩阵于是由 $k$ 右乘，而左侧按 $v,U$ 的块对角矩阵变换。用相配核的等变律提出相应行列式角色。对新矩阵 $A,B$ 以可逆基变换重编号，Fourier 指标的迹由两端逆矩阵抵消。再用原泛函的等变性和两组相对边角色相同，得到新边集的总角色。特取 $k=1$ 即给 $\Phi$ 的等变律。[Lean 源码 · 节点换基、迹与角色抵消](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=275#L262)

相配核可乘一个轨道代表权 $d(y)$，使每个非零权系数为单位根。沿辅助 $k$ 平均时，$d(yk)$ 与核的平均恢复原核。用上面的等变式，在恒等节点族处执行此平均，得到乘 $d$ 的泛函仍等于 $\Phi$。现在两个新矩阵各至多有 $B$ 种，故 L143 给阶数至多 $n+2$。如果一个新边携带扭转，其对应的旧块有左逆，相配核把这个左逆传给互补的新块。保持的边则沿用旧矩阵。Fourier 字符的值也是单位根，故新的短和满足全部条件。[Lean 源码 · 轨道平均、计数和互补块左逆](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=286#L276)

**比较新旧路线。** 对每个有非零旧系数的 $S$，$y$ 的至少一个行块有左逆。相配核公式把 $M(y)$ 写成 $C$ 乘针对 $x$ 的核加权和。对旧路线的额外 Fourier 矩阵求和。将 $x$ 的列块与这个 Fourier 矩阵重组为 $A,B$，于是迹因子恰成为 $\psi(\operatorname{tr}(A_2C_2))$。外部测试只依赖 $w$，故可把旧 $S$ 换为已保留 $w$ 的 $t(S,A,B)$。重排有限求和就得到旧路线等于 $C$ 乘新泛函所读出的路线。[Lean 源码 · 代入方块关系并重排有限和](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=293#L287)

[Lean 源码](/?file=src%2FNew%2FExchange%2FGridMove.lean&view=source&end=293#L242)
