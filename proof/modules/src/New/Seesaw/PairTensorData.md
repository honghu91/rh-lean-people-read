# 交错权的整数分支配对与双网格

交错条件让大秩权的列分成两组。一组在降秩时每列缩短一格，另一组原样保留，只有满高度列成为行列式扭转。用所得整数分支矩阵接上对偶权配对，就能把正定周期写成加权类平均。[整数分支矩阵](/proof/notes?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean#l230-exists_branching_matrix) · [对偶权的整数配对](/proof/notes?file=src%2FLib%2FGLn%2FDual%2FDualWeights.lean#l14-exists_dual_pairing_of_ishcparam)

链中每次有限提升的字符来自相邻两级行列式之比。双网格上的主同余层则由选定位点理想与扭转理想的乘积决定。[逐级提升的行列式字符](/proof/notes?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean#l111-dataalgformrep_iota) · [网格模数与约化](/proof/notes?file=src%2FNew%2FExchange%2FGridModuli.lean#l137-datareducetotriangle)

在末端节点，交错条件来自两个网格的等差块逐项交替。邻边所需的联合调和条件也可以直接由块中心比较验证。[末端参数交错](/proof/notes?file=src%2FNew%2FExchange%2FGridParameters.lean#l128-datagridparam_interlace) · [邻边参数匹配](/proof/notes?file=src%2FNew%2FExchange%2FGridParameters.lean#l154-dataparamscorrespond_grid)

### L22 exists_branching_pairing

设两个秩为 $m$、$m+1$，小秩 $m>0$。大秩 Harish–Chandra 参数为 $l'$，所配对的小秩参数为 $-l$。块嵌入的符号和等于全正的大秩符号，故小块与附加线均正定。交错条件比较的是 $l'$ 与 $l$。在每个位点和每个阈值 $x$，$l'$ 中大于阈值的条数减去 $l$ 中大于阈值的条数须介于 $0$ 和 $1$。

**从交错读出列数。** 由 $-l$ 有给定的 Harish–Chandra 权，$l$ 也对应一组权 $(\kappa_0,e_0)$。固定个位点，把 $l'$ 降序写成 $p_0,\ldots,p_m$，把 $l$ 降序写成 $q_0,\ldots,q_{m-1}$。若 $q_i>p_i$，在阈值 $p_i$ 处条数差为负。若 $q_i<p_{i+1}$，在阈值 $q_i$ 处条数差至少为 $2$。故 $p_i\ge q_i\ge p_{i+1}$。两秩的参数奇偶性相反，所以两处不等式都是严格的。记

$$
d_i=\left\lfloor\frac{q_i-p_{i+1}}2\right\rfloor,\qquad
q_i=p_{i+1}+2d_i+1.
$$

由 $p_i-p_{i+1}=2(\kappa(i+1)+1)$ 得 $0\le d_i\le\kappa(i+1)$。在高度 $h$ 把大形状的列数分成 $\kappa_b(h)=d_{h-1}$ 和 $\gamma(h)=\kappa(h)-\kappa_b(h)$。比较 $q_{h-1}-q_h$ 和 $p_h-p_{h+1}$，得到 $\kappa_0(h)=\kappa_b(h)+\gamma(h+1)$ 对 $0<h<m$ 成立。比较最低两项给出 $e_0=e+d_{m-1}=e+\kappa_b(m)$。每个位点都满足整数分支矩阵的前提。[Lean 源码 · 从交错和相邻参数求列数](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=44#L33)

**构造整数配对及其界。** 取分支矩阵 $b:\Delta_\kappa\to\Delta_{\kappa_0}$ 和相反参数的整数配对矩阵 $A$，令 $B=Ab$。在 $\operatorname{diag}(g,u)$ 下，$b$ 把大秩作用变成小秩作用和 $\prod_\tau\det(u_\tau)^{N_\tau}$，其中 $N_\tau=e_\tau+\sum_{0<h\le m}\gamma_\tau(h)$。小秩作用由 $A$ 的不变性消掉，便得到 $B$ 的配对变换式。它在任何特征零域成立，因而也适用于对原环矩阵逐位点作系数映射后的情形。由 $\gamma\le\kappa$，有 $|N_\tau|\le |e_\tau|+\operatorname{boxes}(\kappa)$。[Lean 源码 · 配对与指数界](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=52#L42)

为应用分支矩阵的范数界，记 $\lambda_\kappa(i)=\sum_{i<h\le m}\kappa(h)$。小形状的相应行长为 $\lambda_{\kappa_0}(i)=\sum_{i+1<h\le m}\kappa(h)+d_i-d_{m-1}$。由 $d_i\le\kappa(i+1)$ 和 $d_{m-1}\ge0$，得到 $\lambda_{\kappa_0}(i)\le\lambda_\kappa(i)$。逐位点求和，得到小形状的盒数至多为大形状的盒数。若后者至多为 $M$，分支矩阵在 Gram 范数中的算子范数至多为 $(M^M)^3$。对偶配对把与 $b(v)$ 的配对化成与同范数向量的 Gram 配对。由 Cauchy–Schwarz 得

$$
|v'^{\mathsf T}Bv|\le (M^M)^3\|v'\|_{\kappa'}\|v\|_\kappa .
$$

[Lean 源码 · 盒数与范数](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=58#L53)

**把周期化为类平均。** 先用对偶配对把小秩标量形式写成代数形式值与 $\rho_0(x)v_l^+$ 的配对。大秩形式右移固定无穷位元后，仍由固定线性泛函与代数形式值构成。将大秩泛函和小秩向量组成秩一矩阵，沿小秩无穷位紧群作平均。分支的重数一使平均矩阵成为 $b$ 的标量倍。乘回 $A$ 后，有限侧的被积项是 $\eta(h)^{\mathsf T}B\phi(\operatorname{diag}(h,u))$。把标准测度改为层 $K$ 体积为 $1$ 的测度，提出 $\operatorname{stdLevelIndex}(K)^{-1}$，所以原周期等于某常数乘该类平均，再除以层指数。[紧群平均的完整证明](/proof/notes?file=src%2FLib%2FWeil%2FCompactLift%2FBranchingPeriod.lean#l151-integral_algformcoeff_blockemb) · [Lean 源码 · 周期公式](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=50#L47)

[Lean 源码](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=58#L22)

## 网格上的空间、层和箭头

### L68 Data.gridSpace

网格布尔值为假时用 $V$，为真时用 $Z$。偏移为零时，$V$ 在 $(0,j)$ 处取 $Y_j$，$Z$ 在 $(0,0)$ 处取 $Y_0$ 与一条正标准线之和，并按网格符号重编号。偏移增加一层时，原点处把前一层空间整体取负。其余节点使用由指定符号给出的对角标准空间。[Lean 源码 · 定义](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=71#L65)

### L75 Data.gridKernel

把节点 $(z,i,j)$ 在零偏移下的参数和符号交给 $\mathrm{kernelPair}$，得到该节点的一对型核。[Lean 源码 · 定义](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=75#L73)

### L79 Data.GridForm

在节点 $(z,a,b)$ 的酉群上，取双倍参数为该网格参数之负的型核所对应的形式空间。定义从节点的核对中取布尔值为真的分量。[Lean 源码 · 定义](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=79#L77)

### L83 Data.gridChar

令 $n$ 为当前指标集。第 $l+1$ 个提升字符在 $c$ 为真时带扭转 $\vartheta^{l+1}$，在 $c$ 为假时取平凡扭转。再乘一维字符 $\upsilon$ 的幂，指数依次为 $\lfloor|n|/2\rfloor$、$\lceil|n|/2\rceil$。[Lean 源码 · 定义](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=84#L81)

### L88 Data.gridTamePart

取 L83 的提升字符在各有限位的驯分量。选定位点 $w$ 上基础分量为 $\omega_w^{l+1}$，若 $c$ 为真，再乘 $\vartheta_w^{l+1}$。该族由同一个提升驯分量构造给出。[Lean 源码 · 定义](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=88#L86)

### L92 Data.triangleOrder

取网格 $z$ 的三角形模数和节点 $(0,n)$ 的行指标。$\mathrm{triangleOrder}$ 是由该指标和模数的剩余环形成的一般线性群的阶。[Lean 源码 · 定义](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=92#L90)

### L96 Data.Node

节点由 $(z,a,b)\in\{\mathrm{false},\mathrm{true}\}\times\mathbb N\times\mathbb N$ 标记。空间记号相应为 $V_{a,b}$ 或 $Z_{b,a}$。[Lean 源码 · 定义](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=96#L94)

### L99 Data.NodeIndex

从节点的三个分量读出对应的 $\mathrm{GridIndex}$，作为该节点矩阵与基向量的索引类型。[Lean 源码 · 定义](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=99#L98)

### L103 Data.nodeLevel

把网格模数写成 $\mathfrak b Q$。$V$ 网格中第一坐标为零的节点取平凡子群。其余节点取一般线性群从网格模数约化到模 $\mathfrak b$ 的核，即与单位阵模 $\mathfrak b$ 同余的矩阵子群。 [Lean 源码 · 定义](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=104#L101)

### L108 Data.levelIndex

先在网格模数上的一般线性群内取 L103 子群的指数，再把所得自然数嵌入复数。[Lean 源码 · 定义](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source#L108)

### L112 Data.gridLevelForms

节点 $(\mathrm{true},0,i)$ 对应 $Z_{i,0}$。先取该节点的型空间，再在其形式表示中取由 $\mathrm{gridLevelGen}$ 定义的主同余层的不变向量。[Lean 源码 · 定义](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=113#L110)

### L115 Data.isConjKernelPair_gridKernel

当 $i,j\le D.m$ 时，节点参数满足数据给出的间隔下界。用节点秩上界和数值假设，把间隔下界放宽到型核共轭判据要求的阈值。因此该节点的核对满足共轭配对条件。[Lean 源码 · 证明](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=117#L115)

### L119 Data.gridChar_hasWeight

提升字符已知具有相应权与驯分量。再乘 $\upsilon$ 的指定幂时，权按其指数平移，驯分量保持为 L88。所得权就是 $\mathrm{gridWeight}$。[Lean 源码 · 实例](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=120#L119)

### L125 Data.isEdgeFamily_grid

设相邻节点按布尔值 $d$ 指定的方向只增加一项，且终点下标仍在 $D.m$ 内。网格的相邻参数对应引理给出两个端点的权与共同调和多项式之间的匹配。对带任意扭转族的提升字符用 $\mathrm{isEdgeFamily\_of\_paramsCorrespond}$，得到相应的箭头族条件。[Lean 源码 · 证明](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=128#L122)

### L132 Data.gridSpace_diag

当 $j=0$ 时，$Z_{0,0}$ 由定义就是 $V_{0,0}$ 加一条正线。当 $j>0$ 时，两节点在各自编号下都为符号决定的对角空间。将 $V_{j,j}$ 的对角 Gram 矩阵与符号 $(-1)^j$ 的一维块作直和，再沿已给的 $\mathrm{gridDiagEquiv}$ 重编号，正好得到 $Z_{j,j}$ 的对角 Gram 矩阵和整框架。[Lean 源码 · 证明](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=136#L130)

### L140 Data.gridSpace_subdiag

在 $Z_{j+1,j}$ 和 $V_{j+1,j}$ 两个节点上，大小公式和 $D.t$ 为奇数给出总秩相同，负号数公式又给出负向维数相同。从而正向维数相同，可分别匹配正、负基向量，得到保符号双射。两边均为对角标准空间，沿该双射重编号便相等。[Lean 源码 · 证明](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=143#L138)

### L148 Data.pointDescent

从 $(0,b+1)$ 到 $(0,b)$ 应用正定下降算子，有限 datum 取三角形模数下标准列嵌入的指示函数。把该算子乘以目标节点的一般线性群阶 L92。[Lean 源码 · 定义](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=150#L145)

### L154 Data.iotaPlus

从 $(0,D.m)$ 开始复合 L148。对 $b<D.m$，先降至 $b+1$，再施以 $b+1\to b$ 的下降。$b=D.m$ 时取恒等，$b>D.m$ 时取零映射。[Lean 源码 · 定义](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=155#L152)

### L161 Data.descentMove

给定网格模数下的矩阵 $y$，从 $(a,b+1)$ 到 $(a,b)$ 的下降把 $y$ 的单点指示函数用作有限 datum。无穷位多项式与字符取该条纵向边的数据。[Lean 源码 · 定义](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=163#L159)

### L167 Data.liftMove

给定网格模数下的矩阵 $y$，从 $(a,b)$ 到 $(a+1,b)$ 的提升把 $y$ 的单点指示函数用作有限 datum。无穷位多项式与字符取该条横向边的数据。[Lean 源码 · 定义](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=169#L165)

### L173 Data.gridChar_det

设 $k\in K_0$。由 L119 的权和驯分量性质，其有限行列式字符由模数下的行列式决定，只需核对模数外字符分量平凡。网格模数的支撑是所选位点与扭转位点 $Q$ 的并。两类位点之外，基础提升字符和扭转的驯分量均平凡。于是把 L88 的分量应用在 $\det(k\bmod\mathfrak m)$ 上，就等于原提升字符在 $\det k$ 的值。[Lean 源码 · 证明](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=177#L171)

### L181 Data.levelIndex_eq_untwisted

当 $z$ 为真或 $a\ne0$ 时，L103 取约化映射到模 $\mathfrak b$ 的核。该约化满射，因为模 $\mathfrak b$ 的任一可逆剩余矩阵可由 $K_0$ 提升，再模 $\mathfrak bQ$ 约化即取到其原像。因此核的指数等于模 $\mathfrak b$ 的一般线性群阶。此模数就是平凡扭转的网格模数，结果与 $\vartheta$ 无关。[Lean 源码 · 证明](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=184#L179)

## 局部格和有限 datum

### L188 Data.absNorm_piGBar

由 $\mathrm{span\_piGBar}$，$(\bar\pi_G)$ 是所选有限位的素理想乘积。理想范数乘法性令其范数等于所选位点剩余域阶的乘积。对 $g_0,g_1$ 的位点分别合并剩余域阶，给出 $(g_0g_1)^f$。[Lean 源码 · 证明](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source#L188)

[Lean 源码](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=189#L188)

### L191 Data.v_chosenIdele

所选有限 idèle 逐位点生成 $(\bar\pi_G)$。因此它和 $\bar\pi_G$ 的局部分量均有乘法赋值 $\exp(-\operatorname{ord}_w(\bar\pi_G))$，得到两者赋值相同。[Lean 源码 · 证明](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=193#L191)

### L195 Data.valuation_shift_const_eq_ideleA_norm

记 $\mathfrak D$ 为 different 理想，$\varpi$ 为其生成元，$g=g_0g_1$。分次常数为 $c=-(j_{\mathrm{Weil}}g\varpi)^{-1}$。局部 Weil 数据的自对偶条件给出 $v_w(j_{\mathrm{Weil}}\alpha\bar\alpha)=\exp(\operatorname{ord}_w\mathfrak D)$，而 $v_w(\varpi)=\exp(-\operatorname{ord}_w\mathfrak D)$，两项相乘为 $1$。所以 $v_w(\alpha\bar\alpha)=v_w(j_{\mathrm{Weil}}\varpi)^{-1}$。

$\mathrm{ideleA}$ 的定义是 $\alpha$ 除以所选 idèle 的共轭。由 L191 与 $\bar\pi_G\pi_G=g$，其乘以共轭后，局部赋值为 $v_w(\alpha\bar\alpha)/v_w(g)=v_w(c)$。[Lean 源码 · 证明](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=202#L195)

### L204 Data.spansLattice_gradingY

$Y_k$ 的分次以 $\mathrm{indexEquivY}$ 给出坐标，分次 Gram 矩阵就是该空间构造时的 Gram 矩阵。实际有限框架等于由 $\mathrm{ideleA}$、$\pi$ 的主 idèle 和 $\mathrm{latticeScale}(k)$ 构造的分次格基，右乘一个整可逆矩阵。右乘该矩阵和其整逆均保持整格，故两组基张成同一格。[空间框架的构造](/proof/notes?file=src%2FNew%2FTrace%2FGoodIdempotent.lean#l80-dataexists_spacey) · [Lean 源码 · 证明](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=205#L204)

### L207 Data.chosenLevel_inf_trivialOn_le

取同时属于 $\mathrm{chosenLevel}$ 与 $Q$ 上的平凡分量子群的元素。对 $\mathrm{levelPlaces}$ 的所选位点部分，前一条件保证约化为单位阵。对扭转位点部分，后一条件使局部分量本身为单位阵，当然约化也为单位阵。拼合两类位点即属于联合的主同余层。[Lean 源码 · 证明](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=209#L207)

### L215 Data.reducedVacuum

对每个 $0\le i\le\varrho$，先取平移参数 $t$ 给出的两条相邻真空 datum，再用 $\mathrm{pairTranslates}$ 按除 $\pi$ 的有限位上的平移对应作双箭头 datum。把依次得到的 $\varrho+1$ 个元素取纯张量。[配对平移的定义](/proof/notes?file=src%2FNew%2FColumns%2FChainValuation.lean#l264-datapairtranslates) · [Lean 源码 · 定义](/?file=src%2FNew%2FSeesaw%2FPairTensorData.lean&view=source&end=216#L213)
