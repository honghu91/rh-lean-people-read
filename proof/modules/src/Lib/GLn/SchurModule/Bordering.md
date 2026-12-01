# 子式填表的添行与交替式递推

把原有行集合增加一行时，可以预先指定这一行的首指数。方法是选取允许缩短的若干列，先在较小行集上填表，再把新行添到这些列的末端。沿新增行展开子式可读出首系数。单颜色情形下，相同的交错指数也出现在交替行列式的递推中。

### L21 PolyRep.columnOrder

对有限支撑的指数向量，先比较最大的不同列指标，较小的指数给较小的单项式。于是单个变量满足 $X_0\prec X_1\prec\cdots$。源码通过在反序列指标上取字典序实现这一良序。 [Lean 源码 · 在反序指标上定义字典单项式序](/?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean&view=source&end=21#L19)

### L23 PolyRep.columnOrder_lt_of_eq_above

若两组指数在 $i$ 以上完全相同，且 $\gamma_i<\delta_i$，则最高的差异在 $i$。按 L21，直接得 $\gamma\prec\delta$。 [Lean 源码 · 用最大差异位置构造字典序比较](/?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean&view=source&end=24#L23)

### L28 PolyRep.HasLeadingTerm

条件给定上界指数 $\gamma$ 与系数 $G$。要求多项式中所有指数都不超过 $\gamma$，且 $X^\gamma$ 的系数等于 $G$。允许 $G$ 为零，因此在系数环有零因子时，这个条件仍可用于乘积。 [Lean 源码 · 同时给出指数上界及其系数](/?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean&view=source&end=28#L26)

### L30 PolyRep.HasLeadingTerm.mul

设两个因子的指数上界为 $\gamma,\gamma'$，相应系数为 $G,G'$。由单项式序与加法相容，所有乘积指数都不超过 $\gamma+\gamma'$。若其中任一因子的指数严格较小，则相加后也严格较小。所以在 $\gamma+\gamma'$ 的系数只能由两个上界项相乘给出，即 $GG'$。 [Lean 源码 · 用单项式序的可加性确定乘积的上界系数](/?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean&view=source&end=32#L30)

### L34 PolyRep.HasLeadingTerm.of_monomial

单项式 $aX^\gamma$ 的唯一可能非零系数就在 $\gamma$，该系数为 $a$。因此满足 L28。 [Lean 源码 · 检查单项式的指数及系数](/?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean&view=source&end=35#L34)

### L37 PolyRep.HasLeadingTerm.prod

对有限因子集合归纳。空积上界为零指数，系数为 $1$。添入一个因子时用 L30，所以指数上界相加，上界系数相乘。 [Lean 源码 · 对有限乘积迭代上界项的乘法](/?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean&view=source&end=38#L37)

### L40 PolyRep.HasLeadingTerm.sum

设指定项编号为 $j$，其上界为 $\delta_j$，其余求和项的上界严格更小。则总和无更大指数，且 $\delta_j$ 处只能由该指定项贡献。若它不在求和集合中，假设其指定系数为零，恰与实际求和一致。 [Lean 源码 · 在最高指定指数取系数并消去其他项](/?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean&view=source&end=43#L40)

### L49 PolyRep.rowExpansion

将变量分成指定行 $x$ 的变量与所有其他行的变量。多项式环在这两组变量上可依次构造，因而同构于以其他行的多项式环为系数、变量是 $x$ 行的多项式环。 [Lean 源码 · 将变量重排成指定行和补行，再分层构造多项式环](/?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean&view=source&end=50#L47)

### L54 PolyRep.interlacing

给定有限支撑的列权 $\lambda$，交错指数大于等于零，且每个 $\gamma_i$ 至多为 $\lambda_i-\lambda_{i+1}$ 的截断非负差。各坐标上界有限而只有有限多坐标可能非零，所以这是有限集合。 [Lean 源码 · 以坐标区间定义有限交错集合](/?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean&view=source&end=54#L52)

### L58 PolyRep.columnWeight

一列颜色为 $\tau$、高度为 $h$，就在 $(\tau,0),\ldots,(\tau,h-1)$ 各贡献 $1$。把所有列的贡献相加，权在 $(\tau,i)$ 处就是颜色 $\tau$ 中高度严格超过 $i$ 的列数。 [Lean 源码 · 按列的颜色与高度累加单位权](/?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean&view=source&end=58#L56)

### L61 PolyRep.ColouredTableau

对每列 $j$，选一个长度为 $h_j$ 的行指标序列，每个所选行的颜色必须是该列的颜色 $\tau_j$。 [Lean 源码 · 将填表定义为各列选择的积](/?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean&view=source&end=61#L60)

### L67 PolyRep.minorProduct

对列 $j$，使用该列选定的行序列与变量矩阵的前 $h_j$ 列，取方阵行列式。将所有列的行列式相乘，得到填表的子式乘积。 [Lean 源码 · 对各填表列的子式取积](/?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean&view=source&end=67#L65)

### L74 PolyRep.diagramWeight_eq_columnWeight

令每个位点 $\tau$ 有 $\kappa_\tau(h)$ 列高度 $h$。在坐标 $(\tau,i)$，L58 计算出 $\sum_{i<h<N_\tau}\kappa_\tau(h)$，即图形权的定义。逐坐标相等给出两种权相等。 [Lean 源码 · 展开颜色、高度与重复列的三重计数](/?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean&view=source&end=76#L72)

### L81 PolyRep.minorProduct_mem_nabla

一列的子式在对应颜色的上三角变换下，乘以其前 $h$ 个对角元之积。因为上三角变换的前 $h$ 列只使用原来的前 $h$ 列，此结论由行列式的乘法公式得到。在各列中相乘时，权按坐标相加，恰得到 L58 的列权，所以子式乘积是该权的半不变多项式。 [Lean 源码 · 逐列使用子式的半不变性并利用权的可加性](/?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean&view=source&end=82#L78) · [单个子式的半不变式](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean#l31-minor_mem_nabla)

### L87 PolyRep.exists_bordering

设新行是 $x$，其颜色的权为 $\lambda$，并给定交错指数 $\gamma$。由 L58，高度 $i+1$ 的同色列数等于 $\lambda_i-\lambda_{i+1}$。因此可选 $\gamma_i$ 个这样的列，各缩短一格。不同高度的选择互不重叠。缩短一列只去掉其最后一个权坐标，故缩短后的列权等于原权减去颜色 $c(x)$ 上的 $\gamma$。 [Lean 源码 · 按高度选择要缩短的列并计算权差](/?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean&view=source&end=99#L84)

给定缩短后的一个填表，且不使用 $x$。在每个被缩短的列末端添 $x$，恢复原高度，沿其行列式的末行展开。若缩短后的高度为 $i$，展开只含 $X_0,\ldots,X_i$。最高允许项 $X_i$ 的系数是缩短后的子式，因为删除末行与末列的符号为正。未改动的列不含 $x$ 的变量。由 L37，整个子式乘积在新行变量中的指数不超过 $\gamma$，在该指数的系数恰为原填表的子式乘积，即使该系数为零也成立。逐填表条目看，权单项式新乘的因子为 $y_x^{|\gamma|}$，因为新增了 $\sum_i\gamma_i$ 个新行指标。 [Lean 源码 · 沿添入的行展开并乘合所有首项](/?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean&view=source&end=104#L98)

[Lean 源码](/?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean&view=source&end=104#L87)

### L106 PolyRep.alternant_succ

设有 $N+1$ 个变量，$\lambda$ 为非增的有限支撑权。若 $\lambda(N+1)>0$，原交替式按定义为零。每个允许的 $\gamma$ 满足 $\lambda(N)-\gamma_N\ge\lambda(N+1)>0$，于是删行后的交替式也都为零。以下设 $\lambda(N+1)=0$。

记 $z=x_i$ 为待删行变量，原行列式各列幂次为 $\alpha_j=\lambda(N-j)+j$，$0\le j\le N$。从最大列向前，将第 $j$ 列减去 $z^{\alpha_j-\alpha_{j-1}}$ 倍的原第 $j-1$ 列。这样第 $i$ 行只剩首列的 $z^{\lambda(N)}$。在其余行 $x_a$，新第 $j$ 列可写成

$$
x_a^{\alpha_j}-z^{\alpha_j-\alpha_{j-1}}x_a^{\alpha_{j-1}}
=(x_a-z)\sum_{\beta=\alpha_{j-1}}^{\alpha_j-1}
x_a^\beta z^{\alpha_j-1-\beta}.
$$

沿第 $i$ 行展开，得到符号 $(-1)^i$，并从其余各行提出 $x_a-z$。再按列的多线性展开有限和。对每列令 $\beta_j=\alpha_j-1-\gamma_{N-j}$。这一指数的允许范围恰是 $0\le\gamma_{N-j}\le\lambda(N-j)-\lambda(N-j+1)$。为了使删行后的交替式非零，必须取 $\gamma_N=\lambda(N)$，余下更高坐标为零。于是选出的行列式是权 $\lambda-\gamma$ 的交替式，$z$ 的总幂次为 $\lambda(N)+\sum_{j=1}^N\gamma_{N-j}=|\gamma|$。故

$$
a_\lambda(x)=(-1)^i\prod_{a\ne i}(x_a-z)
\sum_{\gamma\text{ 交错于 }\lambda} z^{|\gamma|}
a_{\lambda-\gamma}(x_{\widehat i}).
$$

[Lean 源码 · 用相邻列差、几何和及指数重排得到删行递推](/?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean&view=source&end=118#L106)
