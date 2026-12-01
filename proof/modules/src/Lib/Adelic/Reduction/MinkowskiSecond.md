# 阿代尔格计数与 Minkowski 第二定理

设 $E$ 为 CM 域，$f$ 是无穷位的个数，$d_E$ 是根判别式，$n$ 是坐标数。写 $\mathcal O=\widehat{\mathcal O}_E$，并以 $|\det y|_{\mathbb A}$ 表示 $y\in\mathrm{GL}_n(\mathbb A_E)$ 的行列式模数。证明从平移后格点数的平均出发，再通过替换一个基向量控制所有基向量长度的乘积。 [阿代尔 Minkowski 第二定理](#l161-minkowski_second)

## 平移平均与第一个非零向量

### L18 eq_zero_of_norm_Φ

若代数整数 $x\ne0$，其绝对域范数是正整数。若每个无穷位下 $|\Phi_v(x)|<1$，共轭嵌入也满足同样的界，所有嵌入值的绝对值之积小于 $1$，与正整数范数矛盾。因此 $x=0$。 [Lean 源码 · 从代数整数的 house 下界得到结论](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=20#L18)

### L27 lintegral_encard_rat_points

设 $S\subset\mathbb A_E^n$ 可测。对格 $E^n$ 用轨道展开，在加法商空间上积分 $\sum_{\xi\in E^n}1_S(y^{-1}(\xi+x))$，等于 $\int_{\mathbb A_E^n}1_S(y^{-1}t)\,dt$。后一积分是 $y S$ 的体积。Haar 矩阵换元给出

$$
\int_{\mathbb A_E^n/E^n}\#\{\xi:y^{-1}(\xi+x)\in S\}\,d\bar x
=|\det y|_{\mathbb A}\operatorname{vol}(S).
$$

[引用引理 · 阿代尔矩阵换元的行列式因子](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean#l73-volume_map_mulvec_adele) · [Lean 源码 · 展开及计数测度求和](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=32#L25)

### L37 minkowski_first

取 $S$ 的每个有限坐标为 $\mathcal O$，每个无穷坐标为半径 $1/2$ 的复圆盘。固定一个平移 $x$。若平移后的盒中有格点，选其中一个 $\xi_0$。映射 $\xi\mapsto \xi-\xi_0$ 单射，且 $y^{-1}(\xi-\xi_0)\in S-S$。差在有限位仍整，在每个无穷位的绝对值小于 $1$。因此每个平移盒中的点数都至多原点处单位盒内的格点数 $A$。 [Lean 源码 · 从平移盒减去一个格点得到注入](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=44#L39)

加法商的体积归一为 $1$，故上一条的平均至多 $A$。半径 $1/2$ 的圆盘面积为 $\pi/4$，有限整环体积为 $(d_E/2)^{-f}$，所以 $\operatorname{vol}(S)=(\pi/(2d_E))^{fn}\ge(2d_E)^{-fn}$。整理得 $|\det y|_{\mathbb A}\le(2d_E)^{fn}A$。 [引用引理 · 有限整环的体积](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean#l156-vol%C3%B4_eq) · [Lean 源码 · 代入盒体积及商空间的归一化](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=46#L44)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=46#L37)

### L48 exists_ne_zero_inv_mulVec_mem

若 $|\det y|_{\mathbb A}>(2d_E)^{fn}$，上一条迫使单位盒内的格点数大于 $1$。零向量是其中一个点，所以还有一个非零向量满足有限整性及无穷坐标的单位圆盘界。 [Lean 源码 · 从格点数大于一排除只含零向量的情形](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=51#L48)

## 框架、格坐标和高度

### L58 dilationGroup

令 $A$ 为给定的矩阵。考虑 $gA=cA$，且 $g$ 保持由 $A^*Jv=A^*Jw=0$ 所指定正交方向上的配对 $w^*Jgv=w^*Jv$。单位元满足条件。若 $(g,c_g),(h,c_h)$ 满足条件，则 $g h^{-1} A=(c_g/c_h)A$。酉性与 $hA=c_h A$ 保证 $h^{-1}$ 保持 $A^*Jv=0$ 的空间。于是对这样的 $v,w$，先对 $g$ 用条件，再对 $h$ 用条件，得到

$$
w^*Jg h^{-1}v=w^*Jh^{-1}v=w^*Jv .
$$

故条件在取商下封闭，确实定义一个子群。 [Lean 源码 · 验证单位元与取商的两个条件](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=63#L56)

### L67 Space.archCoords

给定 $\xi\in E^n$，先乘框架逆矩阵，再取所有无穷分量，按 $(v,i)$ 排为 $\mathbb C^{fn}$ 的向量。矩阵乘法和取分量均保持加法，所以这是加法同态。 [Lean 源码 · 以欧氏坐标承载无穷分量](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=68#L65)

### L72 Space.latticeBall

长度由上一条的欧氏范数给出。半径 $r$ 的格球是基格与条件 $\|\operatorname{arch}(\xi)\|\le r$ 的交集。 [Lean 源码 · 格球定义](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=72#L70)

### L76 Space.firstMinimum

对非零格向量的长度加入 $1$ 后取下确界。因而第一极小值等于普通第一极小值在 $1$ 处的截断，秩零时仍有值 $1$。 [Lean 源码 · 截断第一极小值的定义](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=77#L74)

### L81 Space.height

用 $g$ 移动框架得到新格，取该格的截断第一极小值的倒数作为高度。 [Lean 源码 · 高度定义](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=81#L79)

### L85 Space.IsModerate

若存在固定的实常数 $C$ 和自然数 $B$，使所有 $g$ 都满足 $|F(g)|\le C\,\mathrm{height}(g)^B$，则 $F$ 具有适度增长。 [Lean 源码 · 适度增长的量词与界](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=85#L83)

### L88 Space.IsRapid

若对每个自然数 $B$ 都可取常数 $C_B$，使 $|F(g)|\mathrm{height}(g)^B\le C_B$ 对所有 $g$ 成立，则 $F$ 快速衰减。 [Lean 源码 · 快速衰减的量词与界](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=88#L87)

### L95 G.isClosedEmbedding_mat

将标准阿代尔酉群的各无穷分量和有限分量合成矩阵。该矩阵的条件是保持标准 Gram 矩阵，等式逐项闭，而且对可逆 Gram 矩阵 $J$，关系 $A^*J A=J$ 已给出可逆性和逆矩阵公式。分量矩阵的拓扑与乘积拓扑相容，恢复各分量的映射连续。因此群的矩阵实现是闭嵌入。 [Lean 源码 · 将各分量的拓扑嵌入与酉群闭嵌入复合](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=99#L93)

### L101 G.ext_mat

闭嵌入特别是单射，所以两个群元素的阿代尔矩阵相等即推出群元素相等。 [Lean 源码 · 利用矩阵嵌入的单射性](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source#L101)

### L103 G.continuous_iff

群的拓扑由矩阵闭嵌入诱导。因此以该群为值域的映射连续，当且仅当复合矩阵映射后连续。 [Lean 源码 · 由嵌入拓扑判断连续性](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=104#L103)

### L106 正定有理群在有限分量中离散

整个阿代尔群中的有理点构成闭离散子群。正定情形的无穷酉群紧。对有限阿代尔群中的任一紧集 $C$，其上方的有理点落在无穷酉群与 $C$ 的紧乘积内，因有理子群闭且离散，所以只有有限个。故有限像在每个紧邻域内只含有限个点，取更小邻域便可隔开任一点，说明有限像离散。 [Lean 源码 · 利用无穷群紧性把离散性传到有限端](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=110#L106)

## 二进伸缩与行列式

### L118 twoAtInfinity

取无穷分量全为 $2$、有限分量全为 $1$ 的阿代尔单位。其逆在无穷处为 $1/2$，有限处仍为 $1$。 [Lean 源码 · 二进伸缩所用 idèle 的定义](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=119#L117)

### L126 sum_norm_sq_mulVec_of_isometry

若 $Q^*Q=I$，则 $\|Qv\|_2^2=(Qv)^*Qv=v^*Q^*Qv=v^*v$。展开两侧就是逐坐标模平方之和相等。 [Lean 源码 · 用 $Q^*Q=I$ 消去等距矩阵](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=128#L126)

### L130 ideleAbs_det_mkAdelicGL

将无穷矩阵 $a_v$ 与有限矩阵 $b$ 合成 $y$。行列式的分量就是各分量行列式。由 idèle 模数的定义，每个复位点贡献 $|\det a_v|^2$，有限部分贡献 $\mathrm{finIdeleAbs}(\det b)$，两者相乘给出 $|\det y|_{\mathbb A}$。 [Lean 源码 · 分离无穷和有限行列式模数](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=131#L130)

### L135 dyadicDiag

对整数向量 $x=(x_i)$，用 $\mathrm{twoAtInfinity}^{x_i}$ 构成对角矩阵 $D_x$。它在无穷位的第 $i$ 个对角项为 $2^{x_i}$，有限分量为恒等矩阵。 [Lean 源码 · 以整数幂构造二进对角矩阵](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=136#L133)

### L140 profileBases

给定盒 $M$、指数向量 $x$ 与框架 $y$，考虑所有有理基 $Y$，使 $y^{-1}Y D_x^{-1}\in M$。这个条件先把 $Y$ 读成 $y$ 的框架坐标，再将各列在无穷位以 $2^{-x_i}$ 伸缩。 [Lean 源码 · 二进尺度下的有理基集合](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=140#L138)

### L142 isCompact_closedBall_prod_integral

有限个复位点中闭球是紧集，有限整阿代尔也紧。两者的乘积在阿代尔拓扑中紧。 [Lean 源码 · 无穷闭球与有限整环的紧乘积](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=143#L142)

### L145 ideleAbs_det_dyadicDiag

$D_x$ 在每个无穷位的行列式是 $2^{\sum_i x_i}$，而有限行列式是 $1$。在模数中每个复位点贡献模平方，所以 $|\det D_x|_{\mathbb A}=(2^{2f})^{\sum_i x_i}$。 [Lean 源码 · 逐位相乘二进伸缩因子](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=146#L145)

### L148 ideleAbs_det_dyadicDiag_natCast

若所有 $x_i$ 是自然数，可把整数幂改写为自然幂。于是 $(2^{2f})^{\sum_i x_i}=\bigl((2^f)^{\sum_i x_i}\bigr)^2$。 [Lean 源码 · 重排自然指数并提出平方](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=149#L148)

### L151 dyadicDiag_inv_mem

若 $x_i\ge0$，则 $D_x^{-1}$ 在每个无穷位的对角项 $2^{-x_i}$ 不超过 $1$，非对角项为零，有限端还是恒等矩阵。因此所有项都在无穷闭单位球与有限整环的乘积中。 [Lean 源码 · 检查逆二进对角矩阵的每个矩阵项](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=152#L151)

### L154 ideleAbs_det_map_toAdele

行列式与域的阿代尔嵌入交换，故有理基 $Y$ 的行列式给出主 idèle。乘积公式说明主 idèle 的模数是 $1$。 [引用引理 · 主 idèle 的乘积公式](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicAbs.lean#l35-ideleabs_toadele) · [Lean 源码 · 将乘积公式用于 $\det Y$](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=155#L154)

## 以替换单列控制长度乘积

### L161 minkowski_second

秩零时取空基。设 $n>0$。考虑有理基 $Y$ 与整数 $x_i$，要求 $y^{-1}Y$ 各列有限整，且第 $i$ 列的全体无穷分量的欧氏长度至多 $2^{x_i}$。这样的对存在，因为取 $Y=N I$ 可清去 $y^{-1}$ 的有限分母，再为每列选足够大的 dyadic 指数。反设任何这样的对均违反

$$
|\det y|_{\mathbb A}(2^{2f})^{\sum_i x_i}\le(8fn\,d_E)^{fn}.
$$

则 $\sum_i x_i$ 作为整数有统一下界，故可选一对使其最小。用该基换坐标，令 $A_v=(Y^{-1}y)_v$、$B=(Y^{-1}y)_f$。主 idèle 的乘积公式说明 $Y^{-1}y$ 与 $y$ 的行列式模数相同。 [Lean 源码 · 构造可行对并以指数和取极小](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=174#L161)

在每个无穷位应用按 $x_i$ 排序的 Gram–Schmidt，取可逆矩阵 $b_v$，使 $Q_v=2\sqrt{fn}\,A_v^{-1} b_v$ 等距，且 $b_v$ 对指数 $x_i$ 分块上三角。它的逆仍分块上三角。因为 $|\det Q_v|=1$，有 $|\det b_v|=|\det A_v|/(2\sqrt{fn})^n$。用 $b_v$ 和 $B$ 合成阿代尔矩阵 $b$，再乘 $D_x$，其行列式模数为

$$
|\det(bD_x)|_{\mathbb A}
=\frac{|\det y|_{\mathbb A}(2^{2f})^{\sum_i x_i}}{(4fn)^{fn}}
>(2d_E)^{fn}.
$$

第一个非零向量引理给出 $0\ne c\in E^n$，使 $B^{-1}c_f$ 整，且 $|(b_v^{-1}c_v)_i|<2^{x_i}$ 对每个 $v,i$ 成立。 [引用引理 · 带权分块三角的正交化](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean#l67-exists_orthonormal_mul) · [Lean 源码 · 算出正交化后的行列式模数并找非零向量](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=182#L175)

选 $j$ 使 $c_j\ne0$ 且 $x_j$ 在 $c$ 的支撑上最大。当 $x_i>x_j$ 时，分块上三角性使 $(b_v^{-1}c_v)_i=0$。其余坐标的绝对值至多 $2^{x_j}$，所以

$$
\sum_v\|A_v^{-1}c_v\|_2^2
=\frac1{4fn}\sum_v\|b_v^{-1}c_v\|_2^2
\le \frac{fn\,2^{2x_j}}{4fn}
=2^{2(x_j-1)} .
$$

用 $Yc$ 替换 $Y$ 的第 $j$ 列。因 $c_j\ne0$，新行列式为 $c_j\det Y$，仍是基。新列在 $y$ 的框架中有限整，并可把无穷界改成 $2^{x_j-1}$。其余列和指数保持原值，得到指数和小 $1$ 的可行对，与极小性矛盾。因此所求乘积界成立。 [Lean 源码 · 取支撑上的最大指数并验证换列后缩短](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=193#L183)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=193#L161)

## 二进尺度盒中的点数

### L197 tsum_prod_le_prod_tsum

对任一有限元组集，取它在每个坐标上的有限投影。元组集包含于这些投影的乘积。因 $f\ge0$，把和扩大到乘积集，再分解为各坐标上的和相乘，至多 $\prod_i\sum_a f(a)$。对所有有限元组集取上确界得到结论。 [Lean 源码 · 将有限元组集扩张为坐标投影的乘积](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=199#L195)

### L201 encard_le_of_dyadic_box

设 $B$ 为固定紧集，$a\mapsto f(a)\in E^n$ 在 $S$ 上单射，且 $D_x^{-1} f(a)\in B$。令 $x_i^+=\max(x_i,0)$，$P$ 为每一坐标的无穷分量在闭单位球、有限分量整的紧集。由 $D_{x^+}^{-1}D_x$ 在无穷处只缩小坐标，有限处恒等，

$$
D_{x^+}^{-1} f(a)\in P B .
$$

取加法商的一个紧代表集 $F$。对任意阿代尔点 $v$，可取 $\eta\in E^n$ 使 $\eta+v\in F$。所有 $x_i^+\ge0$，所以 $D_{x^+}^{-1}(\eta+v)\in P F$。加起来，

$$
D_{x^+}^{-1}(f(a)+\eta+v)\in P B+P F.
$$

平移 $f(a)\mapsto f(a)+\eta$ 保持单射。因此每个平移盒 $P B+P F$ 内的计数至少为 $|S|$。取平均，用商体积 $1$ 和行列式换元，得 $|S|\le\operatorname{vol}(P B+P F)|\det D_{x^+}|_{\mathbb A}$。前一因子因紧性有限且独立于 $x$，后一因子等于 $\bigl((2^f)^{\sum_i x_i^+}\bigr)^2$。 [Lean 源码 · 用紧代表集平移并应用格点平均公式](/?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean&view=source&end=213#L201)
