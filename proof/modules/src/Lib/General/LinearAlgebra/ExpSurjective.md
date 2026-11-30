# 权重主子式、符号酉群的极分解与指数

记 $\Delta_I(x)$ 为指标子集 $I$ 的主子式，空主子式为 $1$。整数权重 $w$ 的主子式函数记为 $m_w(x)$。后半部分取符号矩阵 $J=\operatorname{diag}(\varepsilon)$、符号酉群 $U(J)$ 及其最大紧子群 $K=U(J)\cap U(n)$。 [权重主子式与紧群的定义](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean#l27-expu "从这组定义或引理的第一条中文小节开始")

### L20 neg_sum_abs_le_and_le_sum_abs

$|w_i|$ 是非负和 $\sum_j|w_j|$ 中的一项，故 $|w_i|\le\sum_j|w_j|$。展开绝对值界即得两侧的整数不等式。 [Lean 源码 · 以绝对值和控制每项](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=21#L20)

### L23 weightMinors_transpose

取主子块与转置交换，该子块的行列式不变，整个行列式也不变。因此定义 $m_w$ 的每个因子在转置下保持。 [Lean 源码 · 逐个主子式消去转置](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=23#L23)

### L25 conj_weightMinors

复共轭与行列式、乘积、商交换。对每个主子块应用这个等式，再用 L23 消去转置差，得 $\overline{m_w(x)}=m_w(x^*)$。 [Lean 源码 · 共轭逐个权重因子](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=26#L25)

### L30 weightMinors_neg

设 $x$ 可逆。在 $m_w(x^{-1})$ 的阈值 $t$ 处，选中 $I_t=\{i:w_i\ge t\}$。Jacobi 补主子式公式给出 $\Delta_{I_t}(x^{-1})=\Delta_{I_t^c}(x)/\det x$。结合此项的全行列式归一化，可把因子写成

$$
\frac{\Delta_{\{i:-w_i\ge 1-t\}}(x)}
{(\det x)^{\mathbf1_{1-t\le0}}}.
$$

这是 $m_{-w}(x)$ 在阈值 $1-t$ 的项。该阈值变换为整数集的双射，故两个乘积相等。 [Lean 源码 · 对逆矩阵取补主子式并反转阈值](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=31#L30)

### L35 weightMinors_eq_det_zpow_mul_prod

设 $a\le w_i\le b$ 且 $\det x\ne0$。定义中的阈值 $t\le a$ 选取全体坐标，$t>b$ 则选取空集。分母在 $t\le0$ 为全行列式。比较阈值 $t\le a$ 与 $t\le0$ 两段的归一化，余下的全行列式指数是 $a$。因此

$$
m_w(x)=(\det x)^a\prod_{a<t\le b}\Delta_{\{i:w_i\ge t\}}(x).
$$

[Lean 源码 · 将整数阈值的有限支撑乘积改写为有限区间](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=40#L33)

### L42 analyticAt_weightMinors

在可逆矩阵附近，行列式继续非零。由 L35，$m_w$ 在这一邻域是有限个主子式多项式与全行列式整数幂的乘积。负幂的分母非零，故这些因子均复解析，从而乘积解析。 [Lean 源码 · 在非零行列式邻域用有限乘积建立解析性](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=47#L42)

### L49 weightMinors_const

取常权重 $c$，可在 L35 令 $a=b=c$，阈值区间为空。故 $m_c(x)=(\det x)^c$。 [Lean 源码 · 将常权重主子式化为全行列式幂](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=50#L49)

### L55 weightMinors_add_ite

设集合 $I$ 内的每个权重至少等于集合外的每个权重，且 $c\ge0$。若 $I$ 为空，结论直接成立。否则写 $a=\min_{i\in I}w_i$。向 $I$ 内加 $c$ 时，阈值 $t\le a$ 的选中集合保持。新阈值 $a<t\le a+c$ 选中恰好 $I$，给出 $c$ 份 $\Delta_I(x)$。对其上的新阈值 $t>a+c$，选中集合与原阈值 $t-c$ 相同。以共同的下界写出 L35 的两个有限乘积，这些对应项相消，得到

$$
m_{w+c1_I}(x)=m_w(x)\Delta_I(x)^c .
$$

[Lean 源码 · 以块内最小权重切开阈值并重新编号](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=62#L52)

### L64 weightMinors_ite_eq_zpow

在 L55 令初始权重为零。零权重的主子式函数等于 $1$，故 $m_{c1_I}(x)=\Delta_I(x)^c$。 [Lean 源码 · 从零权重提高指定指标得到单个主子式的幂](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=65#L64)

### L67 weightMinors_diagonal_mul

设对角矩阵 $d=\operatorname{diag}(d_i)$ 每项非零。对任一 $I$，左乘 $d$ 令 $\Delta_I(x)$ 乘 $\prod_{i\in I}d_i$，全行列式同理。用 L35，坐标 $i$ 从全行列式取得指数 $a$，再从阈值 $a<t\le w_i$ 取得 $w_i-a$ 次，合为 $w_i$。所以 $m_w(dx)=(\prod_i d_i^{w_i})m_w(x)$。 [Lean 源码 · 按行缩放各个主子式并收集指数](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=72#L67)

### L76 weightMinors_one

单位矩阵的全行列式和所有主子式均为 $1$，所以 $m_w(I)=1$。 [Lean 源码 · 在单位矩阵计算各权重因子](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=76#L76)

### L78 weightMinors_diagonal

在 L67 取 $x=I$，由 L76 得 $m_w(\operatorname{diag}(d_i))=\prod_i d_i^{w_i}$。 [Lean 源码 · 从左对角乘法公式得到对角值](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=79#L78)

### L82 det_eq_prod_diag_of_blockTriangular

若 $o$ 单射，可按 $o$ 把矩阵同时重排行列。条件 $o_j<o_i\Rightarrow b_{ij}=0$ 使重排后矩阵上三角。其行列式是对角值的积，同时重排行列不改变行列式。 [Lean 源码 · 用次序 $o$ 将矩阵化为普通上三角](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=84#L81)

### L88 IsBorelMatrix.mul

两个上三角矩阵的乘积仍上三角，且行列式是两非零行列式之积。因此可逆上三角矩阵对乘法封闭。 [Lean 源码 · 检查上三角性及非零行列式](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=89#L88)

### L91 IsBorelMatrix.inv

可逆上三角矩阵的逆仍上三角，因为原矩阵逐个保持由每个次序初段的坐标张成的旗标，并在这些有限维子空间上可逆。其逆的行列式是原行列式的倒数，仍非零。 [Lean 源码 · 逆元保持三角性与可逆性](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=92#L91)

### L96 IsBorelMatrix.diag_ne_zero

按单射次序 $o$，L82 把行列式写成对角项之积。行列式非零，故每个对角项非零。 [Lean 源码 · 用非零对角乘积排除零对角项](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=97#L96)

### L99 IsBorelMatrix.mul_apply_diag

在 $(bb')_{ii}=\sum_j b_{ij}b'_{ji}$ 中，若 $j\ne i$，由单射性，$o_j<o_i$ 或 $o_i<o_j$。第一种使 $b_{ij}=0$，第二种使 $b'_{ji}=0$。仅余 $b_{ii}b'_{ii}$。 [Lean 源码 · 在对角项的矩阵乘积中消去其余指标](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=100#L99)

### L102 IsBorelMatrix.inv_apply_diag

对 $b^{-1}b=I$ 使用 L99，得 $(b^{-1})_{ii} b_{ii}=1$。由 L96，这确定 $(b^{-1})_{ii}=b_{ii}^{-1}$。 [Lean 源码 · 读取矩阵乘逆的对角项](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=103#L102)

### L111 fischer_det_inequality

设 $Z=\begin{pmatrix}A&B\\B^*&D\end{pmatrix}$ 半正定。取 $\Theta=\begin{pmatrix}A&2B\\0&D\end{pmatrix}$，则 $\Theta+\Theta^*=2Z$。对半正定矩阵 $2Z$ 与 $\Theta$ 用 Ostrowski–Taussky，得 $|\det(2Z)|\le 2^{m+n}|\det\Theta|$。因 $\Theta$ 块上三角，$\det\Theta=\det A\det D$，约去 $2^{m+n}$ 就是 Fischer 不等式。 [数学证明 · Ostrowski–Taussky 行列式比较](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean#l97-ostrowski_taussky) · [Lean 源码 · 以两倍原矩阵作块三角矩阵的 Hermitian 部分](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=114#L109)

### L116 fischer_inequality

对不交指标集 $I,J$，在 $I\cup J$ 上取主子矩阵，仍半正定。把它重排成以 $I,J$ 为两个块，应用 L111。两个对角子块正是原矩阵在 $I,J$ 上的主子矩阵，故 $\big|\Delta_{I\cup J}(Z)\big|\le|\Delta_I(Z)||\Delta_J(Z)|$。 [Lean 源码 · 取并集主子块并用无交分解重排](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=121#L116)

### L125 hadamard_det_inequality

对维数归纳。零维时空乘积为 $1$。正维时将最后一项分为单坐标块，L111 给出行列式模至多为前一主块的行列式模乘最后一个对角项的模。前一块仍半正定，代入归纳假设即可。 [Lean 源码 · 逐个拆出单坐标块得到 Hadamard 不等式](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=128#L123)

### L132 mem_blockDiagAlg_iff_commute

块对角代数定义为单元素集合 $\{J\}$ 的中心化子，故 $x$ 属于该代数恰当 $Jx=xJ$。 [Lean 源码 · 展开中心化子的成员关系](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=132#L132)

### L134 diagonal_mem_blockDiagAlg

两个对角矩阵的乘积逐坐标相乘，因复数乘法交换，任一对角矩阵都与 $J$ 交换。 [Lean 源码 · 用对角矩阵交换性验证成员关系](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=135#L134)

### L137 blockDiagPart_eq

$JxJ$ 的第 $(i,j)$ 项为 $\varepsilon_i\varepsilon_j x_{ij}$。故 $\frac12(x+JxJ)$ 保留同号坐标的项，将异号项变成零，这就是取块对角部分。 [Lean 源码 · 逐项识别共轭平均与掩码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=138#L137)

### L140 mem_blockDiagAlg

交换关系 $Jx=xJ$ 逐项等价于 $(\varepsilon_i-\varepsilon_j)x_{ij}=0$。同号时自动满足，异号时系数非零，所以它恰要求异号项为零。 [Lean 源码 · 用坐标签名识别块对角代数](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=141#L140)

### L143 mem_blockDiagAlg_one

全正签名没有异号坐标，由 L140，每个矩阵都属于此块对角代数。 [Lean 源码 · 将全正签名的中心化子化为整个矩阵环](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=143#L143)

### L145 blockDiagPart_mem

取块对角部分时异号项已为零，按 L140 得结果属于块对角代数。 [Lean 源码 · 检查取块后的异号项](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=145#L145)

### L147 U.inv_mat

符号酉元满足 $g^*Jg=J$。左乘 $J$ 并用 $J^2=I$，得 $(Jg^*J)g=I$，故 $g^{-1}=Jg^*J$。 [Lean 源码 · 从酉型等式读取逆矩阵](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=148#L147)

### L150 maxCompactU.coe_inv

$K$ 中的矩阵还满足普通酉条件 $k^*k=I$，故 $k^{-1}=k^*$。 [Lean 源码 · 在最大紧群内用普通酉性求逆](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=151#L150)

### L153 mem_maxCompactU

对 $g\in U(J)$，由 L147，普通酉条件 $g^{-1}=g^*$ 等价于 $Jg^*J=g^*$。用 $J^*=J$、$J^2=I$，再取共轭转置，等价于 $gJ=Jg$。因此 $g\in K$ 当且仅当底层矩阵按签名分块。 [Lean 源码 · 将两种酉性条件化为与符号矩阵交换](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=155#L153)

### L157 fderiv_eq_on_blockDiagAlg

设 $\Phi$ 在 $I$ 的复导数为 $D$，$\phi$ 为复线性映射，且两者在最大紧群的指数方向上给出相同的曲线导数。任取按签名分块的 $x$。它可写成 $x=A+iB$，其中 $A=(x-x^*)/2$、$B=(x+x^*)/(2i)$ 为同样分块的斜 Hermitian 矩阵。

这两矩阵与 $J$ 交换，因而它们的实指数曲线在 $K$ 中。在 $t=0$ 对 $\Phi(\exp(tA))$ 用链式法则，给出 $D(A)=\phi(A)$，同理 $D(B)=\phi(B)$。复线性遂给出 $D(x)=\phi(x)$。 [Lean 源码 · 将块对角方向分解成紧 Lie 代数及其 $i$ 倍](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=162#L157)

### L166 diagTorusK

以单位圆值 $t_i$ 作为对角项得到普通酉矩阵。它与 $J$ 交换，也保持符号型，因此可视为最大紧群的元素。 [Lean 源码 · 将对角环面嵌入最大紧群](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=167#L164)

### L169 continuous_diagTorus

对角环面映射的每个矩阵项是坐标投影或常数零，故矩阵值连续。酉群带底层矩阵诱导的拓扑，因而作为酉群值映射也连续。 [Lean 源码 · 由矩阵坐标连续性得到群值连续性](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=170#L169)

### L172 最大紧群的 Haar 概率测度

$\operatorname{haarK}$ 以整个紧群为归一化集。由 `haarMeasure_self`，全群测度为 $1$，所以它是概率测度。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source#L172)

### L174 派生实例 L174

$\operatorname{haarK}$ 就是以全紧群归一化的左 Haar 测度，直接继承 Haar 性。任取一个右平移，推前测度依然左不变，因为左右平移交换，且全群测度仍为 $1$。由紧群上归一化 Haar 测度的唯一性，该推前测度等于原测度，故右平移不变。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source#L174)

### L178 blockDiagPart_of_mem

若 $x$ 已按签名分块，异号位置已经为零，保留同号部分的算子返回 $x$ 自身。 [Lean 源码 · 对块对角矩阵读取投影值](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=178#L178)

### L180 blockDiagPart_mul

记 $P(y)=\tfrac12(y+JyJ)$。若 $xJ=Jx$，则 $JxyJ=xJyJ$，故 $P(xy)=xP(y)$。同理 $JyxJ=JyJx$，所以 $P(yx)=P(y)x$。 [Lean 源码 · 用与符号矩阵交换性将因子移出投影](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=182#L180)

### L184 blockDiagAlg.inv_mem

若 $xJ=Jx$ 且 $x$ 可逆，左右乘 $x^{-1}$ 可得 $x^{-1}J=Jx^{-1}$。奇异时 Lean 的总矩阵逆取零，零也在该代数中。 [Lean 源码 · 与符号矩阵的交换关系保持逆幂](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=185#L184)

### L196 exists_polar

设 $g\in U(J)$，取正定矩阵 $H=g^*g$。由 $Jg^*J=g^{-1}$ 和 $JgJ=(g^*)^{-1}$，

$$
JHJ=g^{-1}(g^*)^{-1}=H^{-1}.
$$

对 $H$ 用正定矩阵的函数演算，令 $L=\log H$。$L=L^*$，且 $JLJ=\log(H^{-1})=-L$。故 $L^*J+JL=0$，属符号酉 Lie 代数。取 $z=\exp(L/2)$，则 $z$ 正定、$z^2=H$，且 $z$ 属于 $U(J)$ 并来自指数映射。

置 $k=gz^{-1}$，它属于 $U(J)$，同时 $k^*k=z^{-1}Hz^{-1}=I$。所以 $k\in K$，得到 $g=kz$，其中正定因子已写成单个指数。 [Lean 源码 · 用正定对数构造正因子并证明剩余因子紧](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=205#L194)

### L207 Matrix.IsAccretive.setOf_mem_nhds

若 $z+z^*$ 正定，则其最小特征值为正，因而 Hermitian 实部在足够小的算子范数摄动后仍正定。映射 $z\mapsto z+z^*$ 连续，故增生性在 $z$ 的某个邻域成立。空指标情形条件自动成立。 [Lean 源码 · 用正谱条件在邻域内保持正定](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=211#L207)

### L213 Matrix.IsAccretive.weightMinors_ne_zero

增生矩阵 $z$ 的任意主子块仍增生，因为 $z+z^*$ 的主子块正定。故 $z$ 的全行列式和各主子式都非零。权重主子式的每个商因子非零，有限支撑乘积也非零。 [数学证明 · 增生矩阵的行列式非零](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean#l23-matrixisaccretivedet_ne_zero) · [Lean 源码 · 对每个主子矩阵应用非零性](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=215#L213)

### L217 Matrix.IsAccretive.conjTranspose_mul_mul

若 $k$ 可逆，$k^*zk$ 的 Hermitian 实部为 $k^*(z+z^*)k$。对非零 $v$，$kv\ne0$，故其二次型严格正。于是合同变换后仍增生。 [Lean 源码 · 用可逆矩阵合同保持正定实部](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=219#L217)

### L221 Matrix.IsAccretive.det_ne_zero_and_inv_mul

设 $A=k^{-1}z$ 增生。由 $\det A\ne0$，$k$、$z$ 均可逆，且 $A^{-1}=z^{-1}k$。合同变换给出

$$
(A^{-1})^*(A+A^*)A^{-1}=(A^{-1})^*+A^{-1},
$$

所以 $A^{-1}$ 仍增生。 [Lean 源码 · 用逆矩阵的合同变换得到反向乘积的增生性](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=223#L221)

### L225 isAccretive_blockDiagPart_inv_mul

设 $B$ 为 $g$ 的签名块对角部分。L137 和 L147 给出 $B=(g+JgJ)/2=(g+(g^{-1})^*)/2$，从而 $g^{-1}B=(I+g^{-1}(g^{-1})^*)/2$ 正定。将 L221 应用于 $g^{-1}B$，得 $\det B\ne0$，且 $B^{-1}g$ 增生。 [Lean 源码 · 将酉元与其块对角部分的商化为正定矩阵的逆](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=228#L225)

### L230 exists_expU_eq_maxCompactU

设 $k\in K$。它是普通酉矩阵，并按签名分块。对每个块作酉谱分解，所有特征值在单位圆上。将特征值 $\lambda$ 替换为 $i\arg\lambda$，再用同一谱分解还原矩阵，得到斜 Hermitian 的块对角矩阵 $X$。因为它与 $J$ 交换，$X$ 也是符号酉 Lie 代数的元素。由 $e^{i\arg\lambda}=\lambda$，得 $\exp_U X=k$。 [Lean 源码 · 通过有限谱上的辐角函数构造紧酉元的对数](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=237#L230)

### L239 exists_eq_expU_mul_expU

用 L196 写 $g=kz$，其中 $z$ 已是 Lie 代数元素的指数。L230 又将 $k$ 写成一个指数，所以任意 $g\in U(J)$ 都是两个这样的指数相乘。 [Lean 源码 · 将紧因子和正定因子各写成指数](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean&view=source&end=240#L239)
