# $Y_j$ 上的逐级提升、层变换和分次

从 $Y_j$ 到 $Y_{j+1}$ 的有限 datum 是标准列嵌入在剩余环上的指示函数。逐次提升后，块上三角矩阵的作用可拆成起点形式上的作用与各新增对角块的字符。这给出最后一级代数形式的层与字符。

### L23 Data.inclY

$Y_{j+1}$ 的指标来自 $Y_j$ 指标与次一块指标的直和。从 $Y_j$ 到 $Y_{j+1}$ 的指标嵌入就是直和的第一个包含。[Lean 源码 · 定义](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=23#L22)

### L25 Data.liftTamePart_eq_of_mem_Q

若 $w$ 属于扭转位点 $Q$，所选位点与 $Q$ 的不相交性保证基础提升字符在 $w$ 的因子为 $1$。展开驯分量，只留下 $\vartheta$ 在 $w$ 的分量。[Lean 源码 · 证明](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=26#L25)

### L30 Data.levelY

取 $Y_j$ 的有限格稳定子，在 $g_0,g_1$ 上的所选位点和 $Q$ 的所有位点同时要求剩余矩阵等于单位阵。所得主同余层记为 $\mathrm{levelY}(\vartheta,j)$。[Lean 源码 · 定义](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=30#L28)

### L32 Data.levelY_le_chosenLevel

属于 $\mathrm{levelY}$ 的元素在联合位点族上约化为单位阵。把约化族限制到所选位点的直和分量即可得到 $\mathrm{chosenLevel}$ 的条件。[Lean 源码 · 证明](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=33#L32)

### L37 Data.upsilonY

在联合模数 $\mathfrak m(\vartheta,1)$ 下，把 L23 的指标嵌入写为矩阵 $(I;0)$，取该矩阵的单点指示函数。由真空 datum 构造把它变成 $\operatorname{Hom}(Y_j,Y_{j+1})$ 的有限 Weil datum。[Lean 源码 · 定义](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=38#L35)

### L42 Data.thetaKernelY

令 $\nu=\mu_{j+1}^0\vartheta^{j+1}$ 为第 $j+1$ 级链字符。按照 $Y_j,Y_{j+1}$ 的两个秩，分别把 $\nu$ 乘以相应的 $\upsilon^{\lfloor \mathrm{rank}/2\rfloor}$。将这对字符用于两个空间的 Theta 核。[Lean 源码 · 定义](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=43#L40)

### L47 Data.liftTame

取第 $j+1$ 个基础提升字符与扭转幂 $\vartheta^{j+1}$ 相乘后的残余域字符族。[Lean 源码 · 定义](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=47#L45)

### L52 Data.thetaKernelY_omega_upsilonY

设两个整群元素约化为 $g,g'$，且逐位点满足 $g'I_{\mathrm{incl}}=I_{\mathrm{incl}}g$。在剩余矩阵上的 Weil 作用将指示函数的支撑移到 $g'I_{\mathrm{incl}}g^{-1}$，这个矩阵仍是 $I_{\mathrm{incl}}$。该等式在模数下由各位点约化的矩阵外延性给出。因此作用只留下定向的行列式字符，前一群提供逆因子、后一群提供正因子，乘积为

$$
\prod_w\frac{\psi_w(\det g'_w)}{\psi_w(\det g_w)},
\qquad \psi_w=\mathrm{liftTame}(\vartheta,j)_w.
$$

秩扭转的一维字符在这些整行列式上的驯分量平凡，所以标量只取上述字符。乘回原有限 datum 得所求等式。[Lean 源码 · 证明](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=62#L49)

### L66 blockNumber

原块 $R$ 编号为 $0$。每增添一块 $T$，已有指标的编号沿 $\operatorname{Fin}(j+1)$ 的标准嵌入保留，新块统一取末编号 $j+1$。[Lean 源码 · 定义](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=67#L64)

### L69 blockNumber_eq_zero

对附加块数归纳。零块时所有指标都来自原块，编号为零。增加一块时，新块末编号为正，旧块编号为零当且仅当它原先为零。归纳假设识别出恰为原块指标的像。[Lean 源码 · 证明](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=70#L69)

### L72 Data.instNonemptyY

$Y_j$ 的原块指标集已有元素，将它沿第一块嵌入送入 $Y_j$，得到所需非空性。[Lean 源码 · 实例](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source#L72)

### L76 Data.FormY

用 $Y_j$ 的符号和 $\mathrm{paramY}(j)$ 形成型核，取相应的自守形式空间，配备 Petersson 内积。[Lean 源码 · 定义](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=76#L74)

### L80 Data.datumY

把第 $j+1$ 条边的联合调和多项式送成无穷位多项式向量，与 L37 的有限 datum 一起装入积分提升所用的数据空间。[Lean 源码 · 定义](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=81#L78)

### L86 Data.isArrow_datumY

若 $j<D.m$，相邻节点的参数对应给出该边的联合调和条件。结合 L37 有限 datum 的性质，应用联合调和数据的箭头定理。得到向上提升把 $Y_j$ 的型空间送到 $Y_{j+1}$，交换两侧后下降把 $Y_{j+1}$ 的共轭型送到 $Y_j$ 的共轭型。箭头条件同时提供核的适度增长与相应的快速衰减性质。[Lean 源码 · 证明](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=89#L83)

### L93 Data.liftY

用第 $j+1$ 条边的核和 datum 取型空间之间的 Theta 提升，再乘 $[K_0:\mathrm{levelY}(\vartheta,j)]$。此指标对应把测度归一到所用的主同余层。[Lean 源码 · 定义](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=94#L91)

### L98 Data.lastResLevel

在联合位点的剩余群中，逐位点要求矩阵相对于 L66 的块编号为上三角。对 $g$ 的所选位点另要求矩阵等于单位阵。在 $Q$ 上只保留块上三角条件。[Lean 源码 · 定义](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=99#L96)

### L103 Data.liftChainY

将 $Y_0$ 的主层形式嵌入其型空间，再依次复合前 $j$ 个 L93 的提升。$j=0$ 时没有提升，所得是原包含映射。[Lean 源码 · 定义](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=104#L101)

### L107 Data.ι

取到 $Y_{D.m}$ 的整条提升链。最后空间为标准正定型，用其参数对应的型空间与代数形式空间的同构，将提升结果写成代数形式。[代数形式同构](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FAlgebraicForms.lean#l71-spacetoalgform) · [Lean 源码 · 定义](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=107#L106)

### L111 Data.algFormRep_iota

设 $k$ 的联合剩余矩阵 $g$ 为块上三角，原块在所选位点上的值为 $s$。将最终代数形式表示沿相应同构换回型空间的平移作用。证明按提升次数归纳，零级归结为原块上的剩余表示。

在最后一条边，把 $g$ 的左上块取为上一级的剩余矩阵 $g_0$。块上三角使 $gI_{\mathrm{incl}}=I_{\mathrm{incl}}g_0$。因为 $\det(g)=\det(g_0)\det(g_{\mathrm{last}})$ 且 $\det(g)$ 可逆，两个对角行列式都可逆，故 $g_0$ 可提升到上一级整群。L52 的支撑变换结果和提升等变性将 $k$ 的作用移到 $g_0$ 的提升上，并提出最后一块的字符 $\psi_w(\det(g_w)_{\mathrm{last,last}})$。在左上块使用归纳假设，将所有新增块的因子相乘，得到

$$
k\cdot\iota_\vartheta(y)=
\left(\prod_w\prod_{l\ge1}\psi_{l,w}(\det(g_{w,ll}))\right)
\iota_\vartheta(s\cdot y).
$$

行列式在块指标重编号下不变，故最后一级公式使用原先的最后空间编号。[Lean 源码 · 归纳与行列式比](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=131#L109)

### L135 Data.lastLevelChar

块上三角矩阵相乘时，各对角块分别相乘。取每个新增块的行列式并应用其剩余域驯字符，得到一个乘法映射。对所有联合位点与所有新增块取乘积，定义最后层字符。[Lean 源码 · 定义](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=137#L133)

### L141 Data.iotaAtLevel

对属于 L98 的剩余矩阵，所选位点的原块为单位阵。把 $s=1$ 代入 L111，$\iota_\vartheta(y)$ 在整层作用下只乘 L135 的字符。因此可以把 $\iota_\vartheta$ 的值域限制在对应层与字符的代数形式空间。[Lean 源码 · 证明](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=145#L139)

### L149 Data.groupLift

对每个所选位点将 $s$ 嵌入第一块，并令其余块为单位阵。在 $Q$ 的全部位点取单位阵。对所得剩余群元素选择整提升，即得 $\mathrm{groupLift}(\vartheta,s)$。[Lean 源码 · 定义](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=150#L147)

### L154 Data.iota_principalRep

L149 的约化矩阵为块对角，且每个新增对角块是单位阵。把它用于 L111，所有驯字符因子均取 $1$，原块的系数仍是 $s$。于是 $\iota_\vartheta(s\cdot y)$ 等于用 $\mathrm{groupLift}(\vartheta,s)$ 平移 $\iota_\vartheta(y)$。[Lean 源码 · 证明](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=161#L152)

### L163 card_parabolic_blockNumber

对新增块数 $j$ 归纳。零块时抛物群为 $\mathrm{GL}(R_0)$，且没有自由非对角条目。新增第 $j+1$ 块后，上三角矩阵可唯一写成 $\begin{pmatrix}A&B\\0&D\end{pmatrix}$。可逆性等价于两个对角块可逆，因为行列式为 $\det A\det D$，乘积为单位当且仅当两因子为单位。原块矩阵 $A$ 属于上一级抛物群，$D\in\mathrm{GL}(T)$，而 $B$ 的每个条目任取。由这个双射，群阶乘以 $\#\mathrm{GL}(T)\,(\#R)^{|T||\mathrm{BlockIndex}(R_0,T,j)|}$。迭代得到 $\#\mathrm{GL}(R_0)(\#\mathrm{GL}(T))^j(\#R)^k$，其中 $k$ 是所有自由非对角位置的总数。Lean 用自然基数写这条公式。[Lean 源码 · 证明](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=173#L163)

### L175 LevelPlaces.ker_reductionK₀_eq

联合模数取一次幂时，模数剩余矩阵由各所选位点和扭转位点的剩余矩阵决定。位点互素给出这一外延性。于是整体约化为 $I$ 当且仅当每个分量均为 $I$，两个约化同态的核相同。[Lean 源码 · 证明](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=177#L175)

### L179 LevelPlaces.card_levelModulus_resRing

剩余环的阶等于模数理想的绝对范数。范数对理想乘积相乘。所选位点每个出现 $e$ 次，扭转位点各出现一次，所以结果是 $(\prod_i q_{\mathrm{chosen},i})^e\prod_j q_{\mathrm{twist},j}$。[Lean 源码 · 证明](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=181#L179)

### L183 LevelPlaces.card_GL_levelModulus

由 L175，主同余层是整体约化同态的核。整体约化满射到模数剩余环上的一般线性群。取核的指数，得到该有限群的阶，恰是 $\mathrm{stdLevelIndex}$。[Lean 源码 · 证明](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=185#L183)

### L193 Data.gradingY

对 $k\le 2\varrho+1$，指定 $Y_k$ 的基编号为 $X_k$ 的基加上剩余的串指标。空间的构造给出相同编号下的分次 Gram 矩阵，给常数 $c=-(j_{\mathrm{Weil}}g\varpi)^{-1}$，其中 $g=g_0g_1$、$\varpi$ 生成 different 理想。因各因子非零且 $j_{\mathrm{Weil}}\varpi$ 在共轭下固定，$c$ 非零且共轭固定，符合分次数据要求。[Lean 源码 · 定义](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=196#L191)

### L200 Data.lastGrading

当 $M=D.m$ 时，将 $Y_M$ 的指标沿末端双射全部放入零级块。此时串长为零，空间为标准型，分次矩阵就是标准 Gram 矩阵。可把分次常数取为 $1$。[Lean 源码 · 定义](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=202#L198)

### L206 Data.pairEvalY

考察相邻两箭头 $Y_{2i}\to Y_{2i+1}\to Y_{2i+2}$。若 $i<\varrho$，用三处 L193 的分次，并将中间型箭头对的有限评价作为结果。若 $i=\varrho$，最后一处换用 L200，并用 $\pi\bar\pi=N$ 取得末端型箭头对的前提。若 $i>\varrho$ 则取零映射。[Lean 源码 · 定义](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=209#L204)

### L212 Data.cutBound

记 $g=g_0g_1$，$f$ 为无限位数，$n_m=\mathrm n(D.m)$。截断参数定义为 $g^{fn_m^2}$。[Lean 源码 · 定义](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=212#L211)

### L216 Data.translatedUpsilon

给定所有 $Y_k$ 的有限阿代尔群元 $y_k$，对 L37 的 datum 施以第 $k+1$ 级链字符扭转下的有限 Weil 作用，使用对应的端点对 $(y_k,y_{k+1})$。[Lean 源码 · 定义](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=217#L214)

### L221 Data.evaluatedDatum

取相邻两箭头经 L216 平移后的有限 datum，组成箭头乘积，再送入 L206 的第 $i$ 个有限评价映射。[Lean 源码 · 定义](/?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean&view=source&end=222#L219)
