# 局部完备化与有限阿代尔中的有理逼近

记 $\mathcal O_E$ 为数域 $E$ 的整数环，$E_w,\mathcal O_w$ 分别为有限位 $w$ 的完备化和整数环。有限阿代尔 $\mathbb A_{E,f}$ 是这些完备化相对于 $\mathcal O_w$ 的限制积，$\widehat{\mathcal O}_E$ 是处处为整的分量构成的子环。

扩张和共轭在有限位的映射都来自数域嵌入在完备化上的延拓。 [数学证明 · 完备化之间的映射与赋值](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean#l155-locmap)

## 局部整元和剩余域

### L19 residue_eq_iff_valuation_sub_lt_one

赋值整数环的剩余域是模其极大理想的商。两元素的剩余类相等当且仅当差属于极大理想，而这一理想恰由赋值严格小于一的元素组成。 [Lean 源码 · 展开剩余类相等与极大理想判据](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=21#L17)

### L23 algebraMap_ResField_eq_zero

全局整元在 $w$ 的剩余域像为零，等价于其局部像的赋值小于一。对角嵌入保持该有限位的赋值，而对全局整元，赋值小于一正是属于对应素理想 $w$ 的条件。 [Lean 源码 · 把剩余类为零搬回全局素理想](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=24#L23)

### L26 isOpen_v_lt

赋值映射连续，赋值空间中小于给定 $\gamma$ 的集合开，所以满足 $v(x)<\gamma$ 的局部元素构成开集。 [Lean 源码 · 取连续赋值的严格下水平集](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source#L26)

### L28 exists_int_approx

给定局部整元 $x$ 与误差尺度 $\exp(n)$。完备化的稠密性给出 $y\in E$，其像同时在 $x$ 的给定开球和 $\mathcal O_w$ 中。因 $y$ 在 $w$ 处整，可在对应素理想的局部化中写为 $a/b$，其中 $a,b\in\mathcal O_E$ 且 $b$ 不落在该素理想。对足够高的素理想幂，$b$ 模该幂可逆，故可以用一个全局整元代表 $a/b$ 在该有限商中的值。取得的全局整元 $z$ 与 $y$ 之差的赋值小于 $\exp(n)$。由非阿基米德三角不等式，$z$ 与 $x$ 的差也满足同一界。 [Lean 源码 · 先从完备化逼近到局部为整的数域元，再逼近为全局整元](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=32#L28)

### L34 algebraMap_ResField_surjective

取任一剩余类的局部整数代表。用整元逼近取一全局整数，使二者之差的赋值小于一。它们具有同一剩余类。因此全局整数环到剩余域的映射满射。 [Lean 源码 · 取误差阈值一并比较剩余类](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=35#L34)

### L37 card_ResField

上述满映射的核是全局素理想 $w$。由商环同构定理，局部剩余域同构于 $\mathcal O_E/w$，故基数为 $q_w$。 [Lean 源码 · 用核和满射构造剩余域的商环同构](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=38#L37)

### L40 instFiniteResField

$q_w$ 是素理想的有限且正的绝对范数。已经算出局部剩余域的基数为 $q_w$，所以该剩余域有限。 [Lean 源码 · 由已算出的非零有限基数获得有限性](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=41#L40)

### L43 局部域的闭有界集紧

$E_w$ 是完备的离散赋值域，且剩余域有限。闭赋值球可按极大理想的各层有限商细分，所以全有界，又因闭而完备，故紧。这给出局部域的 proper 空间结构。 [Lean 源码 · 对完备离散赋值域应用有限剩余域的紧性判据](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=45#L43)

### L47 compactSpace_LocInt

局部整数环是以零为中心、赋值至多一的闭有界球。因此由局部域的紧性判据，它本身是紧空间。 [Lean 源码 · 以局部整数环应用 proper 空间的紧性](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=48#L47)

### L50 isCompact_LocInt

将紧的局部整数环经包含映射送入局部域，连续像仍紧。因此它作为环境局部域的子集是紧的。 [Lean 源码 · 把子类型的紧性换成集合的紧性](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=51#L50)

### L53 局部域的特征为零

局部域含有 $\mathbb Q$ 的域嵌入。非零整数在 $\mathbb Q$ 中非零，在局部域中也非零，故特征为零。源码使用 `algebraRat.charZero`。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source#L53)

### L55 派生实例 L55

各位局部域 $E_w$ 是赋值完备化，完备度量来自其离散赋值。数域 $E$ 在 $E_w$ 中稠密，又是 $\mathbb Q$ 上有限维空间，故可数。于是 $E_w$ 在该度量下完备且可分，具有 `PolishSpace` 结构。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source#L55)

### L57 数域可数

有限维数域可通过一组基坐标单射到有限个有理数的乘积。后者可数，因此数域可数。 [Lean 源码 · 用数域基的坐标单射证明可数](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source#L57)

### L59 有限位可数

每个有限位由对应的非零素理想唯一确定。对每个给定的绝对范数，具有这个范数的整理想有限。因此有限位是以自然数范数为指标的可数个有限集合之并。 [Lean 源码 · 用理想范数的有限纤维得到可数性](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=60#L59)

### L62 各位整数环为开集

在离散赋值拓扑下，赋值至多一等价于赋值严格小于大于一的最小赋值。这是开条件，所以每个 $\mathcal O_w$ 都开。源码对每个位应用 `isOpen_integer`。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source#L62)

## 整阿代尔和拓扑基

### L64 派生实例 L64

有限阿代尔按 $\mathcal O_w$ 取限制积。若两个元素不同，某一坐标不同，由连续坐标投影和局部域的 Hausdorff 性可将它们分开，因而特别满足 $T_0$。给定一个有限阿代尔，取有限集包含它所有的非整坐标。在这些坐标选紧邻域，其余坐标取紧开集 $\mathcal O_w$。积是该点的紧邻域，故有限阿代尔局部紧。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source#L64)

### L66 isCompact_Ô

$\widehat{\mathcal O}_E$ 是各 $\mathcal O_w$ 的乘积在限制积中的像。每个因子紧，乘积由 Tychonoff 定理紧，结构映射连续，所以像紧。 [Lean 源码 · 把整阿代尔识别为局部紧整数环乘积的像](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=68#L66)

### L70 isOpen_Ô

限制积拓扑的基本开集允许在有限多个位选开条件，并在其余位指定局部整数环。取额外指定的位为空，得到处处为整的开集 $\widehat{\mathcal O}_E$。 [Lean 源码 · 用限制积的基本开集证明整阿代尔开](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source#L70)

### L72 continuous_evalAt

限制积中的每个坐标投影连续，所以取 $w$ 分量的映射 $\operatorname{eval}_w$ 连续。 [Lean 源码 · 应用限制积坐标投影的连续性](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source#L72)

### L74 continuous_singleAdele

将 $x\in E_w$ 放在一个位，其他位全部置零。这个映射的像落在只允许位 $w$ 非整的限制积片内。在该片的乘积拓扑中，一个分量是恒等，其余为常值，因此连续。 [Lean 源码 · 在只放开一个坐标的限制积片上验证连续性](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=76#L74)

### L78 algebraMap_mem_Ô

数域元素的对角像落入整阿代尔，等价于它在每个有限位都整。整数环是各有限位赋值环在 $E$ 中的交，所以这等价于它是代数整数。 [Lean 源码 · 用所有有限位的整性刻画全局整元](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=79#L78)

### L81 coe_mem_Ô

$a\in\mathcal O_E$ 本身是代数整数，因此由上一条，其对角像在 $\widehat{\mathcal O}_E$。 [Lean 源码 · 将全局整性代入等价条件](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source#L81)

### L83 isUnit_natCast_finAdele

非零自然数在特征零的域 $E$ 中可逆。对角环同态保持单位及其逆，所以该自然数在有限阿代尔环中仍是单位。 [Lean 源码 · 将数域中的单位映入有限阿代尔](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=84#L83)

### L89 exists_natCast_smul_mem_of_isCompact

设 $K$ 是有限阿代尔模中的紧集，$U$ 是零的邻域。由作用连续与紧性，可取有限阿代尔环中零的邻域 $W$，使 $W$ 的每个元素都把整个 $K$ 缩入 $U$。在紧加法群 $\widehat{\mathcal O}_E$ 内，正整数倍 $n\cdot1$ 会任意接近零。具体地，取小邻域 $V$ 使 $V-V\subseteq W$，用有限个 $V$ 的平移覆盖整阿代尔。序列 $n\cdot1$ 中有两项落入同一片，故它们的正整数指标差给出在 $W$ 中的自然数 $N\ne0$。因此 $NK\subseteq U$。 [Lean 源码 · 用紧集的一致连续性与紧加法群的整数倍回归](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=93#L86)

### L95 mem_nhds_zero_finAdele_iff

若 $U$ 是零邻域，对紧集 $\widehat{\mathcal O}_E$ 应用上一条，得到 $N\widehat{\mathcal O}_E\subseteq U$。反过来，$N$ 非零所以乘它是环上的同胚，将开集 $\widehat{\mathcal O}_E$ 送成包含零的开集。故包含该倍数格的 $U$ 是零邻域。 [Lean 源码 · 用非零整数的可逆性验证倍数格为开邻域](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=97#L95)

### L99 exists_forall_mul_mem_Ô

有限族阿代尔的值域是紧集。对这个紧集与零邻域 $\widehat{\mathcal O}_E$ 使用整数倍缩小引理，得到同一个非零整数 $N$，使每个 $N x_i$ 都是整有限阿代尔。 [Lean 源码 · 对有限值域应用紧集缩放引理](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=101#L99)

### L103 finAdele_mul_apply

有限阿代尔的乘法由各位相乘定义，因此 $(xy)_w=x_wy_w$。 [Lean 源码 · 展开限制积中的逐位乘法](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source#L103)

### L107 exists_eq_mul_iff_v_le

若 $x=cy$ 且 $y$ 处处整，则每个位 $v(x_w)=v(c_w)v(y_w)\le v(c_w)$。反之，若这些不等式成立，在 $c_w\ne0$ 的地方取 $y_w=x_w/c_w$，其赋值至多一。如果 $c_w=0$，不等式迫使 $x_w=0$，可取 $y_w=0$。这些整坐标构成整有限阿代尔 $y$，逐位满足 $x=cy$。 [Lean 源码 · 逐位选整商，再组成限制积元素](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=110#L105)

### L112 整阿代尔的整数环代数结构

全局整数环的对角映射落在整阿代尔内，可把值域限制到该子环。所得环同态给出 $\mathcal O_E$ 在 $\widehat{\mathcal O}_E$ 上的代数结构。 [Lean 源码 · 限制对角映射的值域后构造代数实例](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source#L112)

### L114 coe_algebraMap_Ô

将上述代数映射的值再忘回有限阿代尔全环，得到原来的对角嵌入。 [Lean 源码 · 忘掉整性子类型](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source#L114)

## 强逼近及共轭

### L118 exists_dvd_sub_algebraMap

给定非零 $a\in\mathcal O_E$ 与 $x\in\widehat{\mathcal O}_E$。对每个整除 $(a)$ 的素理想 $\mathfrak p$，记其在 $(a)$ 中的指数为 $e_{\mathfrak p}$。用局部整元逼近选 $c_{\mathfrak p}\in\mathcal O_E$，使 $c_{\mathfrak p}-x_{\mathfrak p}$ 的赋值至多为 $v_{\mathfrak p}(a)$。有限个不同素理想的幂两两互素，故由中国剩余定理可取 $b\in\mathcal O_E$，使各处均有 $b\equiv c_{\mathfrak p}\pmod{\mathfrak p^{e_{\mathfrak p}}}$。模数中的素理想幂指数与主理想中的指数相同，因此同余式给出 $v_{\mathfrak p}(b-c_{\mathfrak p})\le v_{\mathfrak p}(a)$。再用超度量不等式，得到 $v_{\mathfrak p}(b-x_{\mathfrak p})\le v_{\mathfrak p}(a)$。在其余位，$a$ 是单位，$b$ 和 $x$ 都整，同样满足所需不等式。由逐位整除判据，$a$ 在整阿代尔中整除 $b-x$。 [局部整元可由全局整元逼近的证明](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l28-exists_int_approx) · [整阿代尔的逐位整除判据及证明](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l107-exists_eq_mul_iff_v_le) · [Lean 源码 · 选局部逼近、应用中国剩余定理并检查每一处的赋值](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=127#L116)

### L129 dense_Ô

任一整阿代尔 $x$ 的邻域都包含某个 $x+N\widehat{\mathcal O}_E$。上一条对 $a=N$ 给出一个全局整元在这个陪集里。所以全局整数在整阿代尔中稠密。 [Lean 源码 · 以自然数倍整格为邻域基并用同余逼近](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=132#L129)

### L134 denseRange_algebraMap_finAdele

给定任一有限阿代尔 $x$，先取非零整数 $N$ 使 $Nx$ 整。整阿代尔中的全局整数稠密，因此 $Nx$ 可由全局整数逼近。乘 $N^{-1}$ 是同胚，将这些逼近搬回 $x$ 的邻域，并使整元变为数域元素。于是 $E$ 的对角像在全体有限阿代尔中稠密。 [Lean 源码 · 先清分母再将整部稠密性缩放回来](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=136#L134)

### L138 exists_sub_mem_Ô

$x+\widehat{\mathcal O}_E$ 是包含 $x$ 的开集。由数域的稠密性选 $a\in E$ 落入其中。于是差 $x-a$ 是整有限阿代尔。 [Lean 源码 · 在整环的开陪集中选有理点](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=139#L138)

### L146 有限阿代尔的 Polish 结构

数域可数而在有限阿代尔中稠密，得到可分性。整阿代尔是开子群，在零处的邻域拓扑来自可数个局部整数环的乘积，因此有可数的邻域基。有限阿代尔是局部紧 Hausdorff 交换拓扑群，其相容的平移一致结构完备。结合可数邻域基与可分性，即得 Polish 结构。 [Lean 源码 · 用稠密可数集和整部上的可数一致结构得到 Polish 空间](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=148#L141)

### L150 有限阿代尔环的共轭

将 CM 域的共轭逐位延拓到局部完备化，同时对换共轭位，得到有限阿代尔上的连续环映射。其平方在稠密的对角数域上为恒等。由连续性和 Hausdorff 性，它的平方在全环为恒等，故给出环的共轭对合。 [Lean 源码 · 由域共轭延拓并用稠密性证明平方为恒等](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source&end=151#L150)

### L153 finAdele_star_apply

取共轭后的 $w$ 分量，先取原阿代尔在共轭位 $\bar w$ 的分量，再由局部共轭同构把它送到 $E_w$。这就是有限阿代尔共轭的逐位公式。 [Lean 源码 · 展开共轭在一个位上的定义](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source#L153)

### L155 有限阿代尔共轭连续

共轭置换有限位，局部共轭同构连续且保持整环。因而它保留限制积的基本开条件，并逐位连续。 [Lean 源码 · 应用有限阿代尔映射延拓的连续性](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source#L155)

### L157 star_algebraMap_finAdele

局部共轭的定义延拓了数域共轭。所以先对角嵌入有限阿代尔再共轭，与先在数域中共轭再嵌入一致。 [Lean 源码 · 用延拓映射对数域的相容性](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source#L157)

### L159 star_toAdele

有限位已由上一条保持对角嵌入。无穷位上，CM 共轭在每个选定的复嵌入下是普通复共轭。两组坐标都相容，所以全阿代尔对角嵌入也相容。 [Lean 源码 · 逐一检查无穷部分与有限部分的共轭](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source#L159)

### L161 star_mem_Ô

若每个位的分量都整，共轭置换这些位后，各分量仍由局部共轭同构送入相应整数环。因此 $\widehat{\mathcal O}_E$ 稳定于共轭。 [Lean 源码 · 用逐位共轭公式检查全部局部整性](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean&view=source#L161)
