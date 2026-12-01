# 有限 Schwartz–Bruhat 函数与阿代尔 Heisenberg 分解

以下用 $e_S$ 表示有限阿代尔环中在 $S$ 上等于 $1$、其余处为 $0$ 的坐标投影。写 $\mathcal O=\widehat{\mathcal O}_E$，$K=\mathcal O^n$。 [有限整盒的定义](#l28-integralbox "从这组定义或引理的第一条中文小节开始")

### L28 integralBox

在有限向量空间中，将整格 $K$ 沿 $x\mapsto e_Sx$ 取原像。这个加法子群由在 $S$ 的每个位点都整的有限向量组成。 [Lean 源码 · 取坐标投影下的整格原像](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=28#L27)

### L32 boxIndicator

定义 $1_S(x)$ 为上述整盒的复值指示函数，整盒内取 $1$，其余处取 $0$。 [Lean 源码 · 定义整盒指示函数](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=32#L30)

### L38 IsSchwartzBruhat

有限函数 $\Psi$ 在 $S$ 上是 Schwartz–Bruhat，若它只依赖 $e_Sx$，局部常值，且所有非零点的 $S$ 投影落在同一个紧集中。 [Lean 源码 · 局部函数的三个条件](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=41#L36)

### L45 detOn

对有限可逆矩阵 $g$，留下 $S$ 内的矩阵分量，外部改成单位矩阵。取行列式并嵌入全阿代尔的有限部分，得到 $\det_Sg$。该过程保乘法。 [Lean 源码 · 截取矩阵分量后取行列式](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=46#L43)

### L50 cosetIndicator

给定有限 idèle $t$ 与中心 $z$，定义 $x\mapsto1_S(t^{-1}(x-z))$。它表示平移 $z$、尺度为 $t$ 的整盒陪集。 [Lean 源码 · 对整盒作平移与伸缩](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=50#L48)

### L55 boxIndicator_apply

在 $x$ 处求值时，按 $x$ 是否属于整盒，返回 $1$ 或 $0$，这就是定义的分段表达式。 [Lean 源码 · 展开指示函数](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=55#L54)

### L61 mem_integralBox

$x$ 属于整盒等价于 $e_S x$ 在整格里。逐坐标写出即为对每个 $i$，$e_S x_i\in\mathcal O$。 [Lean 源码 · 将整盒成员条件逐项展开](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=61#L60)

### L64 isOpen_integralBox

$K$ 为开子群，且 $x\mapsto e_Sx$ 连续。故整盒作为 $K$ 的原像也是开子群。 [Lean 源码 · 取开格在连续投影下的原像](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=64#L63)

### L66 detOn_apply

在 $w$ 处求值，若 $w\in S$，截取矩阵就是 $g_w$，否则就是单位矩阵。局部求值和行列式交换，故所取值分别为 $\det g_w$ 或 $1$。 [Lean 源码 · 对截取后的行列式逐位求值](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=68#L66)

### L70 detOn_eq_prod

若 $S$ 有限，将每个 $w\in S$ 的行列式嵌成仅在 $w$ 处取该值的 idèle，然后相乘。在各位点比较，这个乘积与 $\det_Sg$ 一致。 [Lean 源码 · 用局部嵌入后逐位比较有限乘积](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=72#L70)

### L90 schrodingerAct

有限 Schrödinger 作用把 $\Psi$ 送到

$$
x\longmapsto
\psi_0\!\left(\tfrac12 y^* e_S(2x+y)\right)\Psi(x+y).
$$

对固定 $y$，平移、乘固定字符均对 $\Psi$ 线性。 [Lean 源码 · 定义有限 Schrödinger 平移乘字符](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=91#L88)

### L95 schrodingerComb

给定有限支撑系数 $c_y$，将每个 $y$ 作用到整盒指标，再乘 $c_y$ 并求有限和。所得为从系数空间到函数空间的线性映射。 [Lean 源码 · 以整盒的平移生成函数](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=95#L93)

### L99 localInner

局部配对定义为 $\overline\Psi\Psi'$ 在 $S$ 外整的有限向量上的积分，Haar 测度将 $K$ 归一为体积 $1$。这样保留 $S$ 的积分，同时固定外部的整区间。 [Lean 源码 · 在 $S$ 外整的区域积分](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=99#L97)

### L104 integralBox_compl_inter

同时要求 $x$ 在 $S$ 和其补集整，等价于在所有有限位整。因而两个整盒的交就是 $K$。 [Lean 源码 · 将 $S$ 和补集的整性条件合并](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=105#L103)

### L107 isLocallyConstant_psi₀

$\psi_0$ 在开整环 $\mathcal O$ 上平凡。由加性字符的乘法律，对固定 $x$ 加上 $\mathcal O$ 中的邻域变量时取值不变，所以 $\psi_0$ 局部常值。 [Lean 源码 · 用开整环内的字符平凡性](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=109#L107)

### L111 isSchwartzBruhat_boxIndicator

整盒指标只看 $S$ 的坐标。开子群同时闭，故指标局部常值。在非零点，$e_S x$ 属于紧整格 $K$，满足投影支撑的紧性条件。 [Lean 源码 · 检查整盒指标的三个 Schwartz–Bruhat 条件](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=113#L111)

### L117 IsSchwartzBruhat.comp

设矩阵 $A$ 有左逆 $B$，考察 $x\mapsto\Psi(Ax+y)$。因为矩阵运算与 $e_S$ 交换，这个函数只看 $e_Sx$，且沿连续仿射变换拉回后仍局部常值。若其值非零，$e_S(Ax+y)$ 在 $\Psi$ 的投影支撑紧集 $C$ 内。于是 $e_S x=B(e_S(Ax+y)-e_Sy)$ 在紧集 $B(C-e_Sy)$ 内，故满足支撑条件。 [Lean 源码 · 用左逆把紧支撑界拉回](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=119#L117)

### L121 IsSchwartzBruhat.comp_add

在上一条取 $A=B=1$，得到函数平移仍满足三个 Schwartz–Bruhat 条件。 [Lean 源码 · 取恒等线性部分](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=122#L121)

### L124 IsSchwartzBruhat.comp_mulVec

取 $A=g,B=g^{-1}$、平移参数为零，得到沿可逆矩阵拉回保持 Schwartz–Bruhat 条件。 [Lean 源码 · 用可逆矩阵的逆作为左逆](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=125#L124)

### L130 IsSchwartzBruhat.eq_sum_cosetIndicator

假设 $\Psi$ 在每个含非零点的尺度 $t$ 整盒陪集上恒定。这个整盒是开加法子群，所以其商离散。由于 $\Psi$ 只看 $S$ 分量，非零陪集都有代表在投影支撑的紧集内。该紧集在离散商中的像有限，故只需选有限个非零陪集代表 $q$。在每个陪集取系数 $\Psi(q)$。由于这些陪集两两不交，在任一点至多一个指示函数非零。由陪集上的恒定性，得到

$$
\Psi(x)=\sum_q\Psi(q)\,1_S(t^{-1}(x-q)).
$$

[Lean 源码 · 用紧集在离散商中的有限像选择代表](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=141#L127)

### L143 IsSchwartzBruhat.integrableOn

设 $F$ 连续，$\Psi$ 是局部 Schwartz–Bruhat。在 $S$ 外整的区域内，若 $F(x)\Psi(x)$ 非零，则 $e_Sx$ 落在 $\Psi$ 的投影支撑紧集 $C$ 内，$(1-e_S)x$ 则在整格 $K$ 内。于是该乘积的非零点都在紧集 $C+K$ 中。乘积连续，在此紧集上可积，故在所给积分域也可积。 [Lean 源码 · 用局部紧支撑与外部整格相加控制积分](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=146#L143)

### L151 IsSchwartzBruhat.mem_of_cosets

设复线性子空间 $P$ 具有如下性质。对每个满足 $\Psi(y)\ne0$ 的点，存在邻域，使得只要整 idèle 尺度的陪集在 $S$ 上的投影包含于该邻域，其指标函数就属于 $P$。取各点的局部常值邻域，并在非零点与上述邻域取交。对包含投影支撑的紧集应用 Lebesgue 数引理，选出统一的零邻域。紧集内每个点加上该零邻域后，都落入一个这样的局部常值邻域。

取非零正整数 $N$，使 $N K$ 落在该零邻域内。$N$ 给出一个有限分量皆整的 idèle。于是每个非零点所在的尺度 $N$ 的陪集，在 $S$ 的投影内落入相应邻域，$\Psi$ 在整个陪集上恒定。用有限陪集分解，所有出现的指示函数都由局部条件属于 $P$，于是其线性组合 $\Psi$ 也属于 $P$。 [数学证明 · 有限阿代尔零邻域含整格的整数倍](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l95-mem_nhds_zero_finadele_iff) · [Lean 源码 · 统一缩小邻域并使用有限陪集分解](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=163#L148)

### L167 陪集指示函数的 Schwartz–Bruhat 性质

陪集指示函数由整盒指标先平移，再沿可逆标量矩阵拉回得到。这两步均保持 Schwartz–Bruhat 条件。 [Lean 源码 · 对整盒指标使用平移和可逆拉回](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=168#L167)

### L174 idem_mul_star

若 $S$ 与 $\bar S$ 不交，则每个有限位至多有 $e_S,\overline{e_S}$ 之一为 $1$，其积处处为零。 [Lean 源码 · 逐位用共轭支集不交性](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source#L174)

### L176 idem_conjClosure_eq_add_star

在 $S$ 与 $\bar S$ 不交时，两者并集的指示元素是各自指示元素的和，故 $e_{S\cup\bar S}=e_S+\overline{e_S}$。 [Lean 源码 · 将共轭闭包的指标拆成不交和](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source#L176)

### L182 schrodingerAct_schrodingerAct

设 $S\cap\bar S=\varnothing$。逐点展开两次 Schrödinger 作用，函数的输入变成 $x+y+y'$。两次作用的字符参数减去 $y+y'$ 的单次作用的字符参数，余下 $\tfrac12((y')^*e_S y-y^*e_S y')$。用有限字符的共轭关系，可将其中的负项换为其共轭的相反数，即把 $-y^*e_S y'$ 换成 $(y')^*\overline{e_S}y$。因为 $e_S\overline{e_S}=0$、$e_{S\cup\bar S}=e_S+\overline{e_S}$，两次作用等于

$$
\beta_f(e_{S\cup\bar S}y,e_{S\cup\bar S}y')
\operatorname{SchAct}(y+y')\Psi .
$$

这给出有限 Schrödinger 与 Heisenberg 作用相同的复合字符。 [Lean 源码 · 展开两次作用并识别交叉字符](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=186#L182)

### L188 schrodingerAct_boxIndicator

设 $S\cap\bar S=\varnothing$ 且 $y$ 在 $S\cup\bar S$ 上整。于是 $x+y$ 在 $S$ 上整等价于 $x$ 在 $S$ 上整，盒指标在平移下保持。对盒内的 $x$，令 $q=y^*e_Sy$、$u=y^*e_Sx$，二者都整。记迹一整元为 $\tau$，则 $\tau+\bar\tau=1$。此外， $e_{S\cup\bar S}$ 上的自配对为 $q+\bar q$。乘上 $\operatorname{semichar}(e_{S\cup\bar S}y)$ 后，合并字符参数为 $u+\tau q+\tfrac12(\bar\tau q+\tau\bar q)$。前两项整，后一项是一个元素与其共轭之和，均在 $\psi_0$ 下取平凡值。因此盒内总字符为 $1$，盒外指标为零，所归一化的位移固定盒指标。 [有限字符对整项和共轭和的消去](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean#l66-psi%E2%82%80_congr) · [Lean 源码 · 在盒内将合并相位化为整配对](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=194#L188)

### L200 IsSchwartzBruhat.schrodingerAct_idem

设 $S\cap\bar S=\varnothing$。若位移只在 $S$ 上，其共轭只在 $\bar S$ 上，与字符参数中的 $S$ 分量相乘得零。故字符为 $1$。因 $\Psi$ 只依赖 $S$ 的坐标，有 $\Psi(x+e_Sy)=\Psi(x+y)$。 [Lean 源码 · 用不交性消去纯平移的字符](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=202#L198)

### L207 IsSchwartzBruhat.schrodingerAct_star

设 $S\cap\bar S=\varnothing$。若位移只在 $\bar S$ 上，$\Psi$ 的输入在 $S$ 不变，且字符参数中的位移自配对项为零。所得是 $\psi_0(y^*e_Sx)\Psi(x)$，即只乘相应的加法字符。 [Lean 源码 · 用不交性消去局部函数的位移项](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=210#L204)

### L212 Schrödinger 作用后的 Schwartz–Bruhat 性质

平移后的函数满足 Schwartz–Bruhat 条件。乘上的字符局部常值且只看 $S$ 投影，因此保留局部常值性和对 $S$ 的依赖。乘积的非零点仍由原平移函数的投影支撑控制，所以支撑条件也保留。 [Lean 源码 · 对平移函数乘局部常值字符](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=213#L212)

### L218 Space.exists_schrodingerComb_eq

设 $S\cap\bar S=\varnothing$。由有限陪集的子空间准则，要证所有整尺度 $t$ 的陪集指标都在标准整盒的 Schrödinger 平移张成空间内。先取中心零。若 $x$ 不在 $S$ 整盒内，则 $t^{-1}x$ 也不在，因为 $t$ 整。因而可先乘 $1_S(x)$。

对盒内 $x$，令 $a=t^{-1}e_Sx$。标准格的自对偶性给出 $1_S(t^{-1}x)=\int_K\psi_0(a^*q)\,dq$。由于 $e_Sx$ 整，这个字符在 $\bar t K$ 的平移下不变。$\bar tK$ 是 $K$ 内的紧开子群，指数有限。积分因此为对 $K/\bar t K$ 的等权有限和。由字符共轭关系，每项 $\psi_0(a^*q)1_S(x)$ 可写为 $\bar S$ 上的位移 $-\overline{e_S}\bar t^{-1}q$ 所产生的调制。故中心零的指标属于所求张成空间。

最后在 $S$ 的位置施加 $-z$ 的平移，得到中心 $z$ 的陪集函数。Schrödinger 复合律将每个平移后的调制仍写为一次作用乘标量，故一般陪集也在张成空间中。由子空间准则得到所有所需函数。 [引用引理 · 自对偶整格的字符积分](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean#l62-stdlatticemem_stdlattice_iff_psi%E2%82%80 "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 将整格字符积分写成有限陪集和，再加入平移](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=230#L215)

### L239 WeilData.conj_scaleIdele_mul

无穷位 $v$ 的归一化尺度为正数 $(2\pi\Im\Phi_v(j))^{-1/2}$。平方根所用量严格为正，所以其共轭乘自身再乘 $2\pi\Im\Phi_v(j)$，恰得 $1$。 [Lean 源码 · 展开无穷尺度并化简平方](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=241#L239)

### L250 realSigns

在无穷位与向量坐标的指标对 $(v,i)$ 上，取符号 $s_i$。因此每个无穷位看到同一套坐标符号。 [Lean 源码 · 定义无穷直积的符号函数](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=250#L248)

### L254 adelicSum

记 $\kappa$ 为归一化尺度 idèle。将实 Fock 坐标 $y$ 和有限坐标 $z$ 合并，再对每个坐标乘 $\kappa$，得到到阿代尔向量的加法同构。反向乘 $\kappa^{-1}$ 后分别取无穷和有限分量，故两个映射互逆。

将这同构代入阿代尔 Heisenberg 字符。各无穷位的 $\bar\kappa_v\kappa_v$ 消去 $2\pi\Im\Phi_v(j)$，留下带符号的标准实字符。有限分量的尺度将有限字符化为 $\psi_0$ 的定义。因此全字符等于实字符和有限字符的乘积。对真空函数作同样替换，Gaussian 变成标准实真空，有限整格指标和相位变成有限真空。故这是带真空的 Heisenberg 正交和。 [Lean 源码 · 构造同构、验证字符和真空分解](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=263#L252)

### L267 mat_mulVec_adelicSum

阿代尔矩阵作用逐分量进行，且标量尺度 $\kappa$ 与矩阵乘法交换。在实坐标上它是按无穷位分块的矩阵作用，在有限坐标上是有限矩阵作用。故可以先作用各分量再用上述同构合并。 [Lean 源码 · 将阿代尔矩阵作用分解为实块与有限块](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=269#L267)
