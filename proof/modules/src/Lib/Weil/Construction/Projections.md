# 有限真空投影与 Weil 作用

记 $K=\widehat{\mathcal O}_E^{\,n}$，$S^+=S\cup\bar S$，$e_{S^+}$ 为对应的有限坐标投影。$\rho_f(y)$ 表示有限 Heisenberg 位移乘归一化的单位模因子 $\operatorname{semichar}(y)$，$P^S$ 是对 $y\in K$ 的 $\rho_f(e_{S^+}y)$ 作 Haar 概率平均。$v\otimes f$ 表示以实 Fock 数据 $v$ 为系数的 Heisenberg 积分。 [有限位移、真空投影和实积分](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l136-spaceintegrated "从这组定义或引理的第一条中文小节开始")

这里的整性指标来自标准格的字符自对偶性，实、有限两个积分的分离来自 Heisenberg 正交和。 [数学证明 · 整格上的字符平均](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean#l66-integral_psi₀_stdlattice) · [数学证明 · 正交和的积分分解](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean#l109-heisenbergrepintegrated_tmul)

### L18 Space.heisRep_left_rho

实子表示由正交和中实因子的嵌入得到。故在实坐标 $y$ 的作用是原表示在 $\operatorname{realVec}(y)$ 的 Heisenberg 作用。 [Lean 源码 · 展开实因子的嵌入](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=19#L18)

### L26 Space.heisRep_right_rho

取正交和中实坐标为零、有限坐标为 $y$ 的元素。嵌入后是 $\operatorname{finVec}(y)$，所以有限子表示就是原表示在该有限位移的作用。 [Lean 源码 · 展开有限因子的嵌入](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=27#L26)

### L29 Space.rho_finVec

对两个纯有限向量施加 Heisenberg 乘法。位移参数相加，乘法因子按有限字符的定义为 $\psi_0(y^*x/2)$。于是

$$
\varrho(\operatorname{finVec}x)\varrho(\operatorname{finVec}y)
=\psi_0(y^*x/2)\varrho(\operatorname{finVec}(x+y)).
$$

[Lean 源码 · 将全阿代尔作用的乘法代入有限子表示](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=30#L29)

### L32 Space.finHeisOp_finHeisOp

用上式计算普通位移的乘积，再乘两个归一化因子。迹一元 $\tau$ 的半字符加法公式把它们与原乘法字符合并为新归一化因子，余下 $\psi_0(\bar\tau\,y^*x)$。所以 $\rho_f(x)\rho_f(y)=\psi_0(\bar\tau\,y^*x)\rho_f(x+y)$。 [Lean 源码 · 用半字符的加法公式合并归一化因子](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=33#L32)

### L35 Space.dataInner_finHeisOp

普通 Heisenberg 位移保持数据内积。归一化因子模长为 $1$，作用于内积两侧时互为共轭，相乘为 $1$。故归一化的有限位移也保持内积。 [Lean 源码 · 消去归一化字符与其共轭](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=36#L35)

### L38 Space.semichar_ne_zero

半字符取值于单位圆，所以其复值模长为 $1$，必非零。 [Lean 源码 · 使用单位圆值的非零性](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source#L38)

### L40 Space.ϱ_swap

两种次序的 Heisenberg 乘积都有位移 $x+y$。相位分别为 $\beta(x,y)$ 与 $\beta(y,x)=\beta(x,y)^{-1}$。故交换一次产生因子 $\beta(x,y)^2$。 [Lean 源码 · 比较两次乘法中的共轭字符](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=41#L40)

### L43 Space.rho_integrated

纯有限位移与所有参与实积分的纯实 Heisenberg 位移的配对平凡，因而算子交换。有限位移是有界线性算子，可穿过积分，得到 $\varrho(y)(v\otimes f)=v\otimes\varrho(y)f$。 [Lean 源码 · 把与被积项交换的有限平移提出积分](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=44#L43)

### L46 Space.integrated_realHeisOp

在 Fock 系数空间先对 $v$ 作实 Heisenberg 平移。积分中的系数随之平移并乘字符。作实 Haar 换元后，字符正好由原表示的 Heisenberg 乘法给出，故等于先积分再在阿代尔数据上作同一个实位移。 [Lean 源码 · 用实子表示的积分等变性](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=47#L46)

### L49 Space.rho_integrated_realCoord

将任意阿代尔位移拆成标准化实坐标与纯有限部分。两者配对平凡，所以位移等于两个操作的乘积。将实操作搬到 $v$ 上、有限操作搬到 $f$ 上，得到相应的积分式。 [Lean 源码 · 拆分两种位移后分别应用积分等变性](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=51#L49)

### L53 Space.exists_rho_integrated_eq

在上式中把纯有限的普通位移换成 $\rho_f(\operatorname{finCoord}y)$。两者差一个非零的半字符，将其倒数乘进已经位移的实向量便得到所需的 $w$。这一定义与 $f$ 无关。 [Lean 源码 · 将有限归一化因子的倒数吸收到实向量](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=55#L53)

### L58 mulVec_finVec

对纯有限嵌入作用阿代尔矩阵时，无穷分量仍为零。有限坐标的归一化标量与矩阵运算交换，所以结果是先乘有限矩阵，再作有限嵌入。 [Lean 源码 · 逐项展开阿代尔矩阵乘有限向量](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=59#L57)

### L61 Space.omega_finHeisOp

Weil 作用把 Heisenberg 位移的参数送到 $g$ 作用后的参数。对有限嵌入，这就是 $g_f x$ 的有限嵌入。$g_f$ 保持有限 Hermitian 自配对，故归一化半字符也保持。于是 $\omega(g)\rho_f(x)=\rho_f(g_fx)\omega(g)$。 [Lean 源码 · 保持半字符后应用 Weil 协变性](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=62#L61)

### L65 Space.idem_univ

所有有限位都属于全集，所以全集的有限坐标投影处处为 $1$，等于单位元。 [Lean 源码 · 逐位求值全集投影](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=65#L64)

### L68 Gf.mulVec_mem_integralBox

若 $g_w$ 在每个 $w\in S$ 都属于整可逆矩阵群，其矩阵和逆矩阵都将整向量送成整向量。故 $g_w x_w$ 整与 $x_w$ 整等价。对所有 $w\in S$ 合并这些等价，即为全盒的等价。 [Lean 源码 · 将矩阵作用对每个局部整格比较](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=71#L67)

### L73 Space.map_projOn

有限真空投影由紧整格上的连续算子族的强积分定义。固定 $f$ 后，向量值被积函数在紧集上可积。将连续线性算子 $L$ 移入强积分，再以整格上给定的等式替换 $L$ 作用后的值，得到 $L(P^Sf)=\int_K F(y)\,dy$。 [Lean 源码 · 交换强积分和有界线性求值](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=77#L73)

### L79 Space.projOn_ϱ

若位移 $y$ 在 $S^+$ 的有限分量为零，它和投影积分中的每个有限位移支撑分开。交换这些位移的字符为 $1$。将 $\varrho(y)$ 移过投影积分，得到二者交换。 [Lean 源码 · 用不相交支撑消去交换字符](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=81#L79)

### L83 Space.projOn_integrated

投影中的有限 Heisenberg 位移与实积分中的各位移交换。按有界算子与积分的相容性，先做 $P^S$ 再做 $v\otimes\cdot$，等于先做实积分再投影。 [Lean 源码 · 将有限投影移过实积分](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=84#L83)

### L86 Space.integrated_integrated

实 Fock 模型的再生恒等式说明，以 $v$ 为系数的 Heisenberg 积分作用于实向量 $w$，得到 $w(0)v$。对阿代尔数据先附加 $w$ 再附加 $v$ 时，可将两积分合并成这个实模型运算，得

$$
v\otimes(w\otimes f)=w(0)(v\otimes f).
$$

[引用引理 · 模型中的 Heisenberg 积分秩一公式](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l213-heisenbergisvacuumintegrated_eq_smul) · [Lean 源码 · 将复合积分化为实模型的一次积分](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=87#L86)

### L91 Space.omega_integrated

全阿代尔 Weil 作用在实与有限的正交和下分解成两个因子的作用，因为群元和真空乘子都按这两个因子分解。先在全真空的任意 Heisenberg 平移上检验等式。这样的数据是两份真空位移的外积，实积分的秩一公式把原实向量的零点值乘到 $v$ 上，并保留有限因子。施加 $g$ 后，实因子变为 $\omega_\infty(g_\infty)v$，有限因子经 $\omega_f(g_f)$ 作用。后者也可先在原数据上施加，因为取原实向量的零点值与有限作用交换。两侧都是关于 $f$ 的有界线性算子，由真空平移决定算子的引理，有

$$
\omega(g)(v\otimes f)=\bigl(\omega_\infty(g_\infty)v\bigr)
\otimes \omega_f(g_f)f .
$$

[Lean 源码 · 在真空的实有限直积上比较两边，再用真空平移延拓](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=96#L89)

### L100 Space.dataInner_vacElem_smul_vacElem

模型中以全真空作 Heisenberg 积分，是将 $f$ 送到 $\langle v_{\rm vac},f\rangle v_{\rm vac}$ 的秩一算子。全真空分解为实真空与有限真空的积。按实、有限变量分离积分，实部分是 $P^\infty$，有限真空的整格指标与半字符恰给出 $P^{\rm all}$。因此全真空投影等于 $P^\infty P^{\rm all}$。 [Lean 源码 · 拆开真空和其积分，再识别有限指标](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=104#L98)

### L106 Space.integrated_finHeisOp

归一化有限位移由普通有限位移和标量组成。普通位移与实积分交换，标量可移过线性积分，所以归一化位移同样交换。 [Lean 源码 · 分开有限位移及归一化标量](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=107#L106)

### L111 Space.finHeisOp_comm

比较 $\rho_f(x)\rho_f(y)$ 和 $\rho_f(y)\rho_f(x)$ 的乘法公式。两式有同一个 $\rho_f(x+y)$。用有限字符在共轭下取逆以及 $\tau+\bar\tau=1$，两相位的商为 $\psi_0(y^*x)$。因此交换这两个有限位移恰乘该字符。 [Lean 源码 · 对相位求商并使用迹一条件](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=113#L111)

### L115 Space.finHeisOp_add

若 $x,y$ 都整，则 $y^*x$ 整，乘上整元 $\bar\tau$ 仍整。因此乘法公式中的 $\psi_0(\bar\tau\,y^*x)=1$，归一化有限位移在整格上满足加法群的表示律。 [Lean 源码 · 整格内积与迹一整元给出平凡字符](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=117#L115)

### L119 Space.map_projOn_eq_const

若整格上每个被积向量经 $L$ 后都等于同一个 $c$，把 $L$ 移入积分后便在整格上积常数 $c$。整格体积为 $1$，所以结果为 $c$。 [Lean 源码 · 用整格测度归一化积常数](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=120#L119)

### L122 Space.finHeisOp_projOn

设 $y\in K$。在 $P^S f$ 的积分左侧施加 $\rho_f(e_{S^+}y)$。由于两者的参数都整，归一化位移满足加法律，于是被积位移由参数 $z$ 换成 $y+z$。$z\mapsto y+z$ 保持整格及 Haar 概率测度，因此结果仍为 $P^Sf$。 [Lean 源码 · 用整位移作整格积分换元](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=124#L122)

### L126 Space.dataInner_projOn

在 $\langle P^Sf,P^Sf'\rangle$ 的第二变量展开投影积分。第一变量 $P^S f$ 由每个被积位移固定；同向有限位移保内积，所以积分中的每项都等于 $\langle P^S f,f'\rangle$。因此这是内积值。交换变量并取共轭，同样得到 $\langle f,P^S f'\rangle$，所以 $P^S$ 自伴。 [Lean 源码 · 对固定向量用内积不变性积成常数](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=129#L126)

### L131 Space.finHeisOp_vacElem

对全部有限位的投影，整位移固定 $P^{\rm all}v_{\rm vac}$。再取实真空投影，它与有限位移交换，而且 $P^\infty P^{\rm all}v_{\rm vac}=\langle v_{\rm vac},v_{\rm vac}\rangle v_{\rm vac}=v_{\rm vac}$。故每个整有限位移都固定真空。 [Lean 源码 · 在整格固定性等式两侧取实投影](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=134#L131)

### L136 Space.projOn_vacElem

真空被每个整归一化有限位移固定，因此 $P^S$ 中的被积项在真空上恒为真空。整格体积为 $1$，故投影固定真空。 [Lean 源码 · 对真空积常数](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=137#L136)

### L139 Space.projReal_vacElem

全真空投影固定真空，而 $P^{\rm all}$ 已在真空上恒等。由全投影等于 $P^\infty P^{\rm all}$，可知实投影也固定真空。 [Lean 源码 · 在全真空投影公式中消掉有限投影](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=140#L139)

### L142 Space.dataInner_omega_left

把 $f'$ 写成 $\omega(g)\omega(g^{-1})f'$，再从内积两个变量上同时消去 $\omega(g)$。于是 $\langle\omega(g)f,f'\rangle=\langle f,\omega(g^{-1})f'\rangle$。 [Lean 源码 · 用内积不变性把 $\omega(g)$ 移到另一变量](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=143#L142)

[Lean 源码](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=145#L142)

### L149 Space.projOn_finHeisOp

设 $P^Sf=f$。在 $P^S\rho_f(y)f$ 的积分中，把 $\rho_f(y)$ 移到每个被积位移的左侧。交换因子为 $\psi_0(y^*e_{S^+}z)$，剩下的整位移固定 $f$。因 $S^+$ 在共轭下不变，$y^*e_{S^+}z=(e_{S^+}y)^*z$。故整个积分是 $\rho_f(y)f$ 乘该字符在 $K$ 上的平均。由整格的自对偶性，平均在 $y$ 于 $S^+$ 上整时为 $1$，其余情形为零。 [引用引理 · 整格上的字符平均](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean#l62-stdlatticemem_stdlattice_iff_psi%E2%82%80 "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 交换有限位移并积分所得字符](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=152#L148)

### L157 Space.projOn_val

再生模型的系数由与 Heisenberg 平移后的真空配对给出，即 $c_{P^S f}(y)=\langle\varrho(y)v_{\rm vac},P^S f\rangle$。将自伴的 $P^S$ 移到测试向量上。由实真空投影固定真空，可用 L53 把测试向量写成实积分作用在真空的归一化有限位移上，有限参数为 $\operatorname{finCoord}(y)$。$P^S$ 与实积分交换，且对该有限位移由 L149 乘上整性指标。此指标为实数，移出内积第一变量时不变。故每个模型系数恰乘 $1_{S^+}(\operatorname{finCoord}(y))$。 [Lean 源码 · 移动自伴投影后计算有限参数的整性](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=160#L154)

### L162 Space.projOn_empty

在空位点集上的整性总成立，所以投影在每个模型系数上都乘 $1$。这些系数分离数据，故 $P^\varnothing$ 是恒等。 [Lean 源码 · 用空集整盒指标验证恒等](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source#L162)

### L164 Space.projOn_union

在 $(S\cup S')^+$ 上整等价于同时在 $S^+$ 和 $(S')^+$ 上整。对应指示函数相乘，正是这两个投影的逐系数复合。因此 $P^{S\cup S'}=P^SP^{S'}$，也得到幂等性。 [Lean 源码 · 逐系数比较并集条件与两个指标的乘积](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=165#L164)

### L169 Space.ω_projOn

设 $g$ 在 $S$ 的每个有限位整可逆。酉条件使共轭位的分量等于原分量的逆共轭转置，故 $g$ 在 $S^+$ 上也整可逆。由 Weil 协变公式，把支撑于 $S^+$ 的归一化整位移从 $\omega(g)$ 左边搬到右边，所得仍是同一支集上的整位移，所以固定 $P^Sf$。因此每个参与平均的位移都固定 $\omega(g)P^Sf$。取归一化平均，得到 $\omega(g)P^Sf$ 属于 $P^S$ 的像。对 $\omega(g^{-1})$ 同理。

因为 $P^S$ 是自伴投影，而 $\omega(g^{-1})$ 是 $\omega(g)$ 的内积伴随，$\omega(g)$ 也保持该像的正交补。这可由对任一像中向量取内积检验。两个算子于是交换。 [Lean 源码 · 将整固定性经 $g$ 搬运，再用内积伴随和幂等性](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=175#L167)

### L182 Space.ext_integrated

设 $P^Sf=f$。要判断有界算子 $L$ 是否杀掉 $f$，可以对 $L P^S$ 检查真空的任意 Heisenberg 平移。一个这样的平移分解成实 Fock 积分向量和有限归一化位移。若有限参数在 $S^+$ 不整，投影把它消去。若整，可将该参数在 $S^+$ 上的整部分从位移中去掉，只产生标量，因为整位移固定真空。因而留下的有限参数在 $S^+$ 为零。

固定这样的有限参数，实 Fock 数据可以用多项式向量逼近。若 $L$ 杀掉所有带多项式实向量的生成数据，则连续性使它也杀掉该有限参数下的任意实积分向量。这样 $L P^S$ 杀掉全部真空平移，故为零。代入 $P^Sf=f$ 得结论。 [引用引理 · 真空平移决定连续算子](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l227-spaceext_of_vacelem) · [Lean 源码 · 用有限投影和多项式稠密性化简检验向量](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=188#L179)

### L194 Space.projOn_ω

设有限 $g$ 支撑于 $S^+$，且 $P^S f=f$。先对真空 $v$ 计算。$\omega(g)v$ 在 $S^+$ 之外仍被真空投影固定，因为 $g$ 在这些位置恒等。它也被实真空投影固定，因为 $g$ 是纯有限元。故在 $\omega(g)v$ 上施加 $P^S$ 等同于施加全真空投影，得到 $\langle v,\omega(g)v\rangle v$。真空矩阵系数的公式把该标量写成 $\overline{\Delta_f(g)}^{-1}=\Delta_f(g^{-1})^{-1}$。

对上一条的生成数据，实积分及支撑在 $S^+$ 之外的有限位移与 $\omega(g)$ 和 $P^S$ 相容。因而同一标量公式适用于这些数据。再用生成向量检验引理，得到 $P^S\omega(g)f=\Delta_f(g^{-1})^{-1}f$。 [引用引理 · 真空 Weil 矩阵系数](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l208-spacedatainner_omega_of_vacelem) · [引用引理 · 有限乘子在逆元处取共轭](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean#l172-finmultiplier_inv) · [Lean 源码 · 从真空算到在 $S^+$ 为真的所有数据](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=201#L192)

### L205 Space.ω_of_mem_Kf

对支撑于 $S^+$ 的整可逆酉元，$\omega(g)$ 与 $P^S$ 交换。若 $P^S f=f$，这使 $P^S\omega(g)f=\omega(g)f$。而标准紧群内的有限乘子等于 $1$，由上一条 $P^S\omega(g)f=f$，故 $\omega(g)f=f$。 [Lean 源码 · 用乘子为一与投影交换性](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=206#L203)

### L210 Space.omega_vacElem

在所有有限位应用真空投影的矩阵系数公式，群元取 $g^{-1}$，得到 $P^{\rm all}\omega(g^{-1})v=\Delta_f(g)^{-1}v$。乘 $\Delta_f(g)$ 再施加 $\omega(g)$，得到所需恒等式。 [Lean 源码 · 将全有限投影公式用于逆元](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=211#L208)

### L215 Space.omega_vacElem_sum

在上一条中展开 $P^{\rm all}$。Weil 协变性将投影中的位移 $y$ 搬到 $gy$，故

$$
\omega(g)v=\Delta_f(g)\int_K \rho_f(gy)v\,dy .
$$

设 $H=K\cap g^{-1}K$。若 $h\in H$，$gh$ 整，故归一化位移 $\rho_f(gh)$ 固定真空。对 $y\in K$，乘法相位中的配对 $(gh)^*gy=h^*y$ 也整，因而 $\rho_f(g(y+h))v=\rho_f(gy)v$。所以积分是按有限商 $K/H$ 的代表求和，每项乘 $\operatorname{vol}(H)$。整格交的体积公式给出 $\operatorname{vol}(H)=|\Delta_f(g)|^{-2}$。代回即为

$$
\omega(g)v=\frac{\Delta_f(g)}{|\Delta_f(g)|^2}
\sum_{q\in K/H}\rho_f(gq)v .
$$

[引用引理 · 整格交体积与有限乘子](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean#l156-latticemeasure_inter_eq_glmultiplier) · [Lean 源码 · 按保持真空的整格子群分解积分](/?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean&view=source&end=220#L213)
