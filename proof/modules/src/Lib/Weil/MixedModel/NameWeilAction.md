# Weil 数据的坐标变换与分裂位作用

### L24 Std

坐标变换由阿代尔同构 $\phi$、实坐标同构 $A$、有限坐标同构 $B$ 组成，$\phi$ 在实有限分解下等于 $(A,B)$。复数环同态 $\sigma$ 扭转字符，要求实 Heisenberg 字符和有限字符经扭转后与原字符相同。此外 $A$ 保持实 Gaussian，$B$ 保持有限整格并把有限自配对 $x^*x$ 变成其相反数。 [Lean 源码 · 坐标同构的实、有限兼容条件](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean&view=source&end=36#L21)

### L46 Std.beta_phi

将全阿代尔 Heisenberg 字符拆成实、有限两因子。$\phi$ 在这两处分别为 $A,B$，定义中的两个字符条件给出 $\sigma(\beta_1(\phi x,\phi y))=\beta(x,y)$，因为 $\sigma$ 保持乘法。 [Lean 源码 · 拆成两分量后应用各自的字符条件](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean&view=source&end=48#L44)

### L52 Std.vacuumFn_apply

阿代尔真空系数是实 Gaussian 和有限真空系数的积。前者由 $A$ 保持。有限真空支撑是整格，故由 $B$ 保持。格上将自配对变号使有限相位取逆，而有限真空相位的平方为 $1$，所以相位不变。由此得到 $e(\phi x)=e(x)$。 [整格上的真空半字符平方为一](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean#l59-stdlatticesemichar_mul_self) · [Lean 源码 · 分别比较真空的实及有限部分](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean&view=source&end=55#L50)

### L57 Std.apply_finVec

将嵌入后的纯有限向量写成实分量零与有限分量 $x$。坐标变换在两部分分开作用，保持实分量为零，所以结果是 $B x$ 的纯有限嵌入。 [Lean 源码 · 将分解相容性用于 $(0,x)$](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean&view=source&end=58#L57)

### L64 Std.map

在系数空间中，按 $c\mapsto[x\mapsto\sigma(c(\phi x))]$ 把数据从 $V_1$ 搬到 $V$。字符和真空的相容性允许应用已有的模型运输构造，得到连续 $\sigma$ 半线性映射。 [引用引理 · 保真空的模型运输](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean#l133-heisenbergisvacuumtransport "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 将阿代尔字符和真空条件代入运输构造](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean&view=source&end=64#L62)

### L69 Std.map_ϱ

逐点展开 Heisenberg 作用为平移乘字符。$\phi$ 加性，故搬回坐标后平移参数由 $\phi x$ 变成 $x$。同时 $\sigma$ 将两侧的字符配对识别。因此搬运与相应的 Heisenberg 平移交换。 [Lean 源码 · 逐点运用配对相容性](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean&view=source&end=71#L66)

### L75 Std.map_vacElem

模型的真空向量按真空函数逐点定义。变换保持真空函数，而 $\sigma$ 保持该真空的实值，所以逐点得到 $V$ 的真空。 [Lean 源码 · 用真空保持式比较两个向量](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean&view=source&end=76#L73)

### L80 Std.ω_map

假设 $\phi g=g_1\phi$，且 $\sigma(\Delta(g_1))=c\,\Delta(g)$。展开两侧的 Weil 作用为带真空规范化乘子的积分。保真空的加法同构保持归一化 Haar 测度，可在积分内用 $\phi$ 换元。$\sigma$ 与对应积分相容，并把字符变回原模型字符。由 $\phi g=g_1\phi$，数据在积分中的自变量也一致，所剩的尺度为乘子比 $c$。因此 $(\omega(g_1)f)^\phi=c\,\omega(g)(f^\phi)$。 [换坐标和复数扭转下的积分公式](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean#l126-heisenbergisvacuummap_integral_and_map_vacuum) · [Lean 源码 · 展开 Weil 积分并提出乘子比](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean&view=source&end=85#L78)

### L89 Std.realMap

在实 Fock 系数空间，同样用 $v\mapsto\sigma\circ v\circ A$ 运输。定义中实字符和 Gaussian 的相容性给出连续半线性映射。 [Lean 源码 · 将运输构造只用在无穷分量](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean&view=source&end=89#L87)

### L91 Std.map_integrated

将实数据 $v$ 与阿代尔数据 $f$ 的积分操作展开为实变量上以 $v(y)$ 加权的 Heisenberg 积分。用 $A$ 在实变量中换元，$\sigma$ 将权函数变成 $\mathrm{realMap}(v)$。L69 的 Heisenberg 相容性把被积向量变成 $\mathrm{map}(f)$ 的对应位移，故先积分再搬运等于对两个搬运后的因子积分。 [Lean 源码 · 对实积分换元并移入对应的 Heisenberg 平移](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean&view=source&end=96#L91)

### L100 Std.starCoordEquiv

用上横线记拓扑环的连续对合。给定指标双射 $e$ 与单位 $u_i$，定义 $x\mapsto (u_i\,\overline{x_{e(i)}})_i$。逆向按逆指标重排取回第 $i$ 项，乘 $u_i^{-1}$，再取对合。两向均由逐项运算构成，因而连续可加，互相复合为恒等。 [Lean 源码 · 给出含单位乘子和共轭的坐标同构](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean&view=source&end=102#L98)

### L112 finVec_zero

有限向量零嵌入阿代尔后，有限部分和无穷部分均为零，故为全零向量。 [Lean 源码 · 展开有限嵌入的零向量](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean&view=source&end=112#L111)

### L117 Std.map_name

假设两组位点都与各自共轭不交，且测试函数属于 Schwartz–Bruhat 空间。设 $B$ 将 $S'$ 及 $S'\cup\bar S'$ 的坐标投影分别对应到 $S$ 及 $S\cup\bar S$。将 $\Psi$ 展开成 $S$ 上整盒指示函数的有限个 Schrödinger 平移。沿 $B$ 拉回时，$S$ 的盒指标成为 $S'$ 的盒指标，平移参数由 $y$ 变成 $B^{-1}y$。字符按 $\sigma$ 扭转，而有限线性组合的系数也应用 $\sigma$。因此 $\sigma\circ\Psi\circ B$ 具有同样的平移展开。用搬运的真空和 Heisenberg 相容性，逐项对应这些数据，得到

$$
(\Psi\otimes v_1)^\phi=(\sigma\circ\Psi\circ B)\otimes v .
$$

[引用引理 · 有限 Schrödinger 函数的整盒平移展开](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean#l218-spaceexists_schrodingercomb_eq) · [Lean 源码 · 对每个平移变换真空和有限字符](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean&view=source&end=125#L114)

### L129 Space.boxProd_projOn

有限真空投影在系数函数上留下指定位置整的部分，并去掉这些位置的自由参数。直和向量在指定位置整，等价于两个分量各自整。数据直积的系数逐项相乘，因此对直积作一次投影等于先在两个因子上各投影再相乘。 [Lean 源码 · 用直积系数和两个整性条件的合取](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean&view=source&end=132#L127)

### L136 Space.name_mem_finitePart

局部替换算子由有限真空投影后对若干有限 Heisenberg 平移作线性组合构成。有限部子空间在两种操作下稳定，故在整个局部替换下稳定。 [Lean 源码 · 对有限和逐项使用有限部的稳定性](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean&view=source&end=138#L134)

### L142 Space.boxProd_name

假设所选位点集与其共轭不交，且两个测试函数均为该集合上的 Schwartz–Bruhat 函数。把两个测试函数 $\Psi,\Psi'$ 分别写成整盒指标的有限平移之和。由双线性，只需比较一个平移对。两空间的真空直积为直和真空，两侧 Heisenberg 平移同时作用就变成拼接向量的 Heisenberg 平移。两个盒指标的乘积是直和盒指标，字符也按直和配对分解为乘积。因此新函数为 $\Theta(x)=\Psi(x_1)\Psi'(x_2)$ 的局部替换数据。 [整盒的单次 Schrödinger 平移与局部替换](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean#l85-spacename_schrodingeract_boxindicator) · [Lean 源码 · 对两个有限平移展开逐项拼接](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean&view=source&end=150#L140)

### L164 Space.name_union

设 $S,T$ 不交，且 $S\cup T$ 与其共轭不交。将 Schwartz–Bruhat 函数 $\Psi,\Psi'$ 各自展开成对应整盒指标的有限个平移。对一个平移对，两个支撑方向连同其共轭互不相交，字符配对没有交叉项。它们的指标函数相乘等于并集的整盒指标。投影也满足 $P^{S\cup T}=P^SP^T$，且一侧的平移与另一侧的投影交换。因此先在 $T$ 替换为 $\Psi'$，再在 $S$ 替换为 $\Psi$，等于在并集一次替换为 $\Psi\Psi'$。线性性推出一般情形。 [不交支集上的投影复合](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l164-spaceprojon_union) · [Lean 源码 · 在分开的支撑上合并平移与投影](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean&view=source&end=173#L161)

### L180 Space.omega_name

设 $S$ 与共轭不交。记 $1_S$ 为 $S$ 上整向量的指标，$u=\omega(g)((1_S\circ g_f)\otimes f)$。考察先把局部函数拉回到 $g_f$、然后替换数据、最后施加 $\omega(g)$ 的线性过程。标准整盒指标在这个过程中送到 $u$。对盒指标的一个 Schrödinger 平移，Weil 协变性将原 Heisenberg 位移移过 $\omega(g)$，恰把局部替换变成在 $u$ 上作同一个 $S\cup\bar S$ 局部 Heisenberg 作用。

标准盒指标满足整格平移固定条件，所以 $u$ 也满足相同的标准真空投影条件 $P^Su=u$。再把 $\Psi\circ g_f^{-1}$ 展开为有限个整盒平移，对每个平移使用刚得到的相容性。于是

$$
\omega(g)(\Psi\otimes f)=(\Psi\circ g_f^{-1})\otimes u .
$$

[Lean 源码 · 先处理真空的平移，验证投影条件后作线性组合](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean&view=source&end=190#L177)

### L194 Space.ω_name_on

设 $g$ 是有限酉元，支撑在 $S\cup\bar S$，令 $a$ 只保留 $g$ 在 $S$ 上的分量。上一条把作用写成以 $\Psi\circ g^{-1}$ 替换 $u$，其中 $u=\omega(g)((1_S\circ g)\otimes f)$，且 $P^Su=u$。对 $\omega(g^{-1})u$ 再投影，由有限真空投影公式，

$$
u=\Delta_f(g)\,P^S((1_S\circ g)\otimes f).
$$

要计算右侧，投影是自伴的，可用数据内积与任意测试向量比较。局部替换的数据内积公式把局部因子化成标准整格与其在 $a^{-1}$ 下的像的交的体积，即 $|\Delta_{\rm GL}(a)|^{-2}$。所以投影后的向量等于这个因子乘 $P^Sf$。另一方面 $g$ 在共轭位置由酉条件决定，有限乘子公式给出

$$
\Delta_f(g)=|\Delta_{\rm GL}(a)|^2\overline{\chi_f(\det a)}.
$$

两因子相消，得 $u=\overline{\chi_f(\det a)}P^Sf$。局部替换本身已先做 $P^S$，故最后得到 $\omega(g)(\Psi\otimes f)=\overline{\chi_f(\det a)}(\Psi\circ g^{-1})\otimes f$。 [引用引理 · 有限真空投影的矩阵系数](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l194-spaceprojon_%CF%89) · [引用引理 · 整格交的体积](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean#l44-spacelocalinner_boxindicator_mulvec) · [引用引理 · 分裂支集上的有限乘子](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean#l195-finmultiplier_eq_of_supportedon) · [Lean 源码 · 提出并化简标量](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean&view=source&end=202#L192)
