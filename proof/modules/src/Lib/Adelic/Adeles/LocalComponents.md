# 有限酉群的局部分量与支撑分解

设 $E$ 为 CM 数域，$G_f$ 为有限阿代尔的标准酉群，$K_f$ 为整子群。记 $g_w$ 为 $g$ 在有限位点 $w$ 的分量，$\bar w$ 为共轭位点。酉条件通过伴随逆将 $g_w$ 与 $g_{\bar w}$ 联系起来。利用这一关系，可把一个元素按共轭位点对拆开，并在分裂位点用任意局部一般线性群元素指定一个分量。 [有限酉群及其局部分量](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l147-gfatplace)

### L17 exists_congruenceGL_subset

给定 $\operatorname{GL}_n(\mathbb A_{E,f})$ 中恒等元的邻域。一般同余群的拓扑引理说明，当规定矩阵差项的零邻域取得足够小时，同余子群包含于给定邻域。有限阿代尔中集合 $M\widehat{\mathcal O}_E$ 随非零整数 $M$ 变化给出零点邻域基，故可用其中一个理想作为差项的范围。 [Lean 源码 · 将有理整倍数邻域送入同余子群的拓扑引理](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=20#L14) · [一般线性群的同余拓扑引理](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l61-eventually_congruencegl_subset)

### L24 map_evalAt_cutGL

令 $e$ 是集合 $S$ 的特征幂等元。截取矩阵为 $eg+(1-e)I$。在 $w\in S$ 时，$e_w=1$，故该分量为 $g_w$。在 $w\notin S$ 时，$e_w=0$，故该分量为 $I$。 [Lean 源码 · 分位点评价幂等元截取](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=25#L24)

### L27 mem_intGL_Ô

一个有限阿代尔矩阵整可逆，恰当它及它的逆的每个条目都属于 $\widehat{\mathcal O}_E$。这等价于它们在每个有限位都整。取分量与取逆交换，因此这正是 $g_w\in K_w$ 对全部 $w$ 成立。 [Lean 源码 · 将正逆矩阵的整性同时拆到各位点](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=28#L27)

### L30 isOpen_Kw

局部整环在完备化中开。整可逆群的开性引理把此条件送到 $K_w=\operatorname{GL}_n(\mathcal O_w)$。 [Lean 源码 · 对开局部整环应用整矩阵引理](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source#L30) · [整可逆群的一般开性](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l45-isopen_intgl)

### L32 isCompact_Kw

局部整环紧。将 $K_w$ 的元素记录为一对整矩阵 $(g,g^{-1})$，其像由互逆等式给出，在两个紧整矩阵空间的积中闭，因此紧。 [Lean 源码 · 对紧局部整环应用整矩阵引理](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source#L32) · [整可逆群的一般紧性](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l50-iscompact_intgl)

### L38 Set.conjClosure

集合 $S$ 的共轭闭包是 $S\cup\bar S$，其中 $\bar S=\{w:\bar w\in S\}$。共轭是对合，因此这一并集在共轭下稳定。 [Lean 源码 · 定义集合与其共轭原像的并](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=38#L37)

### L40 Set.Finite.cj

共轭是双射，故有限集合的共轭仍有限。取两者之并，得到有限的共轭闭包。 [Lean 源码 · 对有限集合及其共轭取并](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source#L40)

### L44 Set.IsConjDisjoint

条件 $S\cap\bar S=\varnothing$ 表示 $S$ 中每个位点与其共轭不同，而且同一个共轭对至多选入一处。 [Lean 源码 · 定义与共轭集合不交](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=44#L42)

### L46 Gf.continuous_atPlace

取局部分量由将群元视为有限阿代尔矩阵、再逐项取 $w$ 处坐标给出。矩阵坐标和逆矩阵坐标的两次取值都连续，所以得可逆群上的连续分量映射。 [Lean 源码 · 展开分量映射并合成连续映射](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=47#L46)

### L49 Gf.ext

两个群元的所有局部分量相同，则每个矩阵条目的所有阿代尔坐标都相同。由限制直积及矩阵的外延性，底层可逆矩阵相等，所以酉群元相等。 [Lean 源码 · 将有限酉群外延性归约到可逆矩阵](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source#L49)

### L51 Gf.atPlace_star

设 $w=\bar u$。从酉等式得到 $g=(g^{-1})^*$。在 $w$ 取分量时，共轭把 $u$ 处的逆矩阵通过局部域同构送到 $w$，然后转置。因此

$$
g_w=\bigl(\operatorname{conj}_{u,w}(g_u^{-1})\bigr)^{\mathsf T}.
$$

[Lean 源码 · 结合酉逆矩阵等式与共轭的取值公式](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=52#L51)

### L54 Gf.eventually_atPlace_mem_Kw

$g$ 和 $g^{-1}$ 的各条目都是有限阿代尔，因此各条目只在有限个位点可能非整。对两个矩阵的有限多条目取异常集合的并，外部位点满足 $g_w$ 和 $g_w^{-1}$ 都整，即 $g_w\in K_w$。 [Lean 源码 · 合并矩阵与逆矩阵条目的余有限整性](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=55#L54)

### L57 mem_Kf_iff

$K_f$ 是有限酉群中底层矩阵属于整可逆群的部分。把 L27 应用于底层矩阵，便得到所有分量属于 $K_w$ 的判据。 [Lean 源码 · 将逐位整可逆判据限制到酉群](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source#L57)

### L61 Gf.atPlace_star_mem_iff

由 L51，共轭分量由局部域共轭、取逆及转置得到。这三步均保持整可逆条件，且逐步可逆，故 $g_{\bar w}\in K_{\bar w}$ 当且仅当 $g_w\in K_w$。 [Lean 源码 · 核对共轭、转置和逆的整性](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=62#L61)

### L64 Gf.mem_supportedOn

支撑子群定义为所有 $w\notin S\cup\bar S$ 的分量映射之核的交。展开这些核，即得到在这些位点的分量都等于 $I$。 [Lean 源码 · 展开分量核的交](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=65#L64)

### L67 Gf.mem_trivialOn

在 $S$ 上平凡的子群，是 $w\in S$ 各分量映射之核的交。因此成员条件恰为 $g_w=I$ 对所有 $w\in S$ 成立。 [Lean 源码 · 展开在指定集合上的平凡性](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source#L67)

### L69 Gf.atPlace_star_eq_one_iff

若一个分量等于 $I$，由 L51，其共轭位点的分量也是 $I$。交换两个位点再用同一公式得反向。 [Lean 源码 · 在一对共轭位点双向使用酉条件](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=70#L69)

### L75 Gf.supportedOn_mono

若 $S\subseteq T$，则 $S\cup\bar S\subseteq T\cup\bar T$。在前一个集合外平凡的元素也在后一个集合外平凡，因此支撑子群随集合扩大而包含。 [Lean 源码 · 根据集合包含比较支撑条件](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source#L75)

### L77 Gf.atPlace_eq_one_or

设 $g$ 支撑于 $S\cup\bar S$，$k$ 在 $S$ 上平凡。对任一位点 $u$，若 $u$ 在该支撑集合外，则 $g_u=I$。若 $u$ 在该集合内，L69 将 $k$ 的平凡性从 $S$ 延伸到 $\bar S$，故 $k_u=I$。 [Lean 源码 · 按位点是否落入共轭支撑分情况](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=78#L77)

### L80 Gf.supportedOn_compl

$(S\cup\bar S)^c$ 在共轭下稳定。支撑于该集合等价于在 $S\cup\bar S$ 上平凡。由 L69，这又等价于在 $S$ 上平凡。 [Lean 源码 · 用共轭闭包和补集改写两种成员条件](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source#L80)

### L82 Gf.commute_supportedOn_trivialOn

在每个位点，L77 给出 $g_w,k_w$ 至少有一个是恒等元，所以两个分量交换。用 L49 逐位比较，得到 $gk=kg$。 [Lean 源码 · 从各位点有平凡因子得整体交换](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=83#L82)

### L85 Gf.eq_of_supportedOn

若两个群元均支撑于 $S\cup\bar S$，且在 $S$ 上相同，则 L51 使它们在 $\bar S$ 上也相同。在支撑集合外都等于 $I$。由 L49，它们整体相等。 [Lean 源码 · 用共轭分量及支撑恢复整个群元](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=86#L85)

### L88 Gf.mem_Kf_iff_of_supportedOn

在 $S$ 之外，$\bar S$ 内的整可逆性由 L61 从 $S$ 传来，其余分量是恒等元。因此对于支撑在 $S\cup\bar S$ 的元素，L57 只须检查 $S$ 上的分量。 [Lean 源码 · 将整性检查缩减到选定支撑](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=89#L88)

### L91 star_idem_conjClosure

共轭把特征幂等元的支撑一起共轭。因为 $S\cup\bar S$ 在共轭下稳定，它的特征幂等元也自伴。 [Lean 源码 · 用共轭交换并集两项](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=92#L91)

### L97 Gf.componentOn

以 $S\cup\bar S$ 的特征幂等元 $e$ 定义 $g\mapsto eg+(1-e)I$。由于 $e^2=e=e^*$，交叉项消失，故此操作保持乘法与酉条件。 [Lean 源码 · 用自伴幂等元构造酉群截取](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=98#L94)

### L100 Gf.atPlace_componentOn

对 L97 使用 L24。若 $w\in S\cup\bar S$，截取分量等于 $g_w$，否则等于 $I$。 [Lean 源码 · 在截取幂等元的各位点求值](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=101#L100)

### L103 Gf.componentOn_mem_supportedOn

由 L100，任何不在 $S\cup\bar S$ 的位点分量都被替换为 $I$，所以截取结果在指定的支撑子群中。 [Lean 源码 · 验证支撑集合外的分量为单位](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source#L103)

### L105 Gf.componentOn_mem_Kf

若 $g\in K_f$，截取后的每个分量仍是原来的整可逆分量，或是同样整可逆的 $I$。由 L57，截取仍属于 $K_f$。 [Lean 源码 · 逐位检查截取保持整性](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=106#L105)

### L108 Gf.exists_supportedOn_mul_trivialOn

取 $a=\operatorname{componentOn}(S,g)$，$b=a^{-1}g$。则 $a$ 支撑于 $S\cup\bar S$，且在 $S$ 上 $a_w=g_w$，故 $b_w=I$。由定义 $g=ab$。若 $g$ 整，L105 给 $a$ 整，而 $K_f$ 是子群，故 $b$ 也整。 [Lean 源码 · 截取一个支撑因子并取余因子](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=110#L108)

### L114 Gf.mem_of_Kf_le_of_supportedOn_le

设 $H$ 包含 $K_f$，还包含每个单一共轭位点对的支撑子群。由 L54，任意 $g$ 只在有限个位点可能非整。对这组位点归纳。若没有异常位点，$g\in K_f$。否则取一处 $w$，用 L108 写 $g=ab$，其中 $a$ 支撑于 $\{w,\bar w\}$，因而在 $H$ 中。$b$ 在这个共轭对上平凡，其余分量与 $g$ 相同，故异常位点更少。归纳得到 $b\in H$，所以 $g\in H$。 [Lean 源码 · 对余有限整性排除的位点集合做归纳](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=119#L112)

### L124 atPlace_atSplit_of_ne

分裂嵌入是一个只改动 $w$ 的局部嵌入，乘以其共轭的逆因子。当 $u$ 与 $w,\bar w$ 都不同，两个因子在 $u$ 都是 $I$，故结果也是 $I$。 [Lean 源码 · 计算两因子在共轭对之外的取值](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=125#L124)

### L127 atSplit_mem_supportedOn

L124 说分裂嵌入的结果在 $\{w,\bar w\}$ 外处处平凡，这恰是支撑在单一共轭对的条件。 [Lean 源码 · 将分量公式换成支撑成员关系](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source#L127)

### L131 range_atSplit

分裂嵌入的像包含在 $\{w,\bar w\}$ 的支撑子群内。反之，对支撑于此的 $g$，把 $g_w$ 代入嵌入。所得群元与 $g$ 在 $w$ 处相同，在同一个共轭对上有支撑，故由 L85 整体相等。 [Lean 源码 · 用 $w$ 分量构造支撑子群元素的原像](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=132#L129)

### L134 atSplit_mem_Kf

分裂嵌入的结果支撑于单一共轭位点对，故由 L88 只须检查 $w$ 处的整可逆性。该分量是所给局部群元，所以整体在 $K_f$ 恰当局部群元在 $K_w$。 [Lean 源码 · 将整性条件缩减为分裂嵌入的指定分量](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=135#L134)

### L137 continuous_atSplit

在一个位点插入可变局部矩阵，其余分量固定为 $I$，在限制直积拓扑中连续。对逆矩阵有同样的分量公式，所以这个嵌入到可逆群连续。再与取逆、共轭和乘法复合，得到分裂酉嵌入的连续性。 [Lean 源码 · 对矩阵和逆矩阵分别使用单分量嵌入的连续性](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=139#L137)

### L143 atSplits

设有限集合 $S$ 与其共轭不交。对每个 $w\in S$ 作分裂嵌入，得到支撑在各自共轭位点对的因子。不同因子的共轭对互不相交，故由 L82，两因子交换。因此可取所有因子之积，给出从各局部群的乘积到 $G_f$ 的同态。 [Lean 源码 · 用互换的单点分裂嵌入构造乘积同态](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=145#L141)

### L147 atPlace_atSplits

在指定的 $w\in S$ 取分量。属于 $w$ 的因子给 $g_w$，其余因子的共轭对均避开 $w$，由 L124 全部给 $I$。所以乘积分量恰为 $g_w$。 [Lean 源码 · 从有限乘积提出唯一在该位点有作用的因子](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=149#L147)

### L151 atSplits_mem_supportedOn

每个因子都支撑于 $S\cup\bar S$，该支撑条件定义子群，故有限乘积也满足此条件。 [Lean 源码 · 比较单点支撑并对乘积合并](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=152#L151)

### L154 atSplits_mem_Kf

由 L151，整体只须在 $S$ 的位点上检查整可逆性。L147 说明这些分量正是所给局部群元，故整体属于 $K_f$ 当且仅当每个相应局部元属于 $K_w$。 [Lean 源码 · 合并指定分量公式与支撑下的整性判据](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=155#L154)
