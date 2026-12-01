# 共轭 Weyl 表示与代数形式的权

对每个无穷位选择填表图形 $\kappa_\tau$ 和行列式指数 $e_\tau$。共轭 Weyl 表示先取群元各矩阵的逐项复共轭，再用这个权的 Schur 矩阵和行列式幂作用。下面给出它在有理点上的矩阵公式、Gram 配对以及有限分量的整性条件。 [Schur 矩阵的乘法和系数变换](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean#l155-schur_map)

Gram 配对来自 Weyl 核的双重基展开。 [Gram 矩阵的构造](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean#l91-topoly_weyleval) · [正定性证明](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean#l177-weylgram_posdef)

指定有限层后，可用双陪集代表给代数形式赋值。 [平凡稳定子下的评价同构](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean#l109-freelevelequiv)

### L20 conjWeylMatrix

对位点族 $g=(g_\tau)$，先把每个酉群元视为底层一般线性群的元素，再逐项复共轭。取权 $(\kappa,e)$ 的 Weyl 矩阵，得到 $\rho(g)=\rho_{\mathrm{Weyl}}(\bar g)$。各步与群乘法相容。 [Lean 源码 · 组成逐位矩阵共轭和 Weyl 作用](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source&end=21#L18)

### L25 conjWeylRep

将 L20 的矩阵解释为对填表坐标列向量左乘的线性映射。矩阵乘法对应线性映射复合，所以得到复线性表示。 [Lean 源码 · 把矩阵值同态转成线性表示](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source&end=26#L23)

### L29 decrPosition

对整数向量 $l$，坐标 $i$ 的递减排位定义为严格大于 $l_i$ 的坐标数。当各值互异时，这给出从零起算的名次。 [Lean 源码 · 按严格不等式统计排位](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source&end=29#L28)

### L33 highestVector

在每个位点构造 $0,1$ 阵列，第 $i$ 行恰在 L29 所定列置 $1$。将各基多项式在这组阵列上评价，所得填表坐标向量就是对应参数的最高向量。 [Lean 源码 · 由递减排位构造最高向量的评价点](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source&end=33#L31)

### L37 hcParameter

在秩 $N$、无穷位 $w$、位置 $p$ 上，从扭转指数 $e_w$ 和图形权 $\sum_{p<h<N}\kappa_w(h)$ 得到最高权分量。加半根和并乘以 $2$，所得参数是 $2(e_w+\sum_{p<h<N}\kappa_w(h))+N-1-2p$。 [Lean 源码 · 写出加半根和后的两倍参数](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source&end=37#L35)

### L41 IsHCParam

在每个位点，要求 $l_w$ 单射，且每个值都等于 L37 在某个 $0\le p<N$ 处的参数值。图形权随位置非增，半根和的修正项严格递减，故合法参数值也严格递减。合法位置与坐标个数相同，单射条件遂给出这些参数值的一个排列。 [Lean 源码 · 记录单射及合法参数位置](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source&end=41#L39)

### L47 gramForm

设 $G_\kappa$ 为填表基的整数 Gram 矩阵。复向量配对定义为 $(u,v)\mapsto u^*G_\kappa v$，即先对第一项复共轭，再做矩阵乘法与点积。该配对对第一项共轭线性、第二项线性。 [Lean 源码 · 将共轭、Gram 矩阵与点积组成半双线性型](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source&end=48#L45)

### L50 gramForm_apply

展开 L47 的三次复合，直接得到 $u^*G_\kappa v$ 的矩阵表达式。 [Lean 源码 · 展开 Gram 型求值](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source#L50)

### L54 nablaBasis_eq_one

若 $\kappa$ 只可能在满秩高度非零，定义基多项式时所取的低于满秩的各列均无贡献。因此每个基多项式是空乘积 $1$。 [Lean 源码 · 逐高度消去所有填表列](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source&end=55#L54)

### L57 schur_eq_one

在 L54 的情形，任何等秩行代换都保持常数基元。单位矩阵给出此展开，由 Schur 系数的唯一性，Schur 矩阵就是单位。 [Lean 源码 · 在常数基上应用展开唯一性](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source#L57)

### L66 Space.weightRep

对有理酉元 $\gamma$，先作有标架空间的有理嵌入，再取它的无穷位分量，最后按 L25 作用到权空间。这样得到有理群的复线性权表示。 [Lean 源码 · 将有理嵌入、无穷投影和共轭 Weyl 表示复合](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source&end=67#L64)

### L72 AlgForm

标准正定空间的代数形式，是从有限阿代尔酉群到权空间的函数。要求其右稳定子开，并对有理点满足 $\phi(\gamma_f g)=\rho(\gamma)\phi(g)$。这里 $\gamma_f$ 是有理点的有限分量，$\rho(\gamma)$ 是 L66 的权作用。 [Lean 源码 · 在有限有理嵌入和权作用下取光滑形式](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source&end=72#L70)

### L76 algFormRep

有限阿代尔群元 $h$ 将 $\phi$ 送到 $g\mapsto\phi(gh)$。右平移与有理左协变式相容，并将开右稳定子变为其共轭，故保持代数形式空间。 [Lean 源码 · 调用光滑形式上的右平移表示](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source&end=76#L74)

### L81 weylGauge

在 $g$ 处先取 $g^{-1}$ 的各个局部矩阵。第 $\tau$ 个矩阵通过由复嵌入、CM 共轭和 $p$ 进嵌入确定的位点，映成 $p$ 进矩阵。用权 $(\kappa,e)$ 的 Weyl 矩阵将其作用在逐项嵌入的向量 $\xi$ 上。所得坐标的最大 $p$ 进绝对值就是这个量。 [Lean 源码 · 施加 $p$ 进 Weyl 作用后取坐标范数](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source&end=82#L78)

### L88 integralAbove

取整数 $p$ 位于对应素理想中的所有有限位点 $w$。要求有限阿代尔群元在这些位点的分量矩阵和逆矩阵都整。满足此条件的元素组成 $p$ 上方的局部层。 [Lean 源码 · 将局部整层限制到 $p$ 上方的位点](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source&end=89#L86)

### L95 weylRep_map

Weyl 矩阵是 Schur 矩阵乘以可逆行列式的整数幂。Schur 矩阵服从基变换，行列式和可逆元素的整数幂也与环同态交换。因此先映射底层矩阵再取 Weyl 表示，等于逐项映射原 Weyl 矩阵。 [Lean 源码 · 对 Schur 因子和可逆行列式扭转分别作基变换](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source&end=97#L95)

### L99 weylRep_entry_mem

若每个位点的矩阵在子环 $A$ 上整可逆，可将它们直接视为 $A$ 中的可逆矩阵。此时 Weyl 矩阵在 $A$ 上构造。用 L95 沿包含 $A\to R$ 映射，得到原 Weyl 矩阵，因此其条目属于 $A$。 [Lean 源码 · 从整可逆矩阵的子环原像构造 Weyl 矩阵](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source&end=100#L99)

### L102 stdSpace_ratEmbed_apply

标准空间的标架为 $I$，有理嵌入因此无须额外共轭。取 $w$ 处无穷分量，只是对有理矩阵逐项应用复嵌入 $\Phi_w$。 [Lean 源码 · 展开恒等标架的有理嵌入](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source&end=103#L102)

### L105 stdSpace_weightRep_apply

在 L66 代入 L102。无穷位矩阵先用 $\Phi_\tau$ 取值，再作逐项复共轭。复嵌入将 CM 对合送到复共轭，因此等于沿 $\Phi_\tau\circ\mathrm{conj}$ 映射原有理矩阵。最后应用 Weyl 矩阵到 $v$。 [Lean 源码 · 将逐项共轭移回数域上的 CM 对合](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source&end=107#L105)

### L111 gramForm_conjWeylRep

当 $x_\tau$ 都是标准酉矩阵时，$\bar x_\tau$ 仍酉。Schur 矩阵的 Gram 相容性给出 $S_\kappa(\bar x)^*G_\kappa S_\kappa(\bar x)=G_\kappa$。行列式扭转取值在单位圆上，在配对两边出现后相消。因此 $\rho(x)$ 保持 Gram 型。 [Lean 源码 · 用 Schur 伴随恒等式和单位模行列式消去全部作用](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source&end=115#L109)

### L117 map_weightRep

对 L105 的公式应用系数映射 $\sigma$。矩阵作用和取 Weyl 矩阵都与它相容，分别用环同态保持乘积与 L95。因此，只需把复嵌入改成 $\sigma\circ\Phi_\tau$，并将输入向量逐项映射。 [Lean 源码 · 沿复系数同态传递有理权作用](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source&end=119#L117)

### L121 gramForm_map_weightRep

对有理酉元 $\gamma$，每个 $\sigma\circ\Phi_\tau$ 仍是 CM 数域的复嵌入，故将数域对合送到复共轭，映出的 $\gamma$ 仍酉。L117 将映射后的权作用识别为这些酉矩阵的共轭 Weyl 作用。把 L111 应用于逐项映射后的 $u,v$，即得所需的 Gram 不变式。 [Lean 源码 · 对嵌入换位后的酉矩阵使用 Gram 不变性](/?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean&view=source&end=124#L121)
