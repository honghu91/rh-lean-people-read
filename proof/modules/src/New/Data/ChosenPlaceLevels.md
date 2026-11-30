# 选定位点、主同余层与稳定子阶

记 $g=g_0g_1$，其中 $g_0,g_1$ 是数据中的两颗不同素数。选定位点是整元 $\bar\pi_G$ 的素理想因子，而 $\pi_G\bar\pi_G=g$。它们在每个 $g_i$ 上方恰从每对共轭位点中选一个。 [选定位点与两颗素数的定义](/proof/notes?file=src%2FNew%2FSeesaw%2FIndexTypes.lean#l37-datapigbar "从这组定义或引理的第一条中文小节开始") · [数学证明 · 从共轭对选定一个成员](/proof/notes?file=src%2FNew%2FData%2FWeilDataOfE.lean#l178-parametersnonempty_infiniteplace_equiv_finplace)

同余层的稳定子判据把矩阵的迹变成一个同时有整除下界和无穷端上界的代数整数。 [数学证明 · 用迹和不同位点的剩余域范数排除稳定子](/proof/notes?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean#l289-issignedframeforeq_one_of_congr_large_norm)

秩与位点数的上界来自数据的指数尺度。 [数学证明 · 末端秩的上界](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l161-末端秩的界) · [数学证明 · 无穷位数的上界](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l155-datahaslogbound_f)

选定位点的同余条件也控制剩余域和驯特征标的阶。 [数学证明 · 在剩余域构造特征标](/proof/notes?file=src%2FNew%2FSeesaw%2FIndexTypes.lean#l70-dataexists_residue_char_of_order) · [数学证明 · 延拓为自守特征标](/proof/notes?file=src%2FNew%2FSeesaw%2FIndexTypes.lean#l89-dataexists_char_hasweight)

## 位点与剩余域

### L18 Data.chosenEquiv

固定 $i$。$g_i\equiv1\bmod N_1d$，且 $\bar\pi_G\pi_G=g_i g_{1-i}$，其中另一个素数与 $g_i$ 互素。对 $a=\bar\pi_G$、$p=g_i$ 应用无穷位与同时含 $a,p$ 的有限位点的双射，便得到所选的等价。 [Lean 源码 · 将双射用于该素数和整元](/?file=src%2FNew%2FData%2FChosenPlaceLevels.lean&view=source&end=19#L17)

### L23 Data.card_chosenPlace

上一条给出选定位点集与无穷位集之间的双射。无穷位数定义为 $f$，所以每个 $g_i$ 的选定位点数都是 $f$。 [Lean 源码 · 双射保持有限集基数](/?file=src%2FNew%2FData%2FChosenPlaceLevels.lean&view=source&end=24#L21)

### L26 Data.v_N_eq_exp_neg_one

层素数 $N$ 满足 $N\equiv1\bmod N_1d$，所以 $N\nmid N_1d$。若 $w$ 在 $N$ 上方，则不分歧素数的计算给出 $\operatorname{ord}_w(N)=1$，其在完备域中的乘法赋值为 $\exp(-1)$。 [数学证明 · 不分歧素数的赋值](/proof/notes?file=src%2FNew%2FData%2FWeilDataOfE.lean#l100-parametersintvaluation_p) · [Lean 源码 · 在 $N$ 上方代入赋值结论](/?file=src%2FNew%2FData%2FChosenPlaceLevels.lean&view=source&end=28#L26)

### L30 Data.intValuation_pi

整元 $\pi$ 满足 $\pi\bar\pi=N$。若 $\pi\in w$，则 $N\in w$，且此处 $N$ 的赋值为一次。把 $a\bar a=pc$ 的赋值公式用于 $a=\pi$、$p=N$、$c=1$，得 $\operatorname{ord}_w(\pi)=1$。 [数学证明 · 整元和其共轭的赋值](/proof/notes?file=src%2FNew%2FData%2FWeilDataOfE.lean#l170-parametersintvaluation_eq_of_mul_star) · [Lean 源码 · 取互素余因子为 $1$](/?file=src%2FNew%2FData%2FChosenPlaceLevels.lean&view=source&end=32#L30)

### L36 Data.chosenGroupOrder

记 $M_k=\prod_{w\ \mathrm{chosen}}|\mathrm{GL}_{rt}(\mathbb F_w)|$。这是各选定位点的有限一般线性群直积的阶。统一分母预算使用这个整数，其因子可同时控制多种较小秩的群阶。 [Lean 源码 · 选定位点群阶的乘积](/?file=src%2FNew%2FData%2FChosenPlaceLevels.lean&view=source&end=36#L34)

### L38 Data.prod_q_chosenPlace

每个 $g_i$ 上方的剩余域都恰有 $g_i$ 个元素。选定位点的总乘积按 $i=0,1$ 分组，每组有 $f$ 项。因此 $\prod_{w\ \mathrm{chosen}}q_w=g_0^f g_1^f=g^f$。 [Lean 源码 · 按两颗素数分组并代入基数](/?file=src%2FNew%2FData%2FChosenPlaceLevels.lean&view=source&end=39#L38)

### L44 Data.chosenLevel

在有限阿代尔酉群的标准极大紧子群中，要求在每个选定位点的约化为恒等矩阵。所得是模 $\overline{\pi_G}$ 的主同余层。 [Lean 源码 · 选定位点的主同余子群](/?file=src%2FNew%2FData%2FChosenPlaceLevels.lean&view=source&end=44#L41)

### L46 Data.isChosen_star_iff

在 $w\mid g_i$ 时，$\bar\pi_G\pi_G=g_i g_{1-i}$ 且另一因子与 $g_i$ 互素，故 $w$ 恰包含 $\bar\pi_G,\pi_G$ 中一个。共轭位点包含 $\bar\pi_G$ 等价于原位点包含 $\pi_G$。因此 $\bar w$ 被选恰当且仅当 $w$ 未被选。 [数学证明 · 共轭整元恰有一个被该素理想整除](/proof/notes?file=src%2FNew%2FData%2FWeilDataOfE.lean#l164-parametersstar_mem_iff) · [Lean 源码 · 对选定位点应用此式](/?file=src%2FNew%2FData%2FChosenPlaceLevels.lean&view=source&end=47#L46)

## 主同余层与稳定子

### L51 Data.card_GL_dvd_chosenGroupOrder

设 $h\le rt$。取 $h$ 个坐标向 $rt$ 个坐标的单射。每个 $\mathrm{GL}_h(\mathbb F_w)$ 的元素在这组坐标上作原来的作用，在其余坐标上作恒等作用，给出到 $\mathrm{GL}_{rt}(\mathbb F_w)$ 的单射同态。对选定位点取直积，得到有限群的单射。因此源群阶整除目标群阶，后者按定义是 $\mathrm{chosenGroupOrder}$。 [Lean 源码 · 扩展矩阵、取直积并使用群阶整除](/?file=src%2FNew%2FData%2FChosenPlaceLevels.lean&view=source&end=54#L49)

### L56 Data.isConjApart_chosen

同一个位点若同时属于两个指标，它的剩余域大小既是 $g_0$ 又是 $g_1$，与二者不同矛盾。因此汇总两组选定位点的映射是单射。对每个所选位点，上一节的共轭判据又说明其共轭未被选，从而这组位点与其共轭不相交。 [Lean 源码 · 两组位点不重合且共轭不再被选](/?file=src%2FNew%2FData%2FChosenPlaceLevels.lean&view=source&end=57#L56)

### L59 Data.range_chosen

汇总映射的值按定义都包含 $\bar\pi_G$。反之，若 $w$ 包含 $\bar\pi_G$，它也包含 $\bar\pi_G\pi_G=g_0g_1$，由素理想性包含至少一个 $g_i$。因此 $w$ 出现在相应的选定位点组中。 [Lean 源码 · 展开选定位点及其所在素数](/?file=src%2FNew%2FData%2FChosenPlaceLevels.lean&view=source&end=60#L59)

### L62 Data.principalLevel_le_chosenLevel

若 $\bar\pi_G\mid a$，每个选定位点都包含 $a$。模 $a$ 的主同余群的元素在这些位点上降模为恒等，因而属于在全部选定位点上要求恒等的层。 [Lean 源码 · 利用生成元的整除传递局部同余条件](/?file=src%2FNew%2FData%2FChosenPlaceLevels.lean&view=source&end=63#L62)

### L67 Data.classAut_eq_bot_of_le_chosenLevel

记 $X=\log x$、$B=\log b$、$n_m=D.n(D.m)$。设 $K$ 包含于选定主同余层，秩 $h\le2n_m$。定号酉空间的无稳定子引理要求 $(2h)^{[E:\mathbb Q]}<\prod_w q_w$，这里的乘积遍历选定位点。因 $[E:\mathbb Q]=2f$，且上一节给出 $\prod_w q_w=g^f$，只需 $(4n_m)^2<g$。

尺度估计给出 $n_m\le e^{5.5X+12}$、$g\ge e^{20B}$，且 $B\ge10^{12}X$。所以 $\log((4n_m)^2)\le11X+24+\log 16<20B$，其中使用 $X\ge1$。由此满足无稳定子引理的前提。选定位点互异，且 $E$ 的无穷位数大于 $1$，所以对每个有限点，稳定子都平凡。 [引用引理 · 秩与剩余域乘积控制稳定子](/proof/notes?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean#l328-classaut_eq_bot) · [引用引理 · 秩与两颗素数的尺度界](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l161-%E6%9C%AB%E7%AB%AF%E7%A7%A9%E7%9A%84%E7%95%8C "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 代入所需的严格不等式](/?file=src%2FNew%2FData%2FChosenPlaceLevels.lean&view=source&end=70#L65)

### L75 Data.card_classAut_dvd_chosenGroupOrder

设秩 $h\le2n_m$，且 $K\subseteq K_f$。若 $\gamma$ 属于有限点 $g'K$ 的稳定子，则 $g'^{-1}\gamma g'\in K$，可在各选定位点降模，得到从稳定子到 $\prod_w\mathrm{GL}_h(\mathbb F_w)$ 的同态。若所有降模都为恒等，$g'^{-1}\gamma g'$ 属于选定主同余层，由上一条 $\gamma=1$。因此该同态单射，稳定子阶整除这个直积的阶。

此外 $2n_m\le rt$，因为 $n_m\le e^{5.5X+12}$，而 $rt=5r^2\ge5e^{10X}$，尺度给出的 $X$ 足够大使 $2e^{5.5X+12}\le5e^{10X}$。因此 $h\le rt$，用矩阵群阶的整除式，得稳定子阶整除 $\mathrm{chosenGroupOrder}$。 [Lean 源码 · 共轭后降模、核平凡与群阶整除](/?file=src%2FNew%2FData%2FChosenPlaceLevels.lean&view=source&end=79#L72)

### L81 Data.IsChosen.not_star

若 $w$ 被选，则 $w$ 在某个 $g_i$ 上方。应用共轭判据即得 $\bar w$ 未被选。 [Lean 源码 · 由所属素数使用共轭判据](/?file=src%2FNew%2FData%2FChosenPlaceLevels.lean&view=source&end=82#L81)

## 局部特征标和量级界

### L86 Data.omega_zpow_ne_one

在未选位点，$\omega_w=1$，故任意幂都平凡。在选定位点，$\omega_w$ 的阶为 $M_\omega$。因 $2^s=m^{22}$ 且 $m\ge2$，有 $8m<m^{22}\le N_1d\le M_\omega$。给定 $0<|n|\le8m$，$M_\omega$ 不整除 $n$，所以 $\omega_w^n$ 非平凡。 [Lean 源码 · 将非平凡条件化为阶的整除](/?file=src%2FNew%2FData%2FChosenPlaceLevels.lean&view=source&end=90#L84)

### L92 扭转模数的对数上界

令 $X=\log x$、$B=\log b$、$W=\log x_1$。尺度给出 $X\le W/10^6\le B^{1/6}/10^6$，且 $N_0,d\le P.c\le\log B/10^{12}$。故 $\log(N_0d)\le2\log B\le2\sqrt B$。由 $s\le32X$、$X\ge1$ 得 $s+6\le38X$，因此

$$
\log M_\omega=(s+6)\log(N_0d)
\le\frac{76}{10^6}\,B^{2/3}\le B/9.
$$

也就是 $M_\omega\le e^{B/9}$，给出所需的对数上界实例。 [参数常数支配 $N_0,d$](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l21-datac_ge) · [Lean 源码 · 合成模数的对数上界](/?file=src%2FNew%2FData%2FChosenPlaceLevels.lean&view=source&end=93#L92)

### L95 群阶对数的上界

有限域 $\mathbb F_w$ 上的可逆矩阵数不超过全部矩阵数 $q_w^{(rt)^2}$。因此

$$
\log\mathrm{chosenGroupOrder}
\le(rt)^2\sum_w\log q_w
=(rt)^2 f\log g.
$$

由已有尺度估计，$r\le e^{5X+3}$、$t\le e^{5X+8}$、$f\le e^{11X+(\log B)/5+P.c}$，且 $\log g\le22B\le e^{\log B+4}$。相乘，上界至多为 $e^{31X+26+(6/5)\log B+P.c}$。由 $X\ge100\log B$、$\log B\ge10^{12}P.c$ 及 $\log B\ge1$，附加的 $26+(6/5)\log B+P.c$ 不超过 $X$。群阶的对数非负，故其绝对值至多为 $e^{32X}$。 [引用引理 · 可逆矩阵数不超过矩阵数](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l363-card_gl_le) · [Lean 源码 · 用秩、位点数和素数尺度控制群阶](/?file=src%2FNew%2FData%2FChosenPlaceLevels.lean&view=source&end=98#L95)
