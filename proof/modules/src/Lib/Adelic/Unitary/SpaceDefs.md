# 阿代尔酉群、有限层及带标架 Hermitian 空间

以 $E$ 为数域，$\mathbb A_E$ 与 $\mathbb A_{E,f}$ 分别表示全阿代尔与有限阿代尔，$\widehat{\mathcal O}_E$ 表示有限整数阿代尔。酉群部分使用 CM 共轭。带标架空间在标准坐标下的有限型固定为单位型。 [定义 · 阿代尔标准型](#l126-stdform) · [定义 · 带标架的 Hermitian 空间](#l268-space)

### L20 matrix_ext_evalAt

若两个有限阿代尔矩阵在每个有限位取值相等，则每一对对应矩阵项在全部有限位相等。有限阿代尔由这些分量确定，故逐项相等即得矩阵相等。 [Lean 源码 · 将矩阵判等还原为逐项逐位判等](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=21#L20)

### L24 evalInf

先取全阿代尔的无穷部分，再在指定位置 $v$ 求值，得到到 $\mathbb C$ 的环同态。 [Lean 源码 · 复合无穷分量投影和逐位取值](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=24#L23)

### L26 matrix_ext_𝔸

全阿代尔数由各无穷分量和一份有限阿代尔分量共同确定。若两矩阵在这些投影下都相等，每个矩阵项的两类分量都相等，因此原矩阵相等。 [Lean 源码 · 逐项比较无穷端和有限端](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=27#L26)

### L31 locGL

对局部矩阵 $g$，把 $g-I$ 的各项放在有限位 $w$，再加全有限单位矩阵。所得矩阵在 $w$ 为 $g$，其余位为 $I$。因乘积也逐位计算，这是保单位的乘法映射，限制到可逆矩阵给群同态。 [Lean 源码 · 以单位加单位置矩阵构造局部嵌入](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=32#L29)

### L34 evalAt_locGL

在嵌入所用的 $w$ 求值，单位置矩阵恢复 $g-I$，与单位相加得 $g$。 [Lean 源码 · 在被选的有限位代入单点取值公式](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=35#L34)

### L37 evalAt_locGL_of_ne

在 $u\ne w$ 求值，附加的 $g-I$ 部分逐项为零，所以结果为单位矩阵。 [Lean 源码 · 在其他有限位读到恒等](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=38#L37)

### L40 GL_ext_evalAt

先将各位置的可逆矩阵相等取到底层矩阵，再用 L20 得两个有限阿代尔底层矩阵相同。可逆元由矩阵唯一确定，故群元相同。 [数学证明 · 有限阿代尔矩阵的逐位判等](#l20-matrix_ext_evalat) · [Lean 源码 · 将底层矩阵的判等提升到群元](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=41#L40)

### L45 isOpen_intGL

$\operatorname{GL}_n(\mathcal O)$ 要求矩阵和逆的所有分量都在 $\mathcal O$。矩阵阶数有限，整矩阵集合由开子环的有限坐标积给出。以可逆矩阵的矩阵与逆拓扑取原像，这个条件为开。 [Lean 源码 · 把整可逆群识别为开矩阵子环的单位群](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=46#L45)

### L50 isCompact_intGL

若 $\mathcal O$ 紧，矩阵及其逆的整系数都在两份紧矩阵盒中。两份矩阵互逆由两个乘积等于 $I$ 给出，是 Hausdorff 拓扑环上的闭条件。因而互逆对在紧积中闭且紧，再按可逆矩阵的单位拓扑读取，就得到整可逆群紧。 [Lean 源码 · 用紧矩阵子环的单位群紧性](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=51#L50)

### L56 isOpen_congruenceGL

假设整子环和模 $M$ 都开。指定行同余要求相应的矩阵与 $I$ 的差逐项属于 $M$。它们是有限个连续坐标映射下的开条件。与 L45 的整可逆条件相交，得到开同余群。 [Lean 源码 · 把行同余写成开矩阵条件的连续原像](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=57#L53)

### L61 eventually_congruenceGL_subset

假设 $M_i$ 沿给定滤子最终落入任意零点邻域。若 $g$ 属于相应的主同余群，则 $g-I$ 每项都在 $M_i$，从而这些矩阵一致趋向 $I$。同余群对逆封闭，所以同样的结论适用于 $g^{-1}$。单位拓扑由矩阵及逆共同诱导，因此对每个单位元邻域，足够小的同余群整个包含在其中。 [Lean 源码 · 先控制矩阵各项，再对逆使用子群封闭性](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=67#L59)

### L73 Kw

在有限位 $w$，$K_w$ 是 $\operatorname{GL}_n(E_w)$ 中矩阵及其逆均在局部整数环 $\mathcal O_w$ 的子群。 [Lean 源码 · 定义局部整可逆群](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=73#L71)

### L77 basicDoubleCoset

给非负整数 $j$，取局部可逆矩阵 $g$，要求 $g$ 整、$\varpi g^{-1}$ 整，且 $\det(g)$ 的加法估值为 $j$。这些条件筛出相应的基本 Hecke 双陪集，日后可由局部整初等因子识别。 [Lean 源码 · 三条矩阵与行列式的估值条件](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=78#L75)

### L83 Gf

有限阿代尔酉群为 $g\in\operatorname{GL}_n(\mathbb A_{E,f})$ 中满足 $g^*g=I$ 的矩阵。它继承子群运算、子空间拓扑与可测结构，在有限向量上按矩阵乘法作用。条件 $g^*g=I$ 是两个连续矩阵函数相等的闭条件，由此子群继承 Polish 性和第二可数性。向一般线性群及矩阵空间的强制转换分别取底层可逆矩阵及其矩阵。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=85#L83)

### L87 有限酉群作用的连续性

矩阵乘向量的每个项是有限个连续乘积之和。底层矩阵的读取连续，所以群元与向量共同变化时，作用连续。 [Lean 源码 · 由矩阵乘向量得到连续作用实例](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=87#L87)

### L90 派生实例 L90

若行列指标类型 $n$ 为空，则任意两个 $n\times n$ 矩阵逐项相等。可逆矩阵由其底层矩阵唯一决定，酉群元素又由底层可逆矩阵唯一决定。因此任意两个 $G_f(E,n)$ 元素相等，得到 `Subsingleton`。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source#L90)

### L92 Gf.coe_mul

有限酉群是一般线性群的子群，乘法使用底层矩阵的群乘法。故取底层可逆矩阵保持乘积。 [Lean 源码 · 展开子群乘法](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=92#L92)

### L94 Gf.coe_mul'

第二个因子直接写成单位型的酉群元时，它与有限酉群的表示相同，所取底层乘积仍逐因子展开。 [Lean 源码 · 读取两种等价群元写法的乘积](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=94#L94)

### L96 Gf.coe_inv

子群里的逆使用一般线性群的逆，所以先取逆再忘掉保型条件与先取底层再取逆相同。 [Lean 源码 · 展开子群的逆](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=96#L96)

### L98 Gf.coe_one

有限酉群的单位元是带有单位型保型证明的恒等矩阵，取底层即得恒等矩阵。 [Lean 源码 · 读取酉群单位元的底层](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=98#L98)

### L100 Gf.subtype_apply

包含同态的值就是原酉元的底层有限可逆矩阵。 [Lean 源码 · 展开子群包含同态](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=100#L100)

### L102 Gf.codRestrict_apply

若乘法映射的每个值都保持单位型，可以将值域缩到有限酉群。在点 $x$ 的值由 $f(x)$ 与相应保型证明组成。 [Lean 源码 · 读取值域限制后的群同态取值](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=103#L102)

### L105 Gf.val_ext

两个有限酉元的底层可逆矩阵相同时，保型条件只提供同一命题的证明，子类型中的元素相等。 [Lean 源码 · 通过底层矩阵比较有限酉元](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=105#L105)

### L109 Kf

将 $\operatorname{GL}_n(\widehat{\mathcal O}_E)$ 与有限阿代尔酉群取交，得到整紧子群 $K_f$。等价地，它由保持标准有限整数格的酉元组成。 [Lean 源码 · 将整可逆群限制到有限酉群](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=109#L107)

### L115 GInf

给定符号向量 $s$，每个无穷位取一份保持 $\operatorname{diag}(s)$ 的复矩阵群。在全部无穷位取乘积，定义 $G_\infty(E,s)$。 [Lean 源码 · 定义无穷位保型群的乘积](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=115#L113)

### L119 G

阿代尔标准酉群定义为 $G_\infty(E,s)\times G_f(E,n)$。无穷部分保持符号对角型，有限部分保持单位型。 [Lean 源码 · 定义无穷与有限两个群的直积](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=119#L117)

### L122 有限酉元的阿代尔嵌入

一个有限酉元 $k$ 嵌入全阿代尔群时取 $(1,k)$，即无穷各位为恒等、有限位保持 $k$。 [Lean 源码 · 将有限群元附上无穷恒等分量](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=122#L121)

### L126 stdForm

令 $\varepsilon_s$ 为对角阿代尔矩阵。第 $i$ 个对角项在每个无穷位取 $s_i\in\{1,-1\}$，在每个有限位取 $1$。因此 $\varepsilon_s$ 在无穷位是 $\operatorname{diag}(s)$，在有限位是 $I$。 [Lean 源码 · 定义无穷符号型和有限单位型的统一矩阵](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=126#L124)

### L132 HasLevel

函数 $F$ 有有限层 $K$，意思是对任意 $k\in K$ 与 $g\in G$，$F(g(1,k))=F(g)$。即 $F$ 在形如 $g(1,K)$ 的陪集上恒定。 [Lean 源码 · 用有限右平移定义层条件](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=133#L130)

### L137 heckeGL

对局部群的表示 $\pi$，以第 $j$ 个基本双陪集的指标函数作为 Hecke 函数。对商集 $\operatorname{GL}_n(E_w)/K_w$，用指标值加权 $\pi$ 在代表元的作用，并取相应有限求和。 [Lean 源码 · 作用于表示的指标函数 Hecke 算子](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=138#L135)

### L140 evalAt_star_GL

在 $w$ 取 $g^*$ 的分量时，先在共轭位 $u$ 取 $g$，然后逐系数使用局部共轭映射到 $w$，最后转置。这是有限阿代尔共轭转置逐项的定义。 [Lean 源码 · 比较共轭位置和矩阵转置](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=141#L140)

### L143 evalAt_star_locGL

若 $u$ 的共轭位与 $w$ 不同，则 $u$ 的共轭位上，$\operatorname{locGL}_w(g)$ 的分量为单位。由 L140，在 $u$ 读取其共轭转置仍为单位。 [Lean 源码 · 将单位置矩阵的共轭支撑移到共轭位](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=144#L143)

### L147 Gf.atPlace

先忘去有限酉元的保型条件，再逐项取有限位 $w$ 的矩阵分量。系数取值为环同态，因而所得在局部可逆群中且保持乘法。 [Lean 源码 · 定义有限酉元的局部读取同态](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=148#L146)

### L152 atSplit

设 $w\ne\bar w$。将局部矩阵 $g$ 放在 $w$，将其逆的共轭转置放在 $\bar w$，其余位取单位。在全有限阿代尔上写成 $\operatorname{locGL}_w(g)\operatorname{locGL}_w(g^{-1})^*$。两因子支撑不交。在这对共轭位上，一个分量是另一个分量的逆的共轭转置，因此保型。逐位求值保持乘法，其中共轭位的取逆和转置各反转一次因子的顺序。由逐位判等得到到有限酉群的同态。 [数学证明 · 有限可逆矩阵的逐位判等](#l40-gl_ext_evalat) · [Lean 源码 · 组装互为共轭的两个位置并检查保型](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=154#L150)

### L158 atPlace_atSplit

在 $w$ 求值，第一因子 $\operatorname{locGL}_w(g)$ 还原 $g$，另一个因子支撑在 $\bar w$，此处为单位。故读回原局部矩阵。 [Lean 源码 · 在分裂位只保留第一个因子](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=159#L156)

### L165 Kf.map

$K_f$ 的矩阵及其逆都整。对它们逐项施加环同态 $\widehat{\mathcal O}_E\to R$，两个乘积等式仍成立，所以结果为 $R$ 上的可逆矩阵，同时得到群同态。 [Lean 源码 · 在整可逆矩阵上应用给定环同态](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=166#L163)

### L170 Gf.supportedOn

对每个 $w\notin S\cup\bar S$，要求局部读取为单位，即属于该读取同态的核。对所有这些位取核的交，得到支撑于 $S\cup\bar S$ 的子群。 [Lean 源码 · 用指定位置的局部读取核定义支撑子群](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=170#L168)

### L174 localLevel

给每个有限位置一个局部子群 $K_w$。在 $S$ 上要求 $g_w\in K_w$，其余位置保留原有限酉群条件。逐位封闭性给出一个子群，默认 $K_w$ 为局部整数可逆群。 [Lean 源码 · 交合各指定有限位的群条件](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=175#L172)

### L179 Gf.trivialOn

取 $S$ 上所有局部读取同态的核的交。这表示 $S$ 上各位置的分量为单位。酉性也使共轭位置的分量为单位。 [Lean 源码 · 定义指定位置上的平凡子群](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=179#L177)

### L185 Kf.reduceAt

对 $K_f$ 用 L165 的逐项映射，环映射取有限整阿代尔到 $w$ 的剩余域的约化。这给从 $K_f$ 到剩余域可逆矩阵群的同态。 [Lean 源码 · 将整矩阵及其逆约化到剩余域](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=185#L183)

### L187 mem_localLevel

局部层按定义就是在每个 $w\in S$ 上读到 $K_w$ 成员的元素集合。展开定义得到所述当且仅当。 [Lean 源码 · 读取局部层的成员条件](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=187#L187)

### L189 mem_Kf

有限酉元的逆等于其共轭转置，因此原矩阵各项整时，整数阿代尔的共轭稳定性使逆也整。故 $K_f$ 的成员关系可只用原矩阵的整性检查。 [Lean 源码 · 用共轭转置给出逆的整性](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=190#L189)

### L192 isOpen_Kf

有限整数阿代尔 $\widehat{\mathcal O}_E$ 开。用 L45 得整可逆群开，沿有限酉群的子群包含取原像，即得 $K_f$ 开。 [Lean 源码 · 在有限酉群中取整可逆群的开原像](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=192#L192)

### L195 isCompact_Kf

有限整数阿代尔紧。L50 给整可逆群紧，而酉性是连续保型式的闭条件。取交后仍紧，并通过子类型拓扑得到有限酉群中的紧子群 $K_f$。 [Lean 源码 · 将整可逆的紧性与保型的闭性结合](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=196#L194)

### L200 IsLevel

有限酉群的子群 $K$ 是层，条件是 $K$ 包含在标准整群 $K_f$ 中，且 $K$ 在有限酉群上开。 [Lean 源码 · 定义有限层的包含与开性条件](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=202#L198)

### L204 标准整子群是有限层

$K_f$ 包含在自身，并由 L192 可知它是开子群。两条条件给 $K_f$ 的层实例。 [Lean 源码 · 以自包含和已证开性构造实例](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=204#L204)

### L208 stdLevelIndex

对有限酉子群 $K$，标准层指数为 $[K_f:K\cap K_f]$。Lean 的相对指数采用自然数值，指数无限时以 $0$ 表示。 [Lean 源码 · 用子群相对指数定义标准层指数](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=208#L206)

### L212 mkAdelicGL

给各无穷位的可逆矩阵与一个有限可逆矩阵。逐矩阵项合成阿代尔系数，再由各分量逆矩阵合成其逆。逐位乘法保持合成，所以这是群同态。 [Lean 源码 · 从无穷和有限的系数逐项构造全阿代尔矩阵](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=214#L210)

### L218 G.toUnitary

从 $G_\infty\times G_f$ 合成底层阿代尔矩阵。各无穷位保持符号型，有限位保持单位型，逐位判等给矩阵保持 $\varepsilon_s$。反过来，一个全阿代尔保型矩阵逐位读取后分别落入对应两个群。读取和合成互逆，且乘积都逐位保持，故得到群同构。 [数学证明 · 阿代尔标准型的各位取值](#l126-stdform) · [Lean 源码 · 用组装和读取给出双向同态](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=223#L216)

### L226 G.mat

先通过 L218 将 $g$ 化为全阿代尔标准型的保型可逆矩阵，再取其底层矩阵。 [Lean 源码 · 定义全阿代尔酉元的矩阵表示](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=226#L225)

### L228 G.mat_fst

合成矩阵的第 $(i,j)$ 项在无穷位 $w$ 的取值，就是 $g_\infty(w)$ 的该矩阵项。 [Lean 源码 · 读取无穷位矩阵元素](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=228#L228)

### L230 G.mat_snd

合成矩阵的第 $(i,j)$ 项的有限部分，就是 $g_f$ 的第 $(i,j)$ 项。 [Lean 源码 · 读取有限位矩阵元素](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=230#L230)

### L232 G.mat_one

群同构及底层矩阵映射都保持单位，故 $G$ 的恒等元的底层矩阵是 $I$。 [Lean 源码 · 将群单位映成矩阵单位](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=232#L232)

### L234 G.mat_mul

L218 保持群乘法，取底层矩阵也保持乘积。因此 $(gk)$ 的矩阵是 $g$ 的矩阵乘 $k$ 的矩阵。 [Lean 源码 · 复合两份保持乘法的映射](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=234#L234)

### L236 G.continuous_mat

矩阵合成的每一项由无穷与有限坐标的连续投影合并。有限阶矩阵的拓扑是逐项拓扑，因此整体矩阵映射连续。 [Lean 源码 · 展开矩阵合成并证明连续](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=237#L236)

### L239 有限阿代尔可逆群的 Polish 结构

矩阵空间是有限个有限阿代尔空间的积，具有可分完备可度量性。可逆矩阵的单位拓扑可看作矩阵与其逆构成的互逆对空间。两个乘积等于单位的条件闭，故此空间继承 Polish 结构。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source#L239)

### L241 派生实例 L241

有限酉群 $G_f$ 是可逆矩阵群中满足 $g^*g=I$ 的闭子群。由 `isClosed_U` 及闭子空间的局部紧性，$G_f$ 局部紧。其子空间可测结构为 Borel 结构，乘法和逆沿子群限制后仍连续。每个无穷位的酉群同理，所用的无穷指标集有限。因此这些性质也由 $G=G_\infty\times G_f$ 继承。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source#L241)

### L243 IsLevel.isCompact

开子群也闭，因为其补是其他开陪集的并。层子群包含于紧群 $K_f$，且在其中闭，故紧。 [Lean 源码 · 将开层子群作为标准紧群的闭子集](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=244#L243)

### L246 有限层是紧空间

由 L243，层的底层集合紧。沿子类型拓扑把集合紧性传给该层自身，得到紧空间实例。 [Lean 源码 · 把紧集合变成紧子群空间](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=246#L246)

### L249 有限酉群的归一化 Haar 测度

$K_f$ 既紧且开，并有非空内部。以它作为归一化紧邻域构造有限酉群的左 Haar 测度，使该集合体积为 $1$。 [Lean 源码 · 使用标准整子群归一化有限 Haar 测度](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=250#L248)

### L252 有限酉群测度的 Haar 性质

上一条选定的测度由 Haar 构造给出，在整个有限阿代尔酉群上左平移不变，并具有 Haar 测度的局部有限性和非空开集的正测度性质。 [Lean 源码 · 读取所构造测度的 Haar 实例](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=252#L252)

### L256 volume_Kf

Haar 测度就是用 $K_f$ 作归一化紧集选取的，因此 $\operatorname{vol}(K_f)=1$。 [Lean 源码 · 应用 Haar 构造的归一化等式](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=256#L254)

### L268 Space

带标架的 Hermitian 空间由有理矩阵 $J$ 和全阿代尔可逆标架 $x$ 给定，要求

$$
x^*Jx=\varepsilon_s .
$$

这里 $J$ 逐项嵌入阿代尔。该等式使 $x$ 成为标准坐标到有理型坐标的变换。 [数学证明 · 无穷与有限的标准型](#l126-stdform) · [Lean 源码 · 规定有理型、标架与 Gram 等式](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=271#L266)

### L278 Space.toRatCoords

若 $g$ 保持 $\varepsilon_s$，则 $xgx^{-1}$ 保持 $J$，因为 $x^*Jx=\varepsilon_s$。反向由 $x^{-1}$ 共轭给出。因此标准阿代尔群同构到有理型的阿代尔酉群。 [Lean 源码 · 由 Gram 等式构造保型共轭同构](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=278#L277)

### L282 Space.ratEmbed

先将 $J$ 的有理酉元 $\gamma$ 对角嵌入全阿代尔，再使用 L278 的逆同构，将它写成标准坐标的 $x^{-1}\gamma x$。两步均为群同态。 [Lean 源码 · 先嵌入有理矩阵再返回标准坐标](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=282#L280)

### L286 Space.embFin

在有理嵌入 $x^{-1}\gamma x$ 后只取有限分量。有限投影保持群乘法，得到有理酉群到 $G_f$ 的同态。 [Lean 源码 · 将有理嵌入复合有限投影](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=286#L284)

### L290 Space.Γ

标准坐标中的有理子群 $\Gamma$ 是 L282 的像，元素形如 $x^{-1}\gamma x$，$\gamma$ 保持有理型 $J$。 [Lean 源码 · 取有理酉群嵌入的像](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=290#L288)

### L294 Space.Γf

取有理酉群的有限投影 L286 的像，即全有理子群在 $G_f$ 的有限分量所成子群。 [Lean 源码 · 取有限有理嵌入的像](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=294#L292)

### L297 Space.vecAtPoint

有理向量 $y$ 逐项对角嵌入阿代尔，再乘标架 $x^{-1}$，变为标准坐标 $x^{-1}y$。这对数域嵌入半线性。 [Lean 源码 · 复合向量的对角嵌入与逆标架](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=298#L296)

### L302 Space.baseLattice

基格由有理向量 $y$ 中满足 $(x^{-1}y)_f\in\widehat{\mathcal O}_E^n$ 的那些向量组成，也就是 $E^n\cap x_f\widehat{\mathcal O}_E^n$。因为整数格对加法与取负封闭，定义得到加法子群。 [Lean 源码 · 由标准坐标的有限整性定义有理基格](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=303#L300)

### L310 stdSpace

在秩 $n$ 取有理型 $J=I$、标架 $x=I$、无穷符号全正。其 Gram 在各位都是单位型，因此满足带标架空间的 Gram 等式，基格为标准整数格。 [Lean 源码 · 构造标准正定空间](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=310#L309)

### L314 mass

在秩 $\ell$ 的标准正定空间上，以有限有理群 $\Gamma_f$ 和标准整群 $K_f$ 取双陪集。对常数函数 $1$ 使用类别求和，每个类按稳定子自同构群阶数的倒数加权。这定义标准格属的质量。 [Lean 源码 · 取标准正定空间上的加权双陪集和](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=314#L312)

### L320 stdEmbFin

在标准空间标架为单位，因此 L286 的标准坐标共轭也为恒等。有理矩阵只需逐项嵌入有限阿代尔，即得此同态。 [Lean 源码 · 将有限有理嵌入专门化到标准空间](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=320#L318)

### L324 stdRatPoints

标准有限有理点群是上一同态的像，由所有保持有理单位型的矩阵的有限阿代尔像构成。 [Lean 源码 · 取标准空间有限有理点的子群](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean&view=source&end=324#L322)
