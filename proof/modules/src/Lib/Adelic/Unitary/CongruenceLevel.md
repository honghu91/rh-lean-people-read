# 阿代尔同余层与局部 Iwahori 分解

令 $E$ 为数域，$\widehat{\mathcal O}_E$ 为有限整阿代尔环，$K_f$ 为标准整酉子群。先构造由整体模数和有限多个剩余条件给出的层，并比较其指数。局部部分在离散赋值域 $F$ 上用逐行消元构造 Iwahori 分解，再导出优势对角元的算子乘法。

整体层用到局部分量的支撑分解，局部算子则用到紧群平均消去稳定因子的公式。 [有限酉群的支撑分解](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean#l108-gfexists_supportedon_mul_trivialon) · [紧群平均的因子消去](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FCompactMean.lean#l59-map_compactmean_of_factor)

## 整体模数与多位点约化

### L34 GL_map_surjective

设 $f:R\to S$ 是满射的局部环同态，即它反映单位。将一个 $S$ 上的可逆矩阵逐项提升到 $R$，得到矩阵 $A$。$\det A$ 的像是原矩阵的行列式，因而可逆。局部性使 $\det A$ 自身可逆，所以 $A$ 是所需的可逆提升。 [Lean 源码 · 逐项提升并用行列式判别可逆性](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=36#L34)

### L39 reduceGL

对局部整可逆矩阵应用整环到剩余域的环同态，得到 $\operatorname{GL}_n(\mathcal O_w)\to\operatorname{GL}_n(k_w)$。 [Lean 源码 · 定义可逆矩阵的逐项约化](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=39#L38)

### L41 reduceGL_surjective

整环到剩余域的商映射满射且反映单位，由 L34 可以提升任意剩余可逆矩阵。把提升视为局部域里的整可逆矩阵，即得到所需原像。 [Lean 源码 · 应用局部环提升并嵌入局部域](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=42#L41)

### L44 isUnit_algebraMap_finAdele

非零整数 $a$ 在域 $E$ 内有逆。沿 $E\to\mathbb A_{E,f}$ 映射该单位，其逆的像就是 $a$ 在有限阿代尔中的逆。 [Lean 源码 · 映射数域中的非零单位](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=45#L44)

### L49 mem_span_iff_valuation_le

有限阿代尔 $y$ 属于 $a\widehat{\mathcal O}_E$，等价于每个有限位 $u$ 都有 $v(y_u)\le v(a_u)$。这是逐位写成 $y_u=a_u x_u$ 且 $x_u$ 整的条件。因为所有 $v(a_u)\le1$，它首先蕴含 $y$ 整。在不整除 $a$ 的位点，$v(a_u)=1$，此处的条件已经由 $y$ 的整性给出。因此只需在整除 $a$ 的位点另加 $v(y_u)\le v(a_u)$。 [Lean 源码 · 将整体理想成员关系拆为局部条件](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=52#L47) · [有限阿代尔的逐位整除判据](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l107-exists_eq_mul_iff_v_le)

### L56 Kf.map_apply

$K_f$ 的元素带有条目整性的证明。向目标环映射矩阵时，第 $(i,j)$ 个条目就是将 $f$ 应用于该整条目所得的值。 [Lean 源码 · 展开整可逆矩阵的映射](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source#L56)

### L58 Kf.map_eq_one

映像矩阵等于 $I$，恰当每个条目的像等于对应的恒等矩阵条目。由于 $f$ 是环同态，这等价于每个差项 $g_{ij}-I_{ij}$ 被 $f$ 送到零。 [Lean 源码 · 逐项改写等于恒等矩阵](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=59#L58)

### L63 principalLevel

定义 $K(a)$ 为 $K_f$ 中满足 $g-I\in M_n(a\widehat{\mathcal O}_E)$ 的子群。它是整一般线性群的同余子群在有限酉群中的原像。 [Lean 源码 · 将同余子群限制到酉群](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=64#L61)

### L68 map_eq_one_of_principalLevel

若 $g\in K(a)$ 且 $f(a)=0$，则每个差项都是 $a$ 的倍数，所以 $f$ 将其送到零。由 L58，矩阵映像是恒等元。 [Lean 源码 · 用环同态的核对倍数封闭](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=69#L68)

### L72 isOpen_congruenceGL_span

若 $a\ne0$，由 L44，乘以 $a$ 在有限阿代尔环中是同胚。因此开子环 $\widehat{\mathcal O}_E$ 的像 $a\widehat{\mathcal O}_E$ 开。对有限个矩阵差项施加这个条件，得到一般线性群中的开同余子群。 [Lean 源码 · 用单位的乘法将整环送到开集合](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=74#L72)

### L76 isOpen_principalLevel

$K(a)$ 是 L72 中开同余子群沿酉群包含映射的原像。包含映射连续，故 $K(a)$ 开。 [Lean 源码 · 取开同余子群的原像](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=77#L76)

### L79 principalLevel_le_Kf

$K(a)$ 的成员条件首先要求属于 $K_f$，因此 $K(a)\subseteq K_f$。 [Lean 源码 · 投影主层定义的第一个条件](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source#L79)

### L81 非零模数的主同余层

对 $a\ne0$，L76 和 L79 分别提供开性及包含于 $K_f$，这两个条件给出主同余层的层结构。 [Lean 源码 · 合并开性与整子群条件](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=82#L81)

### L84 principalLevel_le_of_dvd

若 $b=ac$，则 $b y=a(cy)$，而 $c$ 与 $y$ 均整时 $cy$ 仍整。因此每个模 $b$ 的矩阵差项也属于 $a\widehat{\mathcal O}_E$，给出 $K(b)\subseteq K(a)$。 [Lean 源码 · 将整条目乘以整除关系中的商](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=86#L84)

### L89 exists_principalLevel_subset

给定有限酉群中恒等元的邻域，从一般线性群中选出一个邻域，其在酉群中的原像包含于给定邻域。有限阿代尔的整倍数 $M\widehat{\mathcal O}_E$ 给出零点邻域基，因而某个非零整数 $M$ 的一般线性同余子群落在所选邻域内。取它在酉群中的原像，即得 $K(M)$ 的包含关系。 [Lean 源码 · 将一般线性同余邻域基拉回酉群](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=92#L88) · [有限阿代尔一般线性群的同余邻域基](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean#l17-exists_congruencegl_subset)

### L94 有限酉群的非阿基米德群结构

由 L89，任意恒等元邻域都包含某个主同余子群。由 L76，该子群是开的，故开子群给出恒等元处的邻域基。 [Lean 源码 · 为每个邻域取其中的开主层](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=95#L94)

### L97 Kf.reduceAt_eq_of_atPlace

若 $k$ 在 $w$ 的分量来自整可逆矩阵 $t$，则整体逐项约化等于先取这一局部分量再约化 $t$。两种计算对每项取的是同一个局部整元素的剩余类。 [Lean 源码 · 将整体约化识别为局部分量的约化](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=98#L97)

### L100 Kf.reduceAt_eq_one_of_atPlace

在 L97 取 $t=I$。恒等矩阵的约化仍是恒等矩阵。 [Lean 源码 · 代入局部恒等分量](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=101#L100)

### L107 IsConjApart

对位点族 $w_i$，要求指标到位点的映射单射，且任一 $\bar w_i$ 都不等于任何 $w_j$。特别地每个 $w_i$ 都与自己的共轭位点不同。 [Lean 源码 · 记录单射与共轭分离条件](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=109#L105)

### L113 Kf.reduceFamily

将各位点的约化组合，得到 $K_f\to\prod_i\operatorname{GL}_n(k_{w_i})$，其第 $i$ 个分量为 $w_i$ 处的约化。 [Lean 源码 · 合并各位点映射](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=113#L111)

### L117 levelOf

固定剩余群乘积的子群 $H$，先在 $K_f$ 中取 $H$ 的约化原像，再经包含映射视为有限酉群的子群。 [Lean 源码 · 构造由剩余子群切出的层](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=117#L115)

### L121 levelOf_le_Kf

L117 中的像沿 $K_f$ 的包含映射取得，因此层包含于 $K_f$。 [Lean 源码 · 用包含映射的像界](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source#L121)

### L123 mem_levelOf

展开 L117 的像与原像，$g$ 属于该层当且仅当 $g$ 可以作为 $K_f$ 的元素，且它的约化族属于 $H$。 [Lean 源码 · 展开子群的像和原像](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source#L123)

### L127 levelOf.reduction

将该层先包含入 $K_f$，再取约化族。由 L123，像在 $H$ 内，因此余域可收窄到 $H$。 [Lean 源码 · 限制约化映射的定义域与余域](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=128#L126)

### L130 inf_trivialOn_le_levelOf

若 $g\in K_f$ 且在每个 $w_i$ 的分量为 $I$，L100 使各约化为 $I$。约化族是单位元，故属于任意子群 $H$，由 L123 得 $g$ 在该层。 [Lean 源码 · 将指定局部分量的平凡性送入约化核](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=131#L130)

### L133 principalLevel_le_levelOf

若模数 $a$ 属于每个 $w_i$ 的素理想，则各约化都将 $a$ 送到零。于是由 L68，$K(a)$ 中的每个矩阵的约化族都是单位元，因而落入 $H$。 [Lean 源码 · 把整体主同余条件逐位送入约化核](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=134#L133)

### L138 isOpen_levelOf

当指标集有限时，$\mathcal O_E/\bigcap_i w_i$ 嵌入有限个剩余域的乘积，因此有限。其加法群的阶 $M$ 非零，且 $M\cdot1=0$ 在商中成立。取 $a=M$，它属于每个 $w_i$，所以由 L133，$K(a)$ 包含在该层。$K(a)$ 开，而含它的子群是其开陪集的并，故该层开。 [Lean 源码 · 取理想交的绝对范数并使用主层开性](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=140#L138)

### L142 有限剩余条件给出的层结构

L121 给出包含于 $K_f$，L138 给出开性。合在一起，剩余条件定义的子群是有限酉群的层。 [Lean 源码 · 组装层结构的两个条件](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source#L142)

### L144 relIndex_ne_zero_of_isLevel

层 $K$ 在紧群 $K_f$ 中开。$K_f$ 被开陪集覆盖，从中取有限子覆盖，便知陪集数有限。陪集中有恒等陪集，故相对指数非零。 [Lean 源码 · 在紧整酉群中使用开子群的有限指数](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=145#L144)

### L150 reduceFamily_atSplit

通过分裂位点嵌入将局部整元 $k$ 放在 $w_i$，将由酉条件确定的伴随逆分量放在 $\bar w_i$。单射与共轭分离保证其余选定位点的分量均为 $I$。因此第 $i$ 个约化是 $\bar k$，其余约化都是 $I$。 [Lean 源码 · 在指定和其余位点分别计算分裂嵌入](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=152#L150) · [分裂分量嵌入的定义](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l152-atsplit)

### L154 exists_reduceFamily_eq

对任意剩余族 $s=(s_i)$，用 L41 为每个 $s_i$ 选局部整可逆提升，再按 L150 嵌入。由于指标集有限，可把这些嵌入相乘。每个嵌入只在 $w_i,\bar w_i$ 有支撑，故乘积也在规定支撑内，且约化族恰为 $s$。 [Lean 源码 · 用逐分量提升证明限制支撑的约化满射](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=156#L154)

### L159 relIndex_levelOf

将由 $H$ 定义的层拉回 $K_f$，得到约化映射的原像子群。L154 说明约化满射，因此该原像在 $K_f$ 中的陪集与 $H$ 在剩余群乘积中的陪集双射，给出相对指数等于 $H$ 的指数。 [Lean 源码 · 应用满射下原像子群的指数公式](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=160#L158)

## 局部约化子群与 Iwahori 分解

记 $\mathcal O$ 为局部赋值环，$\mathfrak p=\{x:v(x)<1\}$，$k=\mathcal O/\mathfrak p$。这里 $v$ 是乘法赋值。

### L174 permGL

置换 $\sigma$ 对应矩阵 $P_\sigma$，满足 $P_\sigma e_i=e_{\sigma(i)}$。复合置换对应矩阵相乘，逆矩阵由逆置换给出。 [Lean 源码 · 将置换矩阵同态取值到可逆矩阵](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=174#L172)

### L176 permGL_mem_intGL

置换及其逆的矩阵只有 $0$ 和 $1$ 两种条目，因此都在任意给定子环 $O$ 内，给出整可逆性。 [Lean 源码 · 在子环中取同一置换矩阵作为原像](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source#L176)

### L178 diagGL_mul_permGL

两边作用于 $e_i$ 时都给出 $t_{\sigma(i)}e_{\sigma(i)}$。因此 $D(t) P_\sigma=P_\sigma D(t\circ\sigma)$。 [Lean 源码 · 比较对角元和置换在各列的作用](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source#L178)

### L187 permGL_mul_transvectionGL

矩阵 $I+a E_{ij}$ 对第 $j$ 个基向量增加第 $i$ 个基向量的 $a$ 倍。用置换矩阵共轭后，相应位置变为 $\sigma(i),\sigma(j)$，所以 $P_\sigma(I+aE_{ij})=(I+aE_{\sigma(i),\sigma(j)})P_\sigma$。 [Lean 源码 · 逐项重排初等矩阵的坐标](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=188#L187)

### L190 赋值环的局部环结构

赋值环的非单位正是严格小于单位阈值的元素，组成唯一极大理想。此处沿用赋值环已有的局部环实例。 [Lean 源码 · 调用赋值环的局部性](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source#L190)

### L192 residue_eq_zero_iff_lt

剩余类为零等价于原元素属于极大理想。在乘法赋值中正是 $v(a)<1$。 [Lean 源码 · 将与零的剩余类相等改写为赋值条件](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=193#L192)

### L195 residue_eq_one_iff_lt

剩余类为 $1$ 等价于 $a-1$ 的剩余类为零。由 L192 得 $v(a-1)<1$。 [Lean 源码 · 使用与 $1$ 的差的赋值判据](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=196#L195)

### L202 紧整环的剩余域有限

紧的赋值环被极大理想的开陪集覆盖，紧性给出有限子覆盖，因此剩余域有限。源码通过紧赋值环已有的主理想环及有限性实例取得这一结论。 [Lean 源码 · 引入紧赋值环的结构并取得有限性](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source#L202)

### L206 residuePreimage

设性质 $P$ 在整矩阵上等价于约化落入剩余子群 $H$，取由此原像给出的局部子群。它包含约化等于 $I$ 的主同余子群。后者由 $v(g_{ij}-I_{ij})<1$ 的开条件给出，故包含它的子群开。 [Lean 源码 · 构造剩余原像并用开主同余子群证明其开性](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=210#L204)

### L214 blockParahoric

给坐标赋予块指标 $b(i)$。要求当 $b(j)<b(i)$ 时，整矩阵的 $(i,j)$ 项落入 $\mathfrak p$。约化后这是块上三角条件，故相应子群是剩余抛物子群的原像。 [Lean 源码 · 取块抛物子群的剩余原像](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=215#L212)

### L222 dominantTorus

定义优势对角幺半群为满足 $i\le j\Rightarrow v(t_i)\le v(t_j)$ 的 $t\in(F^\times)^n$。单位族满足条件，两族相乘时各赋值相乘，保持这些不等式。 [Lean 源码 · 用乘法保持赋值的单调性](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=223#L220)

### L226 isCompact_residuePreimage

开子群的补集是其余开陪集的并，因而它自身闭。L206 的子群位于整可逆群中，而后者在整环紧时是紧集。因此该子群作为闭子集也紧。 [Lean 源码 · 在紧整可逆群内取闭子群](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=228#L226)

### L230 块抛物原像的紧性

L214 是 L206 的一个特例。把 L226 的紧性按子空间拓扑转成紧空间实例。 [Lean 源码 · 取得块层的紧空间结构](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source#L230)

### L234 proIwahori

$I_1$ 定义为剩余单位上三角群的原像，即要求矩阵整可逆，下三角条目约化为零，对角条目约化为 $1$。 [Lean 源码 · 用单位上三角剩余群定义 $I_1$](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=235#L232)

### L237 pro-p Iwahori 子群的紧性

$I_1$ 是 L206 的剩余原像，故由 L226，在整环紧时它也紧。 [Lean 源码 · 将剩余原像的紧性传给 $I_1$](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source#L237)

### L240 isOpen_proIwahori

直接取 L206 为剩余单位上三角群给出的开性。 [Lean 源码 · 提取该剩余原像的开性](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source#L240)

### L244 IsExponent

记 $P$ 为 $I_1$ 上的平均算子。线性形式 $\ell$ 满足指数关系，意即对每个优势 $t$ 与向量 $x$，有 $\ell(\rho(D(t))P x)=\xi(t)\ell(x)$。在 $t=1$ 时得到 $\ell P=\ell$，所以在线性形式上包含 $I_1$ 不变性。限制到固定向量，即读出对角作用的特征值关系。 [Lean 源码 · 定义带 $I_1$ 平均的指数等式](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=245#L242)

### L249 IsIwahoriEigen

向量 $x$ 须非零且被 $I_1$ 固定。对每个优势 $t$，还要求先作用 $\rho(D(t))$ 再取平均，所得等于 $\xi(t)x$。 [Lean 源码 · 记录共同特征向量的三项条件](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=250#L247)

### L254 normAbsChar

令 $q$ 为剩余域的基数。局部绝对值字符给 $x\in F^\times$ 赋值 $q^{-\operatorname{ord}(x)}$，视作复数单位。因为 $\operatorname{ord}(xy)=\operatorname{ord}(x)+\operatorname{ord}(y)$，取值乘法相容。 [Lean 源码 · 对乘法赋值的指数应用整数幂加法](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=255#L252)

### L259 torusChar

编号 $i=0,\ldots,N-1$ 时，先将每个字符 $\theta_i$ 乘上 $|\cdot|^{N-1-i}$，再形成乘积字符 $t\mapsto\prod_i\theta_i(t_i)|t_i|^{N-1-i}$。每个坐标的扭转可逆，而乘积字符可由其在单坐标上的限制恢复，因此这是双射。 [Lean 源码 · 先逐项扭转再使用乘积字符等价](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=260#L257)

### L262 torusChar_mulSingle

若只有第 $i$ 个坐标取 $x$，其余字符都在单位元取值 $1$。所以乘积只剩 $\theta_i(x)|x|^{N-1-i}$。 [Lean 源码 · 消去所有单位坐标因子](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=264#L262)

### L267 exists_proIwahori_coe_eq

若矩阵 $M$ 条目都整，下三角在 $\mathfrak p$，且对角元模 $\mathfrak p$ 为 $1$，则 $\bar M$ 的行列式为 $1$。由局部环的单位判据，$\det M$ 是整单位，所以能把 $M$ 视为整可逆矩阵。它的约化符合 L234，因而给出所需的 $I_1$ 元素。 [Lean 源码 · 由上三角约化的单位行列式恢复整可逆矩阵](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=270#L267)

### L273 mem_proIwahori

若 $g\in I_1$，定义直接给出逐项整性、下三角条目在 $\mathfrak p$、对角差项在 $\mathfrak p$。反过来，给定这三个条件可用 L267 取得同矩阵的 $I_1$ 元素，由矩阵决定群元。 [Lean 源码 · 在三个逐项条件和群成员关系之间转换](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=275#L273)

### L281 mem_proIwahori_iff_of_unitriangular

若 $g$ 已是单位上三角矩阵，则下三角条件与对角条件都自动成立。L273 的整性要求只须检查严格上三角位置。 [Lean 源码 · 消去已知的零项和对角单位](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=282#L281)

### L284 transvectionGL_mem_proIwahori

初等矩阵 $I+aE_{ij}$ 只有 $(i,j)$ 处可能改变非对角项。若 $v(a)<1$，整个约化等于 $I$。若 $v(a)\le1$ 且 $i<j$，约化仍是单位上三角矩阵。两种条件都给出 $I_1$ 成员。 [Lean 源码 · 在初等矩阵的唯一改动位置检查赋值](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=285#L284)

### L288 diagGL_mem_intGL

若每个对角元的赋值为 $1$，它们及其逆都是整单位，因此对角矩阵及其逆都整。 [Lean 源码 · 逐项验证对角矩阵及其逆的整性](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source#L288)

### L290 v_diag_eq_one_of_mem_proIwahori

对 $g\in I_1$，写 $g_{jj}=1+\delta$，其中 $v(\delta)<1$。非阿基米德赋值的严格不等情形给 $v(g_{jj})=1$。 [Lean 源码 · 应用 $1$ 加严格小量的赋值公式](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=291#L290)

### L298 exists_iwasawa_bruhat

对 $g\in\operatorname{GL}_n(F)$，从最大行指标起向上依次消元。对当前第 $i$ 行，选赋值最大的非零项作枢轴，若并列就取最小列指标 $p(i)$。先前已处理的枢轴列在当前行都为零，而当前行因可逆性非零，所以枢轴新占用一个列指标。对每个 $r<i$，减去当前行的 $M_{r,p(i)}/M_{i,p(i)}$ 倍以清掉该列。每一步是左乘单位上三角矩阵，并且保持先前枢轴列在相应上方各行的零项。 [Lean 源码 · 从末行归纳选取最左的最大赋值枢轴并消元](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=310#L301)

所得矩阵为 $M=u^{-1}g$，其中 $u$ 单位上三角。令 $D$ 的第 $i$ 个对角元为 $M_{i,p(i)}$，令 $P$ 为 $p^{-1}$ 的置换矩阵。$k=P^{-1}D^{-1}M$ 的第 $p(i)$ 行，是 $M$ 的第 $i$ 行除以枢轴。最大赋值保证整性，对角化后的枢轴等于 $1$，而枢轴左边的赋值严格小于 $1$。所以 $k\in I_1$，并且 $g=uDPk$。

若初始 $g\in I_1$，则在每一步，对角赋值为 $1$，左侧条目赋值严格小于 $1$，因此选中的枢轴就是本行的对角元。消元系数整且位置在严格上三角，故消元矩阵也在 $I_1$ 中。于是 $u\in I_1$，并且 $u^{-1}g$ 的严格上三角条目已全被清掉。 [Lean 源码 · 将枢轴移到对角并证明 $I_1$ 情形中的下三角性](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=313#L311)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=313#L298)

### L315 diagGL_conj_mem_proIwahori

设 $g\in I_1$，并且 $v(t_i)>v(t_j)$ 时有 $g_{ij}=0$。$D(t)gD(t)^{-1}$ 的 $(i,j)$ 项是 $t_i g_{ij}t_j^{-1}$。在非零位置，缩放因子的赋值至多为 $1$，故整性与下三角的小量条件都保持。对角元保持原值，因此共轭后仍在 $I_1$。 [Lean 源码 · 按共轭缩放逐项保留 Iwahori 条件](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=318#L315)

### L320 exists_unipotent_conj_mem_proIwahori

对 $g\in I_1$ 用 L298 的附加结论，写 $u^{-1}g$ 为下三角且仍在 $I_1$，其中 $u$ 在 $I_1$ 中且单位上三角。若 $t$ 优势，则当 $v(t_i^{-1})>v(t_j^{-1})$ 时有 $i<j$，这一位置在 $u^{-1}g$ 为零。故用 L315 对 $t^{-1}$ 共轭，得到 $D(t)^{-1}(u^{-1}g)D(t)\in I_1$。 [Lean 源码 · 对剩下的下三角因子应用逆对角共轭](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=323#L320)

### L325 conj_unitriangular_mem_proIwahori

若 $t$ 优势且 $g\in I_1$ 单位上三角，当 $v(t_i)>v(t_j)$ 时必有 $i>j$，所以 $g_{ij}=0$。L315 因此给出 $D(t)gD(t)^{-1}\in I_1$。 [Lean 源码 · 对上三角因子应用优势对角共轭](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=327#L325)

### L333 iwahori_operator_mul

记 $P$ 为 $I_1$ 平均，$x$ 为 $I_1$ 固定向量，$t,t'$ 优势。L320 将每个 $k\in I_1$ 写成 $k=uD(t')aD(t')^{-1}$，其中 $u$ 在 $I_1$ 内单位上三角，$a\in I_1$。由 L325，$D(t)uD(t)^{-1}\in I_1$。所以

$$
P\rho(D(t)kD(t'))x
=P\rho(D(t)uD(t)^{-1})\rho(D(tt'))\rho(a)x
=P\rho(D(tt'))x.
$$

右侧已与内层平均的变量 $k$ 无关。对 $k$ 取平均，得到 $P\rho(D(t))P\rho(D(t'))x=P\rho(D(tt'))x$。 [Lean 源码 · 用紧平均的因子消去公式](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=338#L331) · [平均中的因子消去引理](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FCompactMean.lean#l59-map_compactmean_of_factor)

### L342 iwahoriHeckeHom

$U_t=P\rho(D(t))$ 的像在 $I_1$ 固定空间内，可限制为该空间上的线性自映射。L333 给出乘法相容性，$P$ 在固定空间上是恒等给出单位相容性。因此 $t\mapsto U_t$ 是幺半群同态。 [Lean 源码 · 将平均后的作用限制到固定空间](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=344#L340)

## 开核与同余层指数上界

### L358 char_eventually_eq_one

对非阿基米德群上的连续圆周字符，取单位元附近的开半圆弧 $\{e^{i\theta}:|\theta|<\pi/2\}$。由连续性与开子群邻域基，存在开子群 $K$，其所有像都在该弧内。任给 $k\in K$，$\chi(k)^r=\chi(k^r)$ 对所有正整数 $r$ 仍在该弧。若最初辐角的绝对值为 $\alpha>0$，取最小的 $r$ 使 $r\alpha\ge\pi/2$，则 $r\alpha<\pi$，与仍在弧内矛盾。故 $\chi$ 在 $K$ 上恒等于 $1$。 [Lean 源码 · 用开子群及所有幂留在小圆弧的判据](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=361#L356)

### L363 card_GL_le

对有限交换环 $R$，将可逆矩阵送到底层矩阵是单射。全体 $n\times n$ 矩阵有 $|R|^{n^2}$ 个，故可逆矩阵群的基数至多为此。 [Lean 源码 · 用底层矩阵单射与有限坐标积计数](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=364#L363)

### L366 dvd_iff_reduceAt_eq_zero

设 $a$ 在每个整除它的位点均有离散阶数 $1$，且 $y$ 为有限整阿代尔。L49 给出 $a\mid y$ 等价于各这些位点有 $v(y_w)\le\exp(-1)$，也就是 $v(y_w)<1$。此条件恰等价于 $y$ 在该位的剩余类为零。 [Lean 源码 · 将模数的赋值指数换成约化为零的判据](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=369#L366)

### L371 mem_prod_finPlace_iff

位点族单射时，各不同素理想是不同的极大理想，因此两两互素。有限个两两互素理想的积等于交，成员关系便等价于属于每个素理想。 [Lean 源码 · 用两两互素理想的积等于交](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=372#L371)

### L376 dvd_iff_Ô

若非零整数 $a$ 在 $\widehat{\mathcal O}_E$ 内整除整数 $b$，所取商在有限阿代尔中必等于 $E$ 中元素 $b/a$ 的像。该像在所有有限位整，故 $b/a\in\mathcal O_E$，从而 $a$ 在 $\mathcal O_E$ 内整除 $b$。反过来，环同态保持整除关系。 [Lean 源码 · 在有限阿代尔中消去 $a$，再用有理元素的整性判据](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=377#L376)

### L381 bijective_quot_Ô

设 $I$ 是有限整阿代尔环的理想，收缩为 $J\subseteq\mathcal O_E$，且 $J$ 含有非零 $a$。商映射 $\mathcal O_E/J\to\widehat{\mathcal O}_E/I$ 的核为零，因为收缩恰好是 $J$。任取有限整阿代尔 $x$，中国剩余近似给整数 $b$，使 $b-x$ 属于 $a\widehat{\mathcal O}_E\subseteq I$。这样 $b$ 的类映到 $x$ 的类，故商映射满射。 [Lean 源码 · 用收缩给出单射并对任意剩余类作整数近似](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=383#L379) · [模非零理想的整数近似](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l118-exists_dvd_sub_algebramap)

### L387 map_under_Ô

收缩再扩张总落在 $I$ 内。反过来，对 $x\in I$ 选择整数 $b$，使 $b-x\in a\widehat{\mathcal O}_E$。因 $a$ 的像在 $I$，差项在 $I$，故 $b$ 属于收缩。扩张理想于是同时含 $b$ 的像和 $a\widehat{\mathcal O}_E$，从而含 $x$。 [Lean 源码 · 用整数代表及含在生成理想内的差项](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=389#L385)

### L391 card_Ohat_quot_span

由 L376，理想 $a\widehat{\mathcal O}_E$ 的收缩为 $(a)$。L381 给出商的双射，因此有限整阿代尔商的基数等于 $\left|\mathcal O_E/(a)\right|$，即 $(a)$ 的绝对范数。 [Lean 源码 · 识别主理想的收缩并取商基数](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=392#L391)

### L397 relIndex_principalLevel_le

令 $R=\widehat{\mathcal O}_E/a\widehat{\mathcal O}_E$。在 $K_f$ 上逐项约化到 $\operatorname{GL}_n(R)$，由 L58，其核是满足 $g-I\in M_n(a\widehat{\mathcal O}_E)$ 的 $K(a)$。所以相对指数等于约化像的基数，至多为 $\left|\operatorname{GL}_n(R)\right|$。再用 L363 与 L391，得到

$$
[K_f:K(a)]\le |R|^{n^2}
=\operatorname{N}((a))^{n^2}.
$$

[Lean 源码 · 用约化的核指数和一般线性群基数界](/?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean&view=source&end=402#L394)
