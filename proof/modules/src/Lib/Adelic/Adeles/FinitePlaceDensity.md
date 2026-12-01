# 有限位投影、向量含量与二次曲面密度

选定有限位集 $S$，令 $E_S=\prod_{w\in S}E_w$，$\mathcal O_S=\prod_{w\in S}\mathcal O_w$。投影 $\operatorname{ev}_S$ 和补零映射 $j_S$ 将有限阿代尔分成 $S$ 内、$S$ 外两部分。先计算投影的 Haar 因子，再用整数格指数和 Fourier 正交性控制局部与全局二次条件。 [数学说明 · 有限位投影的补零截面](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FExtensionByZero.lean)

后面的 Fourier 正交性使用按不同理想调整后的有限特征。 [数学证明 · 调整后整有限阿代尔的自对偶性](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean#l43-forall_psi₀_mul_eq_one_iff) · [数学说明 · 局部完备化乘积的整数环](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FLocalProduct.lean)

估计零二次曲面的体积时，要先把环境 Haar 积分分解成各水平曲面的积分。 [数学证明 · 平直坐标下的测度分解](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean#l210-placeisdisintegration_quadricmeasure)

## 投影、整性与乘积公式

### L24 integralOff

定义 $B_S=\{x\in\mathbb A_{E,f}:\forall w\notin S,\ x_w\in\mathcal O_w\}$。它是各外部位的整数环沿坐标映射拉回后取交得到的子环。 [Lean 源码 · 用坐标逆像定义集合外整性](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=24#L23)

### L27 ratToPlaces

将 $a\in E$ 先对角嵌入有限阿代尔，再取 $S$ 内坐标。所得环同态就是 $E$ 到各 $E_w$ 完备化嵌入的乘积。 [Lean 源码 · 对角映射复合有限位投影](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=27#L26)

### L30 Filling.ratIntegralOff

数域中 $B_S$ 的原像是 $S$ 整数环。因此 $a\in E$ 属于该环，当且仅当它在 $S$ 外每个有限位都整。 [Lean 源码 · 将集合外整性拉回到数域](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=30#L29)

### L32 mem_integralOff

把 L24 的交集条件逐位展开。$x_w$ 属于局部整数环等价于 $v_w(x_w)\le1$，因此只需检查 $w\notin S$ 的这些不等式。 [Lean 源码 · 展开限制集中的局部整性](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source#L32)

### L34 isOpen_integralOff

$B_S$ 的加法群包含紧开子群 $\widehat{\mathcal O}_E$。它是若干 $\widehat{\mathcal O}_E$ 陪集的并，故开。 [Lean 源码 · 包含开子群的加法子群仍为开集](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=35#L34)

### L37 evalAt_adeleOfLocal_of_notMem

若 $w\notin S$，补零定义给出 $(j_S(x))_w=0$。 [Lean 源码 · 在指定集合之外取坐标](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=38#L37)

### L40 adeleOfLocal_mem_integralOff

补零映射的外部坐标全部为零，零属于每个 $\mathcal O_w$，所以它的像落在 $B_S$。 [Lean 源码 · 用外部坐标为零验证整性](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=41#L40)

### L43 adeleOfLocal_evalPlaces_mul

在 $S$ 内，$j_S(\operatorname{ev}_S(b)a)$ 和 $b\,j_S(a)$ 都取 $b_w a_w$。在 $S$ 外，两者都为零。因此这两个阿代尔相等。 [Lean 源码 · 逐位计算乘法与补零](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=44#L43)

### L46 mem_Ô_iff

处处整等价于两组条件同时成立。$S$ 内的条件写成 $\operatorname{ev}_S(x)\in\mathcal O_S$，其余条件写成 $x\in B_S$。 [Lean 源码 · 将整有限阿代尔的条件按有限位集合拆开](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=47#L46)

### L49 locProd_O_eq_map_evalPlaces

整有限阿代尔投影后当然属于 $\mathcal O_S$。反向对任一 $a\in\mathcal O_S$ 作补零，得到一个处处整且投影为 $a$ 的阿代尔。因此整有限阿代尔的像恰为 $\mathcal O_S$。 [Lean 源码 · 用补零取得整局部分量的原像](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=50#L49)

### L52 sub_adeleOfLocal_mem_iff

$x-j_S(\operatorname{ev}_S x)$ 在 $S$ 内为零，在外部保留原来的 $x_w$。所以它处处整恰好等价于 $x$ 在 $S$ 外整。 [Lean 源码 · 在两组坐标上化简差的整性](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=53#L52)

### L55 有限局部乘积的单位集为开

有限个局部域的乘积中，一个元素可逆恰好当每个坐标非零。各坐标的非零集为开集，所以单位集为开，单位的底层元素映射是开嵌入。 [Lean 源码 · 有限局部乘积的单位开嵌入](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source#L55)

### L57 idealZeta_locProd_le

投影给出满射 $f:\widehat{\mathcal O}_E\to\mathcal O_S$。每个有限指数理想 $I\subset\mathcal O_S$ 的逆像 $f^{-1}I$ 有同一指数，因为两个商环同构。且不同的 $I$ 有不同的逆像。将 $\zeta_{\mathcal O_S}(\mu)$ 的各项据此嵌入 $\zeta_{\widehat{\mathcal O}_E}(\mu)$ 的非负求和，得到前者至多后者。 [Lean 源码 · 通过满射拉回理想并保持指数](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=63#L57)

### L67 map_evalPlaces_restrict_volume

将有限阿代尔 Haar 测度限制到开子群 $B_S$。投影满射到 $E_S$，其核是 $S$ 外的局部整数环乘积，因而紧。推前是局部乘积上的 Haar 测度的正比例。局部整数环乘积 $\mathcal O_S$ 的原像在 $B_S$ 内正好是 $\widehat{\mathcal O}_E$。由于 $\operatorname{vol}_{E_S}(\mathcal O_S)=1$，比例因子就是 $\operatorname{vol}(\widehat{\mathcal O}_E)$。 [Lean 源码 · 用补零取得满射并以整部求 Haar 比例](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=71#L65)

### L73 denomIndex_ne_zero

分母指数是 $[\mathcal O_S:\mathcal O_S\cap a^{-1}\mathcal O_S]$，其中 $a^{-1}\mathcal O_S$ 表示乘以 $a$ 的映射下的原像，适用于任意 $a$。该乘法映射连续，所以交集是紧群 $\mathcal O_S$ 的开子群。紧群的开子群具有有限且正的指数，故此指数非零。 [Lean 源码 · 紧群与开子群的相对指数有限非零](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=74#L73)

### L76 locallyIntegrable_sqrt_inv_norm

取局部均匀化元 $\pi$，记 $\lambda=\|\pi\|\in(0,1)$。平方根项在 $\|x\|\ge1$ 时为零。在壳 $\{x:\|x\|=\lambda^j\}$ 上，它至多 $\lambda^{-j/2}$，而该壳测度至多 $\operatorname{vol}(\pi^j\mathcal O_w)=\lambda^j$。所以各壳积分之和至多 $\sum_{j\ge0}\lambda^{j/2}<\infty$。零点不影响积分。常数一在紧集上可积，于是 $1+\sqrt{\|x\|^{-1}-1}$ 局部可积。 [Lean 源码 · 用局部 Haar 缩放控制平方根项的水平集](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=89#L76)

### L92 Finset.StarStable

当 $E$ 为 CM 域，要求 $w\in S$ 蕴含共轭位 $\bar w\in S$。由于共轭是对合，这也意味着它置换 $S$。 [Lean 源码 · 有限位集稳定于共轭的条件](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=92#L91)

### L101 局部乘积上的 CM 共轭

在 $S$ 稳定于共轭时，第 $w$ 个输出坐标由 $x_{\bar w}$ 经局部共轭同构得到。局部共轭保持环运算。应用两次会回到原来的位和原来的元素，因此定义环对合。 [Lean 源码 · 将有限阿代尔的逐位共轭限制到稳定坐标集](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=103#L99)

### L105 star_evalPlaces

先取 $S$ 内坐标再共轭，与先在全体有限位共轭再取 $S$ 坐标，有同一个逐位公式。 [Lean 源码 · 局部投影与共轭相容](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source#L105)

### L107 adeleOfLocal_star

共轭置换 $S$ 的内外各自的坐标。对内部坐标，两边都取局部共轭。对外部坐标，两边都为零。因此补零与共轭交换。 [Lean 源码 · 利用稳定性比较补零与共轭的两种顺序](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=110#L107)

### L114 局部乘积的共轭连续

各输出分量是一个坐标投影接连续的局部共轭同构，因此整个有限乘积上的共轭连续。 [Lean 源码 · 对每个位复合连续同构和投影](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=115#L112)

### L118 局部整数乘积的阿代尔结构

$\mathcal O_S$ 是紧开整数环的有限积，且由局部共轭保持。局部赋值环的乘积给出赋值对结构。全局整部的斜单位、迹为一的元素和范数为负一的元素可沿满射投影到 $\mathcal O_S$，保留其环等式。由此得到所需的阿代尔整数环结构。 [阿代尔整数环的各项条件](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean#l86-isadelic) · [Lean 源码 · 将 Weil 数据和赋值对限制到有限乘积](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=120#L117)

### L123 genIndex_eq_inv_prod_norm

若 $x$ 可逆，乘 $x$ 在 $E_S$ 上逐坐标缩放 Haar 测度，总比例是 $\prod_{w\in S}\|x_w\|$。广义指数取这一比例的倒数，得到

$$
\operatorname{genIndex}(x)=\left(\prod_{w\in S}\|x_w\|\right)^{-1}.
$$

若某坐标为零，$x$ 是非单位，Lean 中广义指数和值为零的乘积取逆都为零。 [Lean 源码 · 对单位用乘积 Haar 缩放，对非单位比较零值](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=128#L122)

### L134 sqrt_genIndex_le_prod_norm

设 $0\ne y\in E$ 在 $S$ 外整。所有外部局部绝对值都至多一，所以将它们乘进 $S$ 内的乘积只会减小值。取倒数并用有限位乘积公式，得

$$
\operatorname{genIndex}(\operatorname{ev}_S y)
\le\prod_{w\ \mathrm{finite}}\|y_w\|^{-1}
=|N_{E/\mathbb Q}y|.
$$

CM 域的无穷位每次只取复共轭对的一份，故 $|N_{E/\mathbb Q}y|=\prod_{v\mid\infty}|\Phi_v(y)|^2$。取平方根即得结论。 [Lean 源码 · 用外部整性与全局范数的乘积公式](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=141#L130)

## 模数与向量含量

### L145 IntegralPlace

有限位数据包括半局部环 $A$、其中的紧开整数环 $R$ 和体积归一化。要求 $R$ 对加性特征 $\psi$ 自对偶，即 $\psi(ra)=1$ 对所有 $r\in R$ 成立恰好当 $a\in R$。还要求迹为一的 $\tau$、斜单位 $\delta$ 及其逆在 $R$，斜元的整部有体积一，Plancherel 常数 $c$ 取一，且模数 $\operatorname{md}$ 是广义指数的倒数。 [Lean 源码 · 整性、自对偶和模数的全部条件](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=149#L143)

### L154 IntegralPlace.R

写 $R$ 表示有限位数据指定的紧开整数环。 [Lean 源码 · 将指定的整数环记为 $R$](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=154#L153)

### L160 IntegralPlace.volume_setOf_mul_mem

集合 $\{x:ux\in R\}$ 是乘 $u$ 的 $R$ 原像。乘 $u$ 的 Haar 推前因子为 $\operatorname{md}(u)^{-1}$，且 $\operatorname{vol}(R)=1$，故该原像的体积等于 $\operatorname{md}(u)^{-1}$。 [Lean 源码 · 将乘法推前测度用于整数环](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=162#L160)

### L164 IntegralPlace.exists_ideal_cardQuot_eq

若 $u$ 可逆且 $u\in R$，取主理想 $I=uR\subseteq R$。它在 $A$ 中的像是 $\{x:u^{-1}x\in R\}$。这个理想开，故在紧环 $R$ 中指数有限非零。其指数等于 $\operatorname{genIndex}(u)=\operatorname{md}(u)^{-1}$。 [Lean 源码 · 选主理想并以广义指数计算商基数](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=168#L164)

### L170 IntegralPlace.skewMeasure_setOf_mul_mem

当 $u=\bar u$，乘 $u$ 保持斜元空间。在该空间上，乘 $u$ 的 Haar 推前因子是 $\operatorname{md}(u)^{-1/2}$。用归一化的整斜元集求值，得到 $\nu_{\rm skew}\{b:ub\in R\}=\operatorname{md}(u)^{-1/2}$。 [斜元空间的乘法 Haar 缩放](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean#l153-placemap_skewmeasure_mul_unit) · [Lean 源码 · 对整斜元集求值](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=172#L170)

### L174 IntegralPlace.intVectors_open_compact_vol

$R^\iota$ 是有限个紧开集的乘积，故紧且开。乘积 Haar 测度给它体积 $\prod_{i\in\iota}\operatorname{vol}(R)=1$。 [Lean 源码 · 整向量集的有限积拓扑和测度](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=176#L174)

### L178 IntegralPlace.md_le_volume

由 L160 对 $u^{-1}$ 求值，$uR$ 的测度为 $\operatorname{md}(u)$。如果 $uR$ 包含在给定集合中，由测度单调性即得到所述下界。 [Lean 源码 · 对逆单位应用体积公式并使用集合包含](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=179#L178)

### L181 IntegralPlace.md_le_one

$u\in R$ 使 $uR\subseteq R$。故 $\operatorname{md}(u)=\operatorname{vol}(uR)\le\operatorname{vol}(R)=1$。 [Lean 源码 · 整单位的广义指数至少为一](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=182#L181)

### L184 IntegralPlace.unitaryLevel_open_compact

主同余子群要求矩阵与其逆均整，且与单位阵的差逐项落在给定单位倍的 $R$ 中。后者是开条件，整可逆矩阵群也开，所以各级子群开。级一的子群是酉群与整可逆矩阵群的交。整可逆矩阵连同其逆可放在两个紧整数矩阵空间中，并由两者乘积为一的闭条件刻画，因此紧。再施加保持形式的闭条件，得到级一子群紧。 [Lean 源码 · 用整矩阵群的开紧性和保持形式的闭条件](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=187#L184)

### L190 IntegralPlace.md_det_eq_one

若 $V\in\operatorname{GL}_{\iota}(R)$，它的行列式与逆行列式都在 $R$，故 $\det(V)R=R$。相应广义指数为一，模数也为一。 [Lean 源码 · 整可逆矩阵的行列式广义指数为一](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=191#L189)

### L195 IntegralPlace.exists_content

设向量 $p$ 的第 $i$ 个坐标为单位。由赋值对的 Hermite 化简，可写 $p=V e_i t$，其中 $V$ 与其逆均整，$t$ 为单位。取 $r$ 为 $V^{-1}$ 的第 $i$ 行，则 $r$ 整且 $r\cdot p=t$。若 $cp$ 整，乘 $V^{-1}$ 得 $ct$ 整。反向若 $ct$ 整，乘 $V$ 得 $cp$ 整。于是整性等价于 $tc\in R$。 [Lean 源码 · 用 Hermite 形的整基变换抽出含量单位](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=201#L193)

### L205 IntegralPlace.contentIndex

若选定坐标 $p_i$ 为单位，向量的含量指数在这里取为 $\{c:cp\in R^\iota\}$ 的体积。若该坐标为非单位，Lean 的定义取扩展值 $\infty$。 [Lean 源码 · 指定该坐标可逆时的含量体积](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=206#L203)

### L208 IntegralPlace.measurable_contentIndex

条件 $cp\in R^\iota$ 在 $(p,c)$ 上联合可测。对变量 $c$ 的切片取测度，得到关于 $p$ 的可测函数。再按可测的条件 $p_i\in A^\times$ 决定取它还是常值 $\infty$，得到含量指数的可测性。 [Lean 源码 · 取可测切片的测度并按单位条件分段](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=211#L208)

### L216 IntegralPlace.lintegral_contentIndex_pow_le

设 $\zeta_R(\mu)\le2$。在 $N$ 个坐标中选取 $s+k$ 个，且 $k\ge\mu$。设 $\beta$ 为单位，于 $\beta w$ 整的区域积分，先用 $V^*w$ 代换，其中 $V\in\operatorname{GL}_N(R)$。这个代换保持整向量条件，也由 $\operatorname{md}(\det V)=1$ 保持测度。记 $p$ 为 $V^*w$ 的所选块，$\delta_0=\operatorname{md}(\beta)$。 [Lean 源码 · 指定积分区域、选取坐标以及保测整基变换](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=220#L213)

对几乎每个 $w$，选定的 $p_i$ 为单位。用 L195 取含量单位 $t$，记 $\gamma=\operatorname{md}(t)$。于是含量指数为 $\gamma^{-1}$，且 $t\beta\in R$、$t^{-1}p$ 整。令 $I=(t\beta)R$，$m=[R:I]=(\gamma\delta_0)^{-1}$。这个 $w$ 落在这样一个集合 $S_I$ 中，其中未选坐标乘 $\beta$ 后属于 $R$，所选坐标乘 $\beta$ 后属于 $I$。分别计算各坐标的测度得

$$
\operatorname{vol}(S_I)=\delta_0^{-N}m^{-(s+k)}.
$$

因此

$$
m^\mu(\gamma^{-1})^s\operatorname{vol}(S_I)
=\delta_0^{-N}\gamma^{-s}m^{\mu-s-k}
\le\delta_0^{-N}\gamma^{-s}m^{-s}
=\delta_0^{-(N-s)} .
$$

末步用 $m=(\gamma\delta_0)^{-1}$，不等式用 $m\ge1$ 和 $k\ge\mu$。对这些理想的覆盖应用理想 ζ 求和引理，得到积分上界 $\zeta_R(\mu)\operatorname{md}(\beta)^{-(N-s)}$。 [数学证明 · 如何用有限指数理想的 ζ 和控制积分](/proof/notes?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean#l55-lintegral_le_idealzeta_mul) · [Lean 源码 · 选主理想并逐坐标乘出体积](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=230#L221)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=230#L216)

## 零二次曲面与局部轨道

### L234 IntegralPlace.quadricMeasure_cone_le

设 $\ell=|\iota|\ge\mu+1$。环境空间的形式是一个双曲平面与另外 $\ell$ 个双曲平面的正交直和。在后面这些平面写坐标 $(x,y)$，其形式值为 $h_0(x,y)=\bar y\cdot x+\bar x\cdot y$。在额外的平面中用平直坐标。给定水平 $\Gamma=\delta^{-1}b$，其中 $b$ 是斜元，首个坐标的公式依赖 $\Gamma-h_0(x,y)$。曲面测度是该参数化中自由坐标的乘积测度。 [平直曲面坐标及其分解积分公式](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean#l118-placeflatchart "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 零水平与待证的整区域体积界](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=241#L232)

**在水平之间平移。** 几乎每个 $y$ 的选定坐标为单位。取含量单位 $t=r\cdot y$，其中 $r$ 为整行，记 $C(y)=\operatorname{md}(t)^{-1}$。对斜元 $b$ 施加条件 $(t\bar t)^{-1}b\in R$，记此集合为 $Q_y$。L170 给出 $\nu_{\rm skew}(Q_y)=\operatorname{md}(t)$，所以 $C(y)\nu_{\rm skew}(Q_y)=1$。

对 $b\in Q_y$，平移 $x$ 加上

$$
\tau\,\delta^{-1}b\,\bar t^{-1}\bar r .
$$

因为 $\bar r\cdot\bar y=\bar t$ 且 $\tau+\bar\tau=1$，这个平移使 $h_0$ 增加 $\delta^{-1}b$。把目标水平同时从零改为 $\delta^{-1}b$，额外平面坐标公式中的差 $\Gamma-h_0$ 保持。固定 $y,b$ 后这是自由坐标的平移，保持其测度。若原向量乘 $\beta$ 后整，则 $\beta t\in R$，所以 $\beta\bar t^{-1}b=(\beta t)(t\bar t)^{-1}b\in R$。配合 $\tau,\delta^{-1},\bar r$ 都整，平移后的向量乘 $\beta$ 仍整。 [Lean 源码 · 用斜体积乘含量等于一，再作保持整性的纤维平移](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=256#L242)

**用全空间的含量矩控制。** 用 $C(y)\nu_{\rm skew}(Q_y)=1$ 表示零水平上的积分，再对 $b$ 使用上述平移，将它控制为各水平上带权 $C(y)$ 的整区域积分。扩大斜元范围并使用曲面分解公式，得到全空间上的上界 $\int_{\beta v\in R^{2\ell+2}} C(y)\,dv$。总坐标数为 $2\ell+2$，所选块 $y$ 有 $\ell$ 个坐标。对 L216 取 $s=1$、$k=\ell-1\ge\mu$，得到

$$
\operatorname{vol}_{\rm quadric,0}\{\beta v\in R^{2\ell+2}\}
\le \zeta_R(\mu)\operatorname{md}(\beta)^{-(2\ell+1)} .
$$

[Lean 源码 · 重新合并水平积分并代入一次含量矩上界](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=258#L237)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=258#L234)

### L263 IntegralPlace.exists_eichler_orbitPoint_eq

设 $l$ 为标准末列 $z$ 的坐标，且 $h(u,x)=x_l$、$u_l=0$。记 $v=e-z$、$\beta=e_l$、$\Gamma=h(e,e)-h(z,z)$、$\varsigma=h(v,e)-\tau\Gamma$。在 $\beta$ 可逆时，源码给出的变换可写成

$$
g x=x+u\bigl(h(v,x)-\varsigma\beta^{-1}h(u,x)\bigr)
-v\beta^{-1}h(u,x).
$$

因 $h(u,u)=0$、$h(u,v)=\beta-1$，展开 $h(gx,gy)-h(x,y)$ 时，线性项与交叉项抵消，余下

$$
\frac{\overline{h(u,x)}h(u,y)}{\bar\beta\beta}
\bigl(h(v,v)-\varsigma-\bar\varsigma\bigr).
$$

用 $e=z+v$ 和 $\tau+\bar\tau=1$ 得 $\varsigma+\bar\varsigma=h(v,e)+h(e,v)-\Gamma=h(v,v)$，所以剩余项为零。若 $\beta$ 是非单位，Lean 的全定义逆取零，原公式给出恒等变换。两种情况下矩阵都保持形式。因为 Gram 矩阵可逆，保持形式的等式给出左逆，而交换系数环上有左逆的方阵可逆。 [Lean 源码 · 展开秩二变换并核对保持形式的等式](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=276#L260)

若 $e$ 在末层空间 $V_o$ 内，$v=e-z$ 与早于末层的标准列正交，且 $h(u,\cdot)$ 在那些列上为零，因此变换固定那些列，属于 $U(V_o)$。若再有 $\Gamma=0$ 且 $\beta$ 可逆，代入 $x=e$ 后括号中的系数为零，且 $\beta^{-1}h(u,e)=1$，故 $ge=e-v=z$。于是 $g^{-1}z=e$，得到指定的轨道点。 [Lean 源码 · 从早期列的固定条件和末列的显式像读出结论](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=277#L269)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=277#L263)

### L280 IntegralPlace.intUnits

一个元素属于 $R^\times$，表示它在 $R$ 中，且作为 $A$ 的单位的逆也在 $R$ 中。这个集合按两项整性写在环境环 $A$ 内。 [Lean 源码 · 整数环单位在环境环中的定义](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=280#L279)

### L282 IntegralPlace.measurableSet_unitaryLevel

主同余子群已由 L184 证明为开子群，故在 Borel 可测结构下可测。 [Lean 源码 · 开集是可测集](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=283#L282)

### L285 IntegralPlace.measurableSet_exists_mul_mem_level

对固定的 $u,c$，条件 $u y c$ 属于指定同余子群是开集的连续原像。让 $u$ 遍历给定子群后取这些开集的并，所得存在条件仍为开集，因此可测。 [Lean 源码 · 将存在条件展开成开集之并](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=287#L285)

### L292 IntegralPlace.ascConv_mconv_unfolding

写 $\eta$ 为前 $j$ 层 Heisenberg 测度的卷积，$\mathcal N$ 为相应的幺幂群，$K$ 为级 $g$ 的主同余子群。$\eta$ 支撑在 $\mathcal N$ 上，并在 $\mathcal N$ 的右平移下保持。对固定 $y$，若存在 $u\in\mathcal N$ 使 $uyc\in K$，则

$$
\{v:vyc\in K\}=Ku.
$$

它的 $\eta$ 测度等于 $\eta(K)$。若没有这样的 $u$，该集合与 $\mathcal N$ 无交，故 $\eta$ 测度为零。将这一逐点结果对 $y$ 用 $\theta$ 积分，得到卷积在 $Kc^{-1}$ 上的测度为 $\eta(K)\,\theta\{y:\exists u\in\mathcal N,\ uyc\in K\}$。 [Lean 源码 · 展开卷积，按能否移入同余子群计算内层测度](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=301#L289)

## Fourier 正交与集合外质量

### L309 enorm_integral_codifferent

设 $M m=1$，$\beta=\bar\beta$。因 $m$ 是有理整数 $M$ 的逆，故也被共轭固定。记 $C_M$ 为自伴阿代尔中满足 $\psi_f(M z r)=1$ 对所有整 $r$ 成立的加法子群，并设其体积有限。固定自伴的 $y=x^*x-\beta$。先证 $\psi_f(zy/2)$ 在 $C_M$ 上恒为一，等价于 $my\in\widehat{\mathcal O}_E$。 [数学说明 · $C_M$ 的定义](/proof/notes?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean#l19-codifferent) · [Lean 源码 · 有限测度和自伴参数的前提](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=313#L307)

取 Weil 数据中的 $\lambda=\jmath\alpha\bar\alpha$，则 $\bar\lambda=-\lambda$，而 $\psi_0(a)=\psi_f(\lambda a)$ 使整有限阿代尔环自对偶。若 $my$ 整，取整的迹一元 $\tau$。因 $\tau+\bar\tau=1$ 且 $zy$ 自伴，迹平均公式给出 $\psi_f(zy/2)=\psi_f(\tau zy)=\psi_f(Mz\,\tau my)=1$。反向，若这支字符在 $C_M$ 上恒为一，则对任意整 $r$，$z=m\lambda(r-\bar r)$ 自伴，且由 $\psi_0$ 的自对偶性属于 $C_M$。再用迹平均公式，

$$
\psi_0(myr)=\psi_f\!\left(\tfrac12m\lambda(r-\bar r)y\right)=1 .
$$

对所有整 $r$ 如此，故 $my$ 整。 [调整后的字符使整有限阿代尔环自对偶](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean#l39-psi%E2%82%80_star "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 用迹平均和迹一元识别湮灭子](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=323#L318)

双重积分的两份测度都有限，被积函数模一，所以可用 Fubini。对固定 $x$，若相应字符在 $C_M$ 上平凡，其积分为 $\operatorname{vol}(C_M)$。否则平移一个字符值不同于一的群元素，积分不变却乘上该值，故积分为零。于是先积掉 $z$ 后得到 $\operatorname{vol}(C_M)$ 乘 $m(x^*x-\beta)$ 为整的指示函数。对 $x$ 积分并取范数，得到 $\operatorname{vol}(C_M)\mu\{x:m(x^*x-\beta)\in\widehat{\mathcal O}_E\}$。 [Lean 源码 · 交换积分、用字符正交性并积分指示函数](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=325#L314)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=325#L309)

### L330 IntegralPlace.mass_near_quadric_off_places_le

设 $sm=1$，$\beta$ 自伴，$T$ 是共轭稳定的有限位集，且 $A_T$ 带有限位数据，整数环记为 $R$。写 $q(x)=x^*x$。假设 $\zeta_{\widehat{\mathcal O}_E}(\mu)\le2$ 且 $|\kappa|\ge2(\mu+1)$。要将满足 $T$ 外整性和全局二次同余的积分化为 $T$ 内的同类积分乘有限常数 $v$，并控制该常数。 [Lean 源码 · 积分的因子分解与所求质量界](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=337#L327)

**分离内外坐标。** 令 $G$ 为 $x$ 在 $T$ 外整且 $m(q(x)-\beta)$ 在 $T$ 外整的集合。补零截面的加法平移只改变 $T$ 内坐标，所以保持 $G$。因此限制在 $G$ 上的 Haar 测度经投影推前，是 $T$ 内 Haar 测度的常数倍。因 $R^\kappa$ 的局部体积为一，常数是

$$
v=\operatorname{vol}\bigl(G\cap\{x:x_T\in R^\kappa\}\bigr).
$$

记括号中的集合为 $H$，则 $H\subseteq L=\widehat{\mathcal O}_E^\kappa$，故 $v$ 有限。改变 $\beta$ 在 $T$ 内的值只改变投影后的局部同余条件，$G$ 保持。对任意可测非负权 $f(x_T)$，推前公式即给出所述积分分解。 [Lean 源码 · 用补零截面和整局部盒计算推前系数](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=354#L338)

**把集合外质量转成 Fourier 积分。** 对局部斜元 $b$ 令

$$
\alpha(b)=\beta-j_T\bigl(\delta^{-1}b+\beta_T\bigr),\qquad
Q=\{b:m_T\delta^{-1}b\in R\}.
$$

$\alpha(b)$ 自伴，且其 $T$ 内坐标等于 $-\delta^{-1}b$。固定 $x\in H$，使 $m(q(x)-\alpha(b))$ 处处整的 $b$ 是 $Q$ 的一个平移，平移量由斜元 $\delta q(x_T)$ 给出，因此有相同斜 Haar 测度。将 $x$ 的积分从 $H$ 扩到 $L$，得到

$$
\operatorname{vol}(C_s)\nu_{\rm skew}(Q)v
\le
\int_{b\in R\cap{\rm Skew}}
\operatorname{vol}(C_s)\,
\operatorname{vol}\{x\in L:m(q(x)-\alpha(b))\in\widehat{\mathcal O}_E\}
\,d\nu_{\rm skew}(b).
$$

可以把右边限制为整斜元，因为局部同余乘 $s$ 给出 $q(x_T)+\delta^{-1}b\in R$，当 $x_T$ 整且 $\delta$ 整时即推出 $b\in R$。 [Lean 源码 · 平移局部斜参数并把积分区域扩大到整阿代尔格](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=365#L355)

对固定的整斜元 $b$，由 L309，右侧的被积值是对 $z\in C_s$ 积分的 Gaussian 和的复范数。用积分三角不等式，扩到全体自伴 $z$ 后，Gaussian 和的理想 ζ 界给出 $\zeta_{\widehat{\mathcal O}_E}(\mu)\operatorname{vol}(\widehat{\mathcal O}_E)^{|\kappa|}$。整斜元集的体积为一，于是这也是整个右侧积分的上界。 [数学证明 · 用理想 ζ 控制整格上的 Gaussian 和](/proof/notes?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean#l73-lintegral_gauss_sum_le_idealzeta) · [Lean 源码 · 用 Fourier 正交性与 Gaussian 和的整体界完成估计](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=365#L359)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean&view=source&end=365#L330)
