# 阿代尔有理点的基本域与共体积

有理点沿各位的对角嵌入进入阿代尔空间。全虚数域的无穷部分用每个复位的一份复坐标。有限部分先利用逼近移入整阿代尔，再在无穷位对余下的整格取基本域。 [对角有理点和体积一基本域的定义](#l22-ratadeles "从这组定义或引理的第一条中文小节开始")

有限位的逼近由各位整元的逼近和中国剩余定理给出，有限部的测度则按 Minkowski 共体积的倒数归一。 [数学证明 · 有限位同余逼近](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l118-exists_dvd_sub_algebramap) · [数学证明 · 有限整部的体积](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean#l57-volume_ô)

单位理想的构造也适用于任意可逆分式理想，体积会多出该理想的绝对范数。 [数学证明 · 分式理想的阿代尔乘积基本域](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean#l119-exists_funddomain_prod)

处理 CM 相对不同理想时会用到一个特定整元。它由 28 次单位根构造，且与共轭的差是单位。 [数学证明 · 共轭差为单位的整元](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean#l245-stablyunramexists_isunit_sub_star)

## 对角格与基本域

### L16 Φ_eq_or

无穷位由复嵌入模复共轭得到。对给定嵌入 $\phi$，$\Phi_{[\phi]}$ 是同一无穷位所选的嵌入，所以它等于 $\phi$ 或等于 $\phi$ 的复共轭。 [Lean 源码 · 从同一无穷位的等价关系恢复两个可能嵌入](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source#L16)

### L22 ratAdeles

取 $E\to\mathbb A_E$ 的对角映射，把 $E$ 的像视为阿代尔加法群的子群。 [Lean 源码 · 取对角加法同态的像](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=22#L21)

### L26 ratVectors

对给定指标集，在每个坐标同时作 $E\to\mathbb A_E$ 的对角嵌入，所得向量张成的像为有理向量子群。 [Lean 源码 · 坐标逐一嵌入后取像](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=26#L24)

### L30 ratMatrices

对指定大小的矩阵逐项作对角嵌入，所得像就是阿代尔矩阵群内的有理矩阵加法子群。 [Lean 源码 · 将对角加法同态用于每个矩阵项](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=30#L28)

### L34 HasFundDomain

对加法同态 $f:I\to B$，该条件要求紧集 $C$ 包含可测集 $D$，其体积为一，且对每个 $x\in B$，恰有一个 $a\in I$ 使 $f(a)+x\in D$。因此 $D$ 在每条平移轨道上选出一个点。 [Lean 源码 · 体积一与唯一平移的条件](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=34#L32)

### L38 IsCovolOneLattice

这里共体积一格是离散加法子群 $\Lambda$，其商空间紧、商测度总质量为一，并有一个紧集的 $\Lambda$ 平移覆盖原空间。 [Lean 源码 · 离散、紧商与概率商测度的结构](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=39#L36)

### L43 mem_ratVectors

若一个阿代尔向量来自 $E$ 向量，逐坐标看都在 $E$ 的对角像里。反之，每个坐标若已有一个对角原像，将这些原像排成向量，便得到整个向量的原像。 [Lean 源码 · 将存在向量原像改写为每个坐标有原像](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=44#L43)

### L46 mem_ratMatrices

与向量同理，逐项选取数域中的原像即可组装为一个有理矩阵。故矩阵在有理矩阵子群内当且仅当它的每个条目都在数域的对角像内。 [Lean 源码 · 用逐项等式识别矩阵原像](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=47#L46)

### L49 toAdele_half_add_half

数域中的两个 $1/2$ 相加为 $1$，对角环同态保持加法及单位元，所以各位嵌入后仍有该等式。 [Lean 源码 · 将数域中的加法等式搬到阿代尔](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=50#L49)

### L52 toAdele_inv_mul_cancel

对非零 $x\in E$，$x^{-1}x=1$。对角嵌入保持乘法，因此 $x^{-1}$ 和 $x$ 的两个像相乘仍为一。 [Lean 源码 · 嵌入后消去非零元与其逆](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=53#L52)

### L59 HasFundDomain.pi

若 $D\subseteq C$ 是一坐标的基本域，在有限个坐标上取 $D$ 的乘积。它包含于紧集 $C$ 的乘积，可测且乘积体积为一。给定向量，对每个坐标独立选唯一的平移，组成唯一的平移向量。因此乘积也是基本域。 [Lean 源码 · 取有限乘积并逐坐标证明唯一性](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=61#L58)

### L66 HasFundDomain.isCovolOneLattice

设 $D\subseteq C$ 是体积一的基本域，$\Lambda=f(I)$。若 $\lambda\in\Lambda\cap(D-D)$，写 $x=y+\lambda$，其中 $x,y\in D$。对 $y$ 而言，零平移和给出 $\lambda$ 的平移都使其进入 $D$。由唯一性，$\lambda=0$。另一方面，正 Haar 测度集合的差集包含零的邻域。于是零在 $\Lambda$ 中孤立，$\Lambda$ 是离散子群。 [Lean 源码 · 正测度差集包含零邻域，唯一性排除其他格点](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=71#L63)

基本域的存在性还说明 $C$ 的像覆盖整个商，故商是紧集的连续像而紧。$1_D$ 沿每条 $\Lambda$ 轨道的和为一，所以将它在 $B$ 上的积分用 Weil 展开写到商上，得到 $\operatorname{vol}(D)=\operatorname{vol}(\Lambda\backslash B)=1$。连同 $C$ 的覆盖性，即得所定义的共体积一格。 [数学证明 · 轨道截断的归一化](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FSubgroupIntegral.lean#l28-iscutoff) · [Lean 源码 · 用紧集覆盖商并积分基本域的指示函数](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=77#L72)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=77#L66)

### L82 exists_mixedEquiv

全虚数域的 Minkowski 空间没有实坐标，复坐标可按全部无穷位重排。Minkowski 嵌入在每个位所选的嵌入与 $\Phi_v$ 只差至多一次复共轭。对需要的坐标施加共轭，得到将 Minkowski 嵌入送到 $(\Phi_v(x))_v$ 的实线性同构。重排保持乘积 Lebesgue 测度，复共轭也保持每个复平面的 Lebesgue 测度，故整个同构保测。 [Lean 源码 · 删除空的实因子、重排并逐位选共轭](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=87#L79)

### L92 exists_hasFundDomain

设无穷位嵌入 $\phi$ 通过一个保测实线性同构来自 Minkowski 嵌入。在有限位，每个阿代尔都可减去某个有理点后进入 $\widehat{\mathcal O}_K$。对角有理点中，保留有限部分整的恰好是 $\mathcal O_K$。因此先选有理平移进入有限整部，剩下的自由度正是减去或加上 $\mathcal O_K$ 的元素。对其无穷位像取半开 Minkowski 格基本域 $F$，再用一次整平移，便唯一进入 $F\times\widehat{\mathcal O}_K$。 [引用引理 · 有限整阿代尔的逼近](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l134-denserange_algebramap_finadele "从这组定义或引理的第一条中文小节开始") · [引用引理 · 阿代尔乘积基本域](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean#l119-exists_funddomain_prod) · [Lean 源码 · 对单位理想使用乘积基本域](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=99#L89)

$F$ 有界可测，体积为 $2^{-r_2}\sqrt{|\operatorname{disc}K|}$。有限整部的 Haar 体积归一为这个数的倒数，所以乘积域体积为一。取足够大的闭球包含 $F$，它与紧的有限整部之积就是所需的紧集。 [有限整部的体积归一](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean#l21-vol%C3%B4) · [Lean 源码 · 在闭球与有限整部中取得体积一基本域](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=99#L96)

### L104 exists_hasFundDomain_toAdele

全虚数域的选定无穷位嵌入有前面构造的保测 Minkowski 同构。将它代入乘积基本域命题，得到全阿代尔的对角嵌入所需的紧集和体积一基本域。 [Lean 源码 · 把复位的保测同构代入一般构造](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=105#L101)

### L108 isCovolOneLattice_ratAdeles

由对角嵌入的体积一基本域及其紧包含，应用基本域给格的引理，得到 $E$ 在 $\mathbb A_E$ 中的对角像是共体积一格。 [Lean 源码 · 从基本域得到单个阿代尔坐标的格实例](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=109#L107)

### L111 isCovolOneLattice_ratVectors

对有限个向量坐标取基本域的乘积，仍为体积一基本域。应用同一判据，得到有理向量的对角像为共体积一格。 [Lean 源码 · 先取基本域的乘积，再构造格实例](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=112#L111)

### L115 instLatMatrix𝔸RatM

将矩阵视作由行、列两层有限指标构成的坐标族。对这两层各取一次基本域乘积，得到有理矩阵在阿代尔矩阵中的体积一基本域，继而得到格结构。 [Lean 源码 · 对矩阵的两层指标使用乘积构造](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=116#L114)

### L119 IsCovolOneLattice.finite_preimage

设 $f$ 单射且其像为离散格，$C$ 紧。取零的小邻域 $U$，使 $U-U$ 与格的交只有零。$C$ 可由有限多个 $U$ 的平移覆盖，每个平移至多含一个格点，因为两个格点之差会在 $U-U$ 中。因而 $C$ 中格点有限，由单射性其原像也有限。 [Lean 源码 · 用离散像的余紧性质控制紧集原像](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=121#L118)

## CM 共轭、不同理想和归一化

### L127 共轭固定点集闭

共轭连续，恒等映射也连续。Hausdorff 空间中两连续映射的等值集闭，所以 $x=\bar x$ 的元素集合闭。 [Lean 源码 · 用连续映射的固定点集闭](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source#L127)

### L129 mem_maximalRealSubfield_iff_star_eq

CM 域的极大全实子域正是复共轭的固定域。因此 $x$ 落在该子域内当且仅当 $\bar x=x$。 [Lean 源码 · 直接使用复共轭的固定域刻画](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=130#L129)

### L132 pair_complexConj_eq_univ

$E/E^+$ 是二次 Galois 扩张，自同构群有两个元素。单位自同构与非平凡复共轭互异，所以恰列出整个群。 [Lean 源码 · 比较二次 Galois 群的基数](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=133#L132)

### L135 trace_maximalReal_eq_add_star

迹是所有相对 Galois 自同构像之和。这两个像为 $x$、$\bar x$，所以 $\operatorname{Tr}_{E/E^+}(x)=x+\bar x$，等式经嵌入到 $E$ 后理解。 [Lean 源码 · 把自同构和展开为两个项](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=137#L135)

### L139 norm_maximalRealSubfield_eq_mul_star

相对域范数是所有相对自同构像之积。用同一个两元素描述，得 $\operatorname{Nm}_{E/E^+}(x)=x\bar x$。 [Lean 源码 · 把自同构的乘积展开](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=141#L139)

### L145 differentIdeal_eq_top

在稳定无分歧假设下，取 $y\in\mathcal O_E$ 使 $y-\bar y$ 是单位。设 $x$ 在相对逆不同理想内，按迹对偶的定义，$t_1=\operatorname{Tr}(x)$ 和 $t_y=\operatorname{Tr}(xy)$ 都在 $\mathcal O_{E^+}$。用二次迹的公式可计算

$$
t_y-\bar y t_1=x(y-\bar y)\in\mathcal O_E.
$$

这对逆不同中的任意 $x$ 成立，因此 $y-\bar y$ 属于不同理想。该理想包含单位，所以等于单位理想。 [引用引理 · 稳定无分歧条件给出共轭差为单位的整元](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean#l245-stablyunramexists_isunit_sub_star) · [Lean 源码 · 对 $1,y$ 取迹并构造不同理想中的单位](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=150#L143)

### L152 abs_discr_eq_discr_sq

绝对判别式的塔公式给出 $|\operatorname{disc}E|=|\operatorname{disc}E^+|^{[E:E^+]}\operatorname{Nm}(\mathfrak D_{E/E^+})$。上一条使理想范数因子为一，扩张次数为二，于是 $|\operatorname{disc}E|=(\operatorname{disc}E^+)^2$。 [Lean 源码 · 在判别式塔公式中代入不同理想和次数](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=154#L152)

### L156 volÔ_eq

记 $f=\#\{v\mid\infty\}$。CM 域全虚，所以其复位数为 $f$、次数为 $2f$。于是 $\sqrt{|\operatorname{disc}E|}=\mathrm{rd}_E^f$。代入有限整部的体积 $2^f/\sqrt{|\operatorname{disc}E|}$，得到

$$
\operatorname{vol}(\widehat{\mathcal O}_E)=(\mathrm{rd}_E/2)^{-f}.
$$

[数学证明 · 全虚数域的判别式与根判别式](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FZpowSum.lean#l41-abs_discr_eq_rootdiscr_pow) · [Lean 源码 · 展开有限整部的体积公式](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=158#L156)

### L163 exists_mixedEquiv_maximalReal

$E^+$ 全实，Minkowski 空间只有实坐标。它的实位与 $E$ 的无穷位通过限制对应，按这个对应重排各实坐标，保持乘积 Lebesgue 测度。若 $a\in E^+$，$\Phi_v(a)$ 是实数，且实部正是限制后的实嵌入值。于是该重排将 Minkowski 像送到 $(\operatorname{Re}\Phi_v(a))_v$。 [Lean 源码 · 去掉空的复因子，重排到 CM 域的无穷位](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=170#L160)

### L172 有限阿代尔环非平凡

整数环不是域，存在一个非零有限位。向该处完备化的求值映射保持零与一，而局部域的零和一不同，所以有限阿代尔的零与一也不同。 [Lean 源码 · 用一个有限位的求值识别非平凡性](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=173#L172)

## 有理酉元的嵌入

### L182 Space.mat_ratEmbed

设空间的阿代尔换基为 $x$。有理酉元 $\gamma$ 先逐项嵌入阿代尔，再共轭到这个空间的坐标，所以其矩阵为 $x^{-1}\gamma_{\mathbb A}x$。 [Lean 源码 · 展开有理酉元嵌入的定义](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source#L182)

### L185 Space.xFin

将换基 $x$ 逐项取有限分量，即得有限阿代尔可逆矩阵 $x_f$。 [Lean 源码 · 应用有限部分的环投影](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=185#L184)

### L187 Space.coe_embFin

从 $x^{-1}\gamma_{\mathbb A}x$ 取有限分量。投影保持乘法和可逆元的逆，所以有限嵌入由矩阵 $x_f^{-1}\gamma_f x_f$ 给出。 [Lean 源码 · 将有限位投影移过共轭乘积](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=188#L187)

### L190 stdSpace_embFin

标准空间的换基为单位矩阵。因此上一式的共轭因子消失，有限嵌入就是逐项沿 $E\to\mathbb A_{E,f}$ 对角嵌入。 [Lean 源码 · 在标准空间取单位换基](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=191#L190)

### L195 Space.fact_embFin_injective

若两个有理酉元在有限嵌入下相等，先消去共同的可逆共轭因子。于是逐项对角像相等。域到非平凡有限阿代尔环的对角映射单射，所以原矩阵相等，酉元也相等。 [Lean 源码 · 先消去有限换基，再用逐项嵌入单射性](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=196#L195)

### L198 Space.ratEmbed_injective

全阿代尔嵌入再取有限分量，等于有限嵌入。后者单射，所以全阿代尔嵌入也单射。 [Lean 源码 · 由复合映射的单射性得到原映射单射](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=199#L198)

### L202 Space.discreteTopology_Gamma

在有理点子群 $\Gamma$ 中，将每个元素搬回有理矩阵坐标，即作用以固定换基的逆共轭。这样得到到有理阿代尔矩阵格的连续单射。目标格是离散拓扑，所以单点的原像在 $\Gamma$ 中开，$\Gamma$ 也离散。 [Lean 源码 · 连续单射到离散的有理矩阵格](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=205#L201)

### L207 有理子群像的离散性

有理酉群任意子群的阿代尔像包含在 $\Gamma$ 内。离散空间的子空间仍离散，所以这个像继承离散拓扑。 [Lean 源码 · 将 $\Gamma$ 的离散拓扑限制到子群像](/?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean&view=source&end=208#L207)
