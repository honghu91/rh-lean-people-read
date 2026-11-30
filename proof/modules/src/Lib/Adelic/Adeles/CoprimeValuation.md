# 有限位、完备化与 CM 共轭

设 $E$ 为数域，$\mathcal O_E$ 为其整数环。对有限位 $w$，记 $E_w$ 为完备化，$\mathcal O_w$ 为局部整数环。赋值采用乘法记法，较深的可除性对应较小的赋值。后半部分用 5040 次单位根构造一个全局整元，其与共轭的差处处可逆。 [有限位的定义](#l32-finplace) · [局部完备化的定义](#l54-locfield) · [局部整数环的定义](#l57-locint)

## 从数域到阿代尔

### L16 PlaceEmbedding

无穷位是复嵌入按复共轭取商得到的类。对每个无穷位 $w$，选一个嵌入 $\Phi_w:E\hookrightarrow\mathbb C$，要求它代表 $w$。 [Lean 源码 · 嵌入族及其代表条件](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=18#L15)

### L24 选择无穷位的代表嵌入

每个无穷位的等价类含有复嵌入。逐类选定一个代表，即构成所需的 $\Phi_w$ 族。 [Lean 源码 · 用已有的代表嵌入取得选择实例](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=25#L24)

### L29 CMType

这里的 CM 型包括数域结构、CM 域结构以及每个无穷位的一个代表嵌入。由于 CM 域全虚，嵌入每两份互为复共轭，选择恰包含每对中的一份。 [Lean 源码 · 数域、CM 性和无穷位嵌入三个条件](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=29#L27)

### L32 FinPlace

整数环是 Dedekind 环，有限位由其非零素理想标记。每个这样的理想给出数域上的离散赋值。 [Lean 源码 · 以整数环的高度一素谱记有限位](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=32#L31)

### L35 𝔸f

有限阿代尔环 $\mathbb A_{E,f}$ 是 $E_w$ 对 $\mathcal O_w$ 的限制积。一个元素在各位都有坐标，且除有限多位外坐标均属于 $\mathcal O_w$。 [Lean 源码 · 有限阿代尔环的缩写](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=35#L34)

### L39 𝔸

将每个无穷位的一份 $\mathbb C$ 与有限阿代尔取直积。对全虚数域，这给出全阿代尔环。 [Lean 源码 · 无穷部分和有限部分的直积](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=39#L37)

### L46 toAdele

将 $a\in E$ 送到无穷坐标 $(\Phi_w(a))_w$ 和有限位的对角像。每个坐标保持环运算，且 $a$ 只在有限多位可能出现分母，因此构成到阿代尔环的环同态。 [Lean 源码 · 取无穷嵌入积和有限对角映射的乘积](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=47#L44)

### L49 数域到全阿代尔的嵌入记号

把数域元素写在全阿代尔环中时，采用上面的对角映射 $\operatorname{toAdele}$。 [Lean 源码 · 注册全阿代尔的对角嵌入](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source#L49)

### L51 数域到有限阿代尔的嵌入记号

把数域元素写在有限阿代尔环中时，采用逐位的代数结构映射，即上一条全阿代尔映射的有限部分。 [Lean 源码 · 注册有限阿代尔的对角嵌入](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source#L51)

### L54 LocField

$E_w$ 是数域 $E$ 按素理想 $w$ 所定义的赋值取完备化得到的域。 [Lean 源码 · 使用高度一素理想的赋值完备化](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=54#L53)

### L57 LocInt

$\mathcal O_w$ 是完备化内赋值至多一的元素构成的子环。 [Lean 源码 · 局部完备化的整数环](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=57#L56)

### L59 局部整数环的交换半环结构

局部整数环继承完备化的交换环运算。在只需加法与乘法时，使用其交换半环结构。 [Lean 源码 · 从交换环取交换半环结构](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source#L59)

### L61 局部整数环的局部环结构

在 $\mathcal O_w$ 中，赋值等于一的元素可逆，因为其逆的赋值仍为一。其余元素恰为赋值严格小于一的理想。这是唯一极大理想，故 $\mathcal O_w$ 是局部环。 [Lean 源码 · 继承赋值整数环的局部环结构](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source#L61)

### L64 ResField

剩余域是 $\mathcal O_w/\mathfrak m_w$。将全局整数嵌入 $\mathcal O_w$ 后取剩余类，给出它作为 $\mathcal O_E$ 代数的结构。 [Lean 源码 · 剩余域及其整数环代数结构](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=64#L63)

### L67 FinPlace.q

记 $q_w$ 为有限位的绝对范数 $|\mathcal O_E/w|$。局部化与完备化保留该剩余域，故这也是局部剩余域的基数。 [Lean 源码 · 素理想的绝对范数](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=67#L66) · [数学证明 · 用局部整元逼近计算剩余域基数](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l37-card_resfield)

### L69 FinPlace.one_lt_q

非零素理想 $w$ 的商是有限域，其中 $0$ 和 $1$ 不同。因此基数 $q_w$ 严格大于一。 [Lean 源码 · 高度一素理想的范数大于一](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source#L69)

### L71 FinPlace.q_bounds

由 $q_w>1$ 得 $q_w-1>0$、$q_w\ne0$、$q_w\ge1$、$q_w>0$。这些不等式允许在局部因子中除以 $q_w$ 或 $q_w-1$。 [Lean 源码 · 将范数大于一拆为各个基本界](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source#L71)

### L74 uniformizer

完备化的离散赋值满射到赋值群。选一个赋值为 $\exp(-1)$ 的元素，作为阶数一的均匀化元 $\pi_w$。其赋值非零，所以 $\pi_w$ 在 $E_w$ 中可逆。 [Lean 源码 · 由赋值满射选均匀化元](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=75#L73)

### L77 v_uniformizer

选择均匀化元时已经指定其赋值，故 $v(\pi_w)=\exp(-1)$。 [Lean 源码 · 读出选择时的赋值等式](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source#L77)

### L80 evalAt

有限阿代尔的运算逐位定义，所以取第 $w$ 个坐标给出环同态 $\mathbb A_{E,f}\to E_w$。 [Lean 源码 · 限制积的坐标环同态](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=80#L79)

### L82 evalAt_apply

坐标环同态的取值即 $\operatorname{eval}_w(x)=x_w$。 [Lean 源码 · 展开成第 $w$ 个坐标](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source#L82)

### L87 singleAdele

把 $a\in E_w$ 放在第 $w$ 位，其余坐标置零，得到有限阿代尔。加法、乘法和零逐位保持，故这是从 $E_w$ 到有限阿代尔的非保单位环同态。 [Lean 源码 · 用单坐标函数构造环同态](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=88#L84)

### L90 singleAdele_same

在放入元素的那一位取坐标，得到原元素 $a$。 [Lean 源码 · 计算单坐标函数在同一位的取值](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source#L90)

### L92 singleAdele_of_ne

若 $v\ne w$，则在第 $v$ 位取到的分量为零。 [Lean 源码 · 计算单坐标函数在其他位的取值](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=93#L92)

### L96 Ô

将各 $\mathcal O_w$ 沿坐标投影拉回有限阿代尔环并取交，得到整有限阿代尔环 $\widehat{\mathcal O}_E$。 [Lean 源码 · 用投影的逆像取整环的交](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=96#L95)

### L98 mem_Ô

按上面的交集定义，$x\in\widehat{\mathcal O}_E$ 当且仅当对每个 $w$ 都有 $v(x_w)\le1$。 [Lean 源码 · 将交集成员关系展开为逐位赋值条件](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source#L98)

### L102 reduceAt

对整有限阿代尔 $x$，先取整数坐标 $x_w$，再在 $\mathcal O_w$ 模极大理想取剩余类。两步都是环同态，所以合成给出第 $w$ 位的约化。 [Lean 源码 · 限制到整坐标后取剩余类](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=103#L100)

### L105 局部域的可测集

以局部域的开集生成 Borel σ 代数，作为其可测结构。 [Lean 源码 · 选择局部域的 Borel 可测结构](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source#L105)

### L107 局部域的 Borel 结构

局部域的可测结构取自同一拓扑的 Borel σ 代数，因此二者按定义相等。 [Lean 源码 · 验证局部域的 Borel 空间实例](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source#L107)

### L109 有限阿代尔的可测集

以有限阿代尔的限制积拓扑生成 Borel σ 代数，作为其可测结构。 [Lean 源码 · 选择有限阿代尔的 Borel 可测结构](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source#L109)

### L111 有限阿代尔的 Borel 结构

上一条把可测结构直接取为限制积拓扑的 Borel σ 代数，所以得到相应的 Borel 空间实例。 [Lean 源码 · 验证有限阿代尔的 Borel 空间实例](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source#L111)

## 完备化之间的映射

### L115 starRingOfInvolution

设交换环的自同态 $\sigma$ 满足 $\sigma^2=\operatorname{id}$。它保持加法和乘法，交换性又给出 $\sigma(ab)=\sigma(b)\sigma(a)$。故取 $a^*=\sigma(a)$ 可得环的星运算。 [Lean 源码 · 用对合的环自同态构造 StarRing](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=116#L113)

### L118 v_algebraMap_eq_valuation

局部完备化的赋值延拓原来的 $w$ 位赋值，所以数域元素嵌入完备化后赋值保持。 [Lean 源码 · 赋值完备化的嵌入保持赋值](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=119#L118)

### L121 mem_LocInt

局部整数环是这个赋值的整数子环，故 $x\in\mathcal O_w$ 等价于 $v(x)\le1$。 [Lean 源码 · 展开局部整数环定义](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source#L121)

### L125 v_algebraMap_eq_intValuation

全局整元在数域中的赋值是整数环赋值的延拓。在局部完备化中求它的赋值，于是又得到原来的整元赋值。 [Lean 源码 · 把完备化赋值化为整元赋值](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=126#L125)

### L128 v_algebraMap_eq_one

若整元 $x$ 不属于 $w$，则 $w$ 在 $(x)$ 中的指数为零。故它在完备化中的乘法赋值为一。 [Lean 源码 · 用不属于素理想推出赋值一](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source#L128)

### L132 continuous_v

完备化的赋值群是离散的乘法群再添上零。零的邻域由小于正阈值的值构成。因此 $v(x)<\gamma$ 给出完备化在零处的开邻域。若 $x\ne0$，则当 $v(y-x)<v(x)$ 时有 $v(y)=v(x)$，故赋值在非零元附近局部常值。这给出连续性。 [Lean 源码 · 应用满射赋值的连续性判据](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=133#L132)

### L135 finite_natCast_mem

非零整数 $n$ 属于 $w$ 当且仅当 $w$ 整除非零理想 $(n)$。后者只有有限多个素因子，因此只有有限多个这样的位。 [Lean 源码 · 把成员关系改写成主理想的素因子](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=136#L135)

### L140 FinPlace.comap

对数域嵌入 $f:K\hookrightarrow L$，有 $\mathcal O_K\to\mathcal O_L$。位 $w$ 在 $K$ 中的下方位是相应素理想沿此映射的逆像。整数环扩张是整扩张，非零素理想收缩后仍给出非零素理想。 [Lean 源码 · 用整数环扩张中的下方素理想定义位的映射](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=140#L138)

### L145 FinPlace.below

当 $f$ 取给定扩张 $L/K$ 的结构嵌入时，上一条就是 $w$ 下方的 $K$ 位。 [Lean 源码 · 对结构嵌入简写下方位](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=145#L144)

### L149 DenseRange.eq

设连续映射 $f,g:X\to Y$ 在一个稠密子集上相等，且 $Y$ Hausdorff。因为对角线闭，等值集 $\{x:f(x)=g(x)\}$ 闭。它包含稠密子集，故等于 $X$。 [Lean 源码 · 对等值闭集应用稠密归纳](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=151#L147)

### L155 locMap

若 $w$ 在 $u$ 上方，赋值 $\operatorname{ord}_w$ 在 $K^\times$ 上等于 $e_{w/u}\operatorname{ord}_u$，其中 $e_{w/u}>0$。因此嵌入 $K\to L_w$ 对平移一致结构一致连续，唯一延拓为 $K_u\to L_w$。连续延拓保持环运算，因为各运算的等式可在稠密子域上检验。 [Lean 源码 · 用上下方赋值的相容性延拓数域的嵌入](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=157#L153)

### L159 continuous_locMap

局部映射由一致连续映射在完备化上的延拓组成，所以它连续。 [Lean 源码 · 使用完备化映射的连续性](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=160#L159)

### L162 locMap_algebraMap

对 $x\in K$，延拓在 $x$ 的完备化像上的取值仍是 $f(x)$ 在 $L_w$ 中的像，因为该延拓与原映射在稠密子域上一致。 [Lean 源码 · 在稠密子域上还原原来的数域嵌入](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=163#L162)

### L167 exists_v_locMap_eq_pow

取正整数 $e=e_{w/u}$。素理想分解给出 $v_w(f(x))=v_u(x)^e$ 对 $x\in K^\times$ 成立，零点也成立。两个取值函数在完备化上连续，因此它们在稠密数域上的等式延伸到所有 $x\in K_u$。 [Lean 源码 · 用正分歧指数和稠密性延拓赋值的幂公式](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=169#L167)

### L171 v_locMap_le_one

对乘法赋值 $\gamma$ 和正整数 $e$，$\gamma^e\le1$ 当且仅当 $\gamma\le1$。代入局部映射的幂公式，得到局部整性在这个映射下等价。 [Lean 源码 · 正次幂保留与一的大小关系](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=172#L171)

### L174 isEquiv_comap_locMap

上一步表明 $v_w\circ\operatorname{locMap}$ 与 $v_u$ 定义同一个赋值整数环。对域上的两个赋值，同一个整数环也给出同一个比较关系，因为可用商的赋值与一比较。因此二者等价。 [Lean 源码 · 从整数环相同得到两个赋值等价](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=175#L174)

### L177 v_locMap_eq_of_isUnit_log

假设某个像的赋值对数是 $\mathbb Z$ 中的单位，即 $1$ 或 $-1$。由幂公式，这个对数是 $e$ 乘以原赋值的整数对数，所以正整数 $e$ 整除 $1$，必为一。于是局部映射逐点保持赋值。 [Lean 源码 · 用一个对数为整数单位的值排除更高幂](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=178#L177)

### L180 v_locMap_eq_of_surjective

若 $f:K\to L$ 满射，先在 $L$ 中取赋值为 $\exp(1)$ 的元素，再选它在 $K$ 中的原像。将原像送入 $K_u$，由延拓相容性可知其像的对数为一。应用上一条，局部映射保持赋值。 [Lean 源码 · 满射数域嵌入提供对数为一的像](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=182#L180)

### L184 tendsto_place_comap_cofinite

固定 $K$ 的位 $u$。所有收缩为 $u$ 的 $L$ 位都整除由 $u$ 延伸到 $\mathcal O_L$ 的非零理想，因此只有有限多个。有限个下方位的原像仍有限，这正是位的收缩映射保持余有限滤子的条件。 [Lean 源码 · 以上方素理想都是非零理想的因子控制纤维](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=187#L184)

### L191 adeleMap

对 $L$ 的每个位 $w$，取它下方的 $K$ 位 $u$，把输入的 $x_u$ 经局部映射送入 $L_w$。局部映射保整性，而只有有限多个 $w$ 会落在输入非整的那些 $u$ 上，故这些像构成有限阿代尔。逐坐标保持环运算，因而得到环同态。 [Lean 源码 · 根据下方位映射和局部保整性构造限制积映射](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=192#L189)

### L197 finAdeleIncl

取 $f$ 为扩张 $L/K$ 的结构嵌入，即得到有限阿代尔的扩张映射 $\mathbb A_{K,f}\to\mathbb A_{L,f}$。 [Lean 源码 · 将阿代尔映射专用于数域扩张](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=197#L194)

### L199 adeleMap_apply

设 $u$ 是 $w$ 的下方位。定义给出输出的 $w$ 坐标为 $\operatorname{locMap}_{u,w}(x_u)$。 [Lean 源码 · 展开阿代尔映射的坐标定义](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source#L199)

### L201 continuous_adeleMap

在限制积的一个片上，只允许有限个输入坐标离开局部整数环。它们对应的上方位仍为有限集，故映射落入一个输出限制积片。在这些片的乘积拓扑中，每个输出坐标都是一个投影与连续局部映射的复合，所以整个映射连续。 [Lean 源码 · 用保整性、连续坐标映射和有限原像验证限制积连续性](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=202#L201)

### L204 adeleMap_algebraMap

在对角元素 $a\in K$ 上，每个输出坐标都是 $f(a)$ 在对应完备化中的像。逐坐标相等，给出它与 $f(a)$ 的整个对角有限阿代尔相等。 [Lean 源码 · 逐位应用局部映射在数域上的相容性](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source#L204)

## CM 共轭与共轭差为单位的整元

### L206 整数环的 CM 共轭

数域自同态保持代数整性，故 CM 共轭限制到 $\mathcal O_E$。限制后的映射平方仍为恒等，据此给整数环定义星运算。 [Lean 源码 · 将 CM 共轭在整数环上构造成对合](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=207#L206)

### L209 coe_star_ringOfIntegers

整数环共轭由数域共轭限制得到，所以取共轭后嵌入数域等于嵌入后取共轭。 [Lean 源码 · 展开整数环共轭的限制定义](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source#L209)

### L211 map_star_complex

每个复嵌入 $\phi:E\hookrightarrow\mathbb C$ 把 $E$ 的 CM 共轭送到通常的复共轭，因此 $\phi(\bar a)=\overline{\phi(a)}$。 [Lean 源码 · 引用 CM 域共轭在复嵌入下的刻画](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=212#L211)

### L214 map_star_CM

设 $f:K\hookrightarrow L$ 是两个 CM 域之间的嵌入。取 $\phi:L\hookrightarrow\mathbb C$。先对 $\phi\circ f$ 再对 $\phi$ 使用复共轭相容性，得到 $\phi(f(\bar a))=\overline{\phi(f(a))}=\phi(\overline{f(a)})$。由 $\phi$ 单射，$f$ 与共轭交换。 [Lean 源码 · 将两边嵌入复数后用单射消掉嵌入](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=215#L214)

### L217 有限位上的对合

以整数环共轭作用的原像定义 $\bar w$。取两次原像等于沿共轭的平方取原像，即仍为 $w$，所以有限位上的共轭是对合。 [Lean 源码 · 沿整数环共轭收缩素理想](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=218#L217)

### L222 FinPlace.IsSplit

这里把 $\bar w\ne w$ 作为 $w$ 在最大实子域上分裂的条件。在二次扩张中，这意味着下方位上有一对互异的共轭位。 [Lean 源码 · 以共轭位互异定义分裂位](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=222#L220)

### L226 mem_star_place

由共轭位的逆像定义，整元 $a\in\bar w$ 正好等价于 $\bar a\in w$。 [Lean 源码 · 展开素理想逆像的成员关系](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source#L226)

### L231 StablyUnram

这一假设要求 CM 域 $E$ 含有阶恰为 $5040=7!$ 的单位根。它提供下面构造所用的 28 次单位根，也为其他涉及小整数的构造提供足够多的单位根。 [Lean 源码 · 原始 5040 次单位根假设](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=231#L228)

### L235 StablyUnram.exists_i_c₀

取阶为 $5040$ 的单位根 $\zeta$。它是代数整数，$y=\zeta^{180}$ 的阶为 $28$，且 $\bar y=y^{-1}$。令 $i=y^7$，则 $i^2=-1$，$\bar i=i^{-1}=-i$。

令 $t=y^2$，它的阶为 $14$，有 $t^7=-1$ 和 $t+1\ne0$。因此

$$
0=\frac{t^7+1}{t+1}=t^6-t^5+t^4-t^3+t^2-t+1.
$$

设 $\omega=t-t^2-t^4$。由 $\bar t=t^{-1}$ 和 $t^{-j}=-t^{7-j}$（$1\le j\le6$），

$$
\begin{aligned}
\omega+\bar\omega
&=t-t^2+t^3-t^4+t^5-t^6=1,\\
\omega\bar\omega
&=3-(t+t^{-1})+(t^2+t^{-2})-(t^3+t^{-3})=2.
\end{aligned}
$$

$i,\omega$ 都是整元，因为它们由整单位根作整数系数多项式得到。 [Lean 源码 · 对选出的 28 次单位根展开几何和并计算共轭](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=243#L233)

### L245 StablyUnram.exists_isUnit_sub_star

令 $a=i\omega$。因为 $\bar i=-i$ 和 $\omega+\bar\omega=1$，

$$
a-\bar a=i\omega+i\bar\omega=i.
$$

而 $i(-i)=1$，故 $a-\bar a$ 在整数环中是单位。这一单位可用于消去相对不同理想中的局部可除性。 [Lean 源码 · 用 $-i$ 给出共轭差的逆元](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=246#L245) · [数学证明 · 由共轭差为单位推出相对不同理想平凡](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean#l145-differentideal_eq_top)

### L250 conjLoc

若 $\bar u=w$，数域共轭把赋值取在 $u$ 的数域映到赋值取在 $w$ 的同一个数域。将它用前面局部映射的构造延拓，得到 $E_u\to E_w$。 [Lean 源码 · 对 CM 共轭应用局部完备化映射](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=250#L248)

### L252 v_conjLoc

数域共轭是满射。应用满射数域嵌入的赋值公式，得到局部共轭保持赋值。 [Lean 源码 · 从数域共轭的满射性推出保持赋值](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=253#L252)

### L255 valuation_star

将 $x\in E$ 送进 $E_w$，再取局部共轭，得到 $\bar x$ 在 $E_{\bar w}$ 中的像。两次完备化嵌入及中间的局部共轭都保持各自的赋值，故 $v_{\bar w}(\bar x)=v_w(x)$。 [Lean 源码 · 先搬到完备化比较赋值，再搬回数域](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=256#L255)

### L260 Nat.Coprime.valuation_eq_one

设 $p,q$ 互素，且在域的赋值整数环 $B$ 中有 $v(p)<1$。这说明 $p$ 落在 $B$ 的极大理想内。若 $q$ 也落入该理想，则 Bézout 等式 $rp+sq=1$ 的左边属于极大理想，矛盾。故 $q$ 是 $B$ 的单位，$v(q)=1$。 [Lean 源码 · 互素元不能同时落在赋值环的极大理想中](/?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean&view=source&end=262#L260)
