# 射影空间与线性系

### L22 LineBundle.isUnit_transition

在同时落入两个开集的点上，过渡函数 $g_{ij}g_{ji}=g_{ii}=1$。故 $g_{ij}$ 是单位，逆为 $g_{ji}$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=23#L22)

### L25 LineBundle.pull_comp

沿 $q$ 拉回沿 $p$ 得到的开集，就是沿 $p\circ q$ 取逆像。过渡函数也在同一个复合点上求值，故两个拉回相等。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source#L25)

### L27 LineBundle.pull_id

恒等映射的逆像保留开集，点和过渡函数的取值也都不变。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source#L27)

### L32 LineBundle.exists_section_mul

固定 $M$ 的图表 $U_i$。在 $\pi^{-1}U_i\cap\pi^{-1}V_a$ 上取函数 $u_{i,a}\cdot\pi^*s_a$。它正则。若改变 $a$，$L^{-1}$ 的过渡因子与 $s$ 的因子相消。若改变到同一底点的另一个提升，则由 $H$ 值不变。因此用 exists_ofSection_glue 沿 fpqc 映射下降为 $U_i$ 上的正则函数 $r_i$。按 ofSection 的定义，将其在未落入 $U_i$ 的环值点取值置零，得所需取值公式。
 
在 $U_i\cap U_j$ 上，所需 $M$ 过渡关系拉回后可由局部乘积直接推出。因 $\pi$ 为概形论支配，正则函数的相等可由这些拉回来检验，故 $r$ 是截面。若 $u$ 和 $s$ 都是标架，每个局部乘积是单位，故 $\pi^{-1}U_i$ 全落入 $r_i$ 为单位的开集。用 $\pi$ 的满射性下推开集包含，得 $r$ 也是标架。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=44#L32)

### L49 LineBundle.exists_isFrame_of_fpqc

在 L32 中将源线丛取为平凡线丛及常数 $1$ 标架，目标取为 $L$。把 $u$ 看成所需的拉回标架，题设正好是其沿纤维的相容条件。下降截面的标架结论给出 $L$ 的标架。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=51#L49)

### L53 LineBundle.IsIsomorphic.refl

在第 $(i,j)$ 个交开集取 $u_{ij}=g_{ij}$。它正则，由 L22 为单位。线丛 $K\otimes K^{-1}$ 的过渡关系由 $g$ 的余循环律相消得到，所以这些 $u_{ij}$ 是标架。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=54#L53)

### L56 LineBundle.IsIsomorphic.exists_isFrame

同构给出 $L\otimes M^{-1}$ 的标架。将它与 $M$ 的标架相乘，用 L32 的恒等覆盖情形得到 $L$ 的标架。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=57#L56)

### L59 LineBundle.IsIsomorphic.mul

取两个给定标架在共同交开集上的逐点乘积。正则性及单位性保持，过渡乘子相乘得到 $(L\otimes N)\otimes(M\otimes P)^{-1}$ 的过渡函数，故这个乘积是所需标架。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=61#L59)

### L63 LineBundle.IsSection.pull

将截面及图表一同沿 $p$ 拉回。正则性与过渡等式在拉回点复合 $p$ 后就是原来的截面条件。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=64#L63)

### L70 LineBundle.IsFrame.pull

由 L63 得截面条件。拉回点位于逆像图表时，其像位于原图表，原标架在该点取单位值。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source#L70)

### L72 LineBundle.IsFrame.inv

逐图表取标架局部函数的单位逆。逆随环同态交换，故仍正则。原过渡等式取逆给出对偶过渡等式，且局部值仍为单位。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source#L72)

### L74 LineBundle.IsFrame.mul

逐个共同图表取两个标架的乘积。两局部值皆为单位，正则性和截面过渡律也随乘积保持。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source#L74)

### L80 LineBundle.IsFrame.exists_eq_mul

在每个图表上以局部标架 $u_i$ 除截面 $s_i$。比例函数正则，且在交集上因相同过渡因子相消而一致。沿恒等映射用 exists_ofSection_glue，把这些比例黏成全局函数 $c$，局部即 $s_i=cu_i$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=82#L80)

### L88 Pic

对带索引集的线丛按 IsIsomorphic 取商。自反性用 L53。交换两个线丛时取原标架的逆，并与平凡的自同构标架比较，得到对称性。传递性由 L59 的标架乘积与 L56 的标架传递给出，公共线丛的自同构配对用 L53 平凡化。这样商所用关系是等价关系。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=90#L88)

### L93 LineBundle.picClass

$\operatorname{picClass}(K)$ 是把 $K$ 和它的图表索引集一起送入 L88 的商所得的类。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source#L93)

### L95 LineBundle.picClass_eq_of_le

在 $L$ 的图表 $i$ 与 $M$ 的图表 $a$ 的交上，取 $L$ 的过渡函数 $g_{i,e(a)}$。细分条件使它在那里正则并为单位。用题设识别 $M$ 的过渡与 $L$ 的相应过渡，余循环律说明这些函数组成 $L\otimes M^{-1}$ 的标架，故两类相等。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=97#L95)

### L99 类型类实例 L99

在代表元上定义加法为线丛乘积，负号为对偶，零元为平凡丛。L59 保证加法尊重等价，标架取逆保证对偶尊重等价。重新排列、重新结合交开集的索引，并用 L95 的细分条件，得到加法交换律、结合律和平凡丛单位律。线丛与对偶的乘积由 L53 平凡化，故负号给出加法逆。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=103#L99)

### L105 LineBundle.picClass_eq_iff

相等的两个商类具有等价的代表，反向由商映射识别等价代表。这里商的关系就是 IsIsomorphic。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source#L105)

### L107 LineBundle.picClass_mul

Picard 类的加法在代表元上定义为线丛乘积，故等式由定义成立。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source#L107)

### L109 LineBundle.exists_isFrame_of_picClass_eq_zero

零元由平凡线丛代表。用 L105 将类等式变成同构，再用 L56 传递平凡丛的常数 $1$ 标架。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=110#L109)

### L114 Pic.pull

在代表元上把类沿 $p$ 拉回。由 L70，标架也能拉回，所以同构关系保持，且该定义下降到商。拉回保持线丛乘积，故所得映射可加。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=115#L114)

### L117 Pic.pull_picClass

对代表为 $K$ 的 Picard 类，拉回定义直接给出代表 $p^*K$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source#L117)

### L119 Pic.pull_comp

选取 $c$ 的代表线丛，应用 L25 的线丛拉回复合律，再取类。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source#L119)

### L121 Pic.pull_id

选取 $c$ 的代表线丛，沿恒等映射拉回得到同一线丛，再取类。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source#L121)

### L123 Pic.eq_zero_of_isLocalRing

局部环谱的闭点落在代表线丛的某个图表，该图表包含闭点的所有一般化，故覆盖整个谱。在这一图表上过渡函数自身为 $1$。将平凡丛的单图表作为细分，用 L95 得代表类为零。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=125#L123)

### L129 eval₂_mul_of_isHomogeneous

展开成单项式求和。齐次性使每个非零系数对应的单项式总次数为 $n$，所以把每个坐标乘 $c$ 都从该单项式提出同一个 $c^n$。再用分配律从和中提出它。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=131#L129)

### L133 ProjSpace.X_mem_homogeneousSubmodule

单个变量 $X_i$ 的总次数为一，因此属于一次齐次子模。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=134#L133)

### L139 ProjSpace

射影空间以 $\mathbb Z[X_i:i\in\iota]$ 的总次数分次取 $\operatorname{Proj}$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source#L139)

### L145 ProjSpace.coordRatio

$X_j/X_i$ 是 $X_i$ 的齐次局部化中的零次分式。将它视为标准开集 $D_+(X_i)$ 的截面，并在未落入该开集的环值点取零。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=146#L145)

### L148 ProjSpace.coordRatio_mul

在同时落入 $D_+(X_i)$ 和 $D_+(X_j)$ 时，把三个分式限制到公共开集。齐次局部化中，分子分母交叉乘法给出 $(X_j/X_i)(X_k/X_j)=X_k/X_i$。取环值点的值保持乘法，故等式成立。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=151#L148)

### L155 ProjSpace.hyperplaneBundle

取标准开集 $D_+(X_i)$ 及 L145 的过渡函数。变量是正次数齐次代数生成元，所以 iSup_basicOpen_eq_top' 给出覆盖。过渡函数在其局部化图表正则，$X_i/X_i=1$，L148 给出余循环律。因此这些数据定义超平面线丛。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=159#L155)

### L161 ProjSpace.isAffineOpen_chart

$X_i$ 齐次且次数为正，由 isAffineOpen_basicOpen，其标准开集是仿射开集。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=162#L161)

### L166 LineBundle.IsHomogCoords

$v$ 为齐次坐标的条件逐个对 $j$ 检查。环值点整体落入第 $j$ 图表等价于 $v_j$ 是单位，且此时该图表的第 $k$ 个过渡值恰为 $v_k v_j^{-1}$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=167#L166)

### L171 LineBundle.IsLinearSystem

线性系统要求每个 $g_{ij}$ 在第 $i$ 图表中正则，并在未落入第 $i$ 图表的环值点取零。在第 $i$ 图表内，整列 $g_{i,-}$ 必须满足 L166 的齐次坐标条件。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=173#L171)

### L178 ProjSpace.isLinearSystem_hyperplaneBundle

坐标比分式在自己的标准图表正则，在外面的取值由定义为零。固定点落入 $D_+(X_i)$。在该仿射图表内，$D_+(X_j)$ 对应于 $X_j/X_i$ 的基本开集，故整体落入 $D_+(X_j)$ 等价于该比值为单位。再由 L148 作除法，得到在第 $j$ 图表的所有坐标比。因此第 $i$ 行的过渡值满足 L166。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=183#L178)

### L187 LineBundle.IsLinearSystem.ext_of_transition_eq_mul

若点同时落入 $L'$ 的第 $i$ 图表和 $M$ 的第 $j$ 图表，对题设等式取 $k=j$，得到 $M_{ji}L'_{ij}=1$。两个因子皆为单位，故由两套齐次坐标条件，点亦落入 $M$ 的第 $i$ 图表和 $L'$ 的第 $j$ 图表。借各自覆盖，比较环值点上这两方向的包含，得每个同标号开集相等。在公共的第 $i$ 开集里，令 $j=i$ 便得所有过渡值一致。在外面两者都取零，故用 LineBundle.ext 得两系统相等。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=190#L187)

### L192 LineBundle.IsLinearSystem.isSection

固定 $j$，每个 $M_{ij}$ 在第 $i$ 图表正则。在交图表上，齐次坐标条件给出 $M_{ij}=M_{ik}M_{kj}$，正是这列函数作为截面的过渡律。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=193#L192)

### L197 LineBundle.IsLinearSystem.pull

拉回图表为原图表的逆像，过渡函数是沿 $p$ 复合。在测试点上，正则性、外部零值以及齐次坐标条件都由原点对应的条件给出。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=198#L197)

### L203 LineBundle.IsLinearSystem.mul

乘积的图表取两图表的交，过渡为对应过渡函数之积，故正则。若点未落入交图表，至少一项取零。在交图表内，乘积坐标是两坐标的乘积，乘积为单位等价于两因子都是单位，归一化后的比也是分别归一化的比的乘积，故满足齐次坐标条件。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=204#L203)

### L206 LineBundle.IsHomogCoords.pull_iff

在 $p^*L$ 上对 $t$ 求开图表和过渡函数，定义上等于在 $L$ 上对 $p\circ t$ 求相同数据，故齐次坐标条件等价。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=207#L206)

### L209 LineBundle.IsHomogCoords.smul

单位 $u$ 同时乘到各坐标上，保留每个坐标的单位性，并在任一可用分母的比值中相消，所以仍是同一环值点的齐次坐标。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=210#L209)

### L212 LineBundle.IsHomogCoords.map

因 $v_i$ 是单位，原点落入第 $i$ 图表，沿 $\phi$ 换基后仍然落入。过渡函数在该图表正则，故其归一化坐标逐项变成 $\phi(v_j)/\phi(v_i)$。线性系统保证这一行是新点的齐次坐标，乘单位 $\phi(v_i)$ 即得 $\phi(v)$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=214#L212)

### L216 LineBundle.IsHomogCoords.mul

在乘积图表中，$v_iw_j$ 为单位当且仅当 $v_i,w_j$ 都为单位。此时对每个新坐标的比，分别用两套齐次坐标等式相乘，即得乘积过渡函数。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=217#L216)

### L219 LineBundle.IsHomogCoords.ne_zero

局部环谱的闭点落入某一图表，故整个环值点落入该图表。其坐标由 L166 为单位，特别非零。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=220#L219)

### L224 ProjSpace.exists_isHomogCoords

选 $v_i$ 为单位的下标 $i$。对多项式作 $X_j\mapsto v_j$ 的代入，由于 $v_i$ 可逆，映射延至 $X_i$ 的齐次局部化的零次部分，从而给出第 $i$ 仿射图表中的点。该点的坐标比是 $v_j/v_i$，由 L178 得这组坐标，再用 L209 乘回 $v_i$。将所造点与给定的 $b:\operatorname{Spec}A\to S$ 配成乘积点，第二投影是 $b$，第一投影保留已得坐标。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=232#L224)

### L236 LineBundle.IsProjEmbedding

IsProjEmbedding 要求 $L$ 是线性系统且 $s$ proper。它还要求任意两个同一环上的点，若落入同一图表，有相同的全部过渡坐标和相同的底点，则这两个点相等。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=238#L236)

### L243 LineBundle.IsProjEmbedding.eq_of_isHomogCoords

选题设中 $a$ 落入的图表 $i$。由共享的齐次坐标，$v_i$ 是单位，故 $t$ 也落入该图表。所有过渡值都等于同一 $v_j/v_i$。与相同底点条件一起使用 IsProjEmbedding 的点唯一性即可。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=245#L243)

### L247 LineBundle.IsProjEmbedding.of_isPullback

沿换基方块拉回线性系统，使用 L197。proper 性在换基下保持。具有相同新底点和图表坐标的两个点投到原空间后仍满足原唯一性条件，因此原投影相等。拉回方块的泛性质给出原来两个点相等。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=249#L247)

### L253 isProjEmbedding_projSpace

先在 $\operatorname{Spec}\mathbb Z$ 上验证。超平面丛是线性系统（L178）。有限个变量给出有限型分次代数，由分次 $\operatorname{Proj}$ 的 proper 定理得到在其零次部分的谱上 proper。零次部分是有限 $\mathbb Z$ 代数，复合后仍 proper。
 
对落在同一标准图表的两个点，用仿射开集的环映射比较。零次齐次局部化的每个元素形如 $a/X_i^n$，其中 $a$ 是 $n$ 次齐次式。L129 说明其值是把 $a$ 代入归一化坐标 $X_j/X_i$ 后的值。故各比值一致时，两环映射相同，于是图表中的点相同。最后沿 $S\to\operatorname{Spec}\mathbb Z$ 换基，用 L247 得乘积情形。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=267#L253)

### L272 LineBundle.exists_picClass_eq_pull_hyperplane

对第 $i$ 图表上的截面 $s_j$，取单位值开集 $W_{ij}$。在任一 $x\in X$ 上选 $p$ 的原像点，以其剩余域点应用假设，得至少一个截面分量非零，从而为单位。因此这些 $W_{ij}$ 覆盖 $X$。在落入 $W_{ij}$ 的任一环值点，用 L224 将这一行的截面值作齐次坐标，构造到 $\mathbb P^\kappa\times X$ 且位于原点上方的点。
 
这些局部构造对环态射相容，由 L212 识别换基后的坐标。换第 $i$ 图表时，整行截面值只乘同一个单位，因此仍给出同一点，由 L243 的坐标唯一性核对。用 exists_hom_of_cover 黏合，再取第一投影得 $f:X\to\mathbb P^\kappa$。对落在任意原图表的环值点，单位判据和坐标比可在上述开覆盖的逆像上检验，因此整行截面值给出 $f^*\mathcal O(1)$ 的齐次坐标。
 
在 $L$ 第 $i$ 图表和 $f^*\mathcal O(1)$ 第 $j$ 图表的交上，以 $s_j$ 的局部值作标架分量。它正则并为单位。改变 $i$ 乘 $L$ 的过渡函数，改变 $j$ 乘坐标比的对偶过渡函数。故这些值是 $L\otimes(f^*\mathcal O(1))^{-1}$ 的全局标架，L105 给出 Picard 类等式。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=286#L272)

### L290 LineBundle.IsLinearSystem.exists_hom_projSpace

用 L192 的各列 $N_{-,k}$ 作为全局截面。在每个图表中，对角一项为 $1$，所以满足 L272 的无共同零点条件。得到 $f$ 后取 $j=(f,s)$，其第二投影是 $s$。记 $M=f^*\mathcal O(1)$。在 $N$ 第 $i$ 图表和 $M$ 第 $j$ 图表的交上，L272 的坐标是 $N_{i,-}$，且 $N_{ii}=1$。于是 $M_{jk}=N_{ik}/N_{ij}=M_{ji}N_{ik}$。由 L187，$M=N$，故拉回的整个线性系统等于 $N$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=294#L290)

### L298 HasProjEmbedding

对于 $s:X\to S$，`HasProjEmbedding s` 是一个命题类。其构造数据为有限指标类型 $I$、一个以 $I$ 为坐标指标的线性系 $P$，以及 $P$ 对 $s$ 满足 `IsProjEmbedding` 的证明。由唯一的构造方式可把该命题等价地写成这些数据的存在性，源码用 `mk_iff` 生成此等价式。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean&view=source&end=299#L298)
