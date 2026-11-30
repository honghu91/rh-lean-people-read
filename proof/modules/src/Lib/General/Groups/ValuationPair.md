# 矩阵、保型群与赋值环对

### L25 Finite.int_weight_induction

在有限类型上定义 $b\prec a$ 当且仅当 $w(b)<w(a)$。该关系传递且反自反，在有限集上良基。对这一良基关系应用归纳，归纳步正是所给假设。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=26#L25)

### L30 reindex_equiv

$e$ 是双射。每个 $\beta$ 元素可唯一写成 $e(x)$，故全称量词及存在量词都可沿 $e$ 重写；有限求和与有限交换乘积用双射换指标，分别应用 sum_comp 与 prod_comp。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=34#L30)

### L37 entrywise

矩阵就是双下标函数，故相等当且仅当逐项相等。点积、矩阵作用在列向量上、矩阵乘法的各项，分别展开定义即为题中所列内指标求和式。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=40#L37)

### L46 IsCompact.preimage_val

闭子空间的包含是适当映射（isProperMap_subtypeVal）。取紧集 $K$ 的逆像，便得到子空间中对应的交集为紧集。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=47#L46)

### L51 IsCompact.image_auto

将 $f$ 的连续性与 $s$ 的紧性代入 IsCompact.image，直接得到 $f(s)$ 紧。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=52#L51)

### L56 IsOpen.preimage_of_continuous

连续性的开集逆像判据说明 $f^{-1}(s)$ 开，用 $s$ 的开性即可。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=57#L56)

### L61 IsClosed.preimage_of_continuous

由连续性的闭集逆像判据，$f^{-1}(s)$ 闭。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=62#L61)

### L70 IsCompact.integrableOn

连续性限制到 $K$ 后给出 ContinuousOn；由紧集上的测度有限及 continuousOn.integrableOn_compact，得到 $f$ 在 $K$ 上可积。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=71#L70)

### L75 HasCompactSupport.integrable

由紧支撑和连续性，应用 integrable_of_hasCompactSupport。支撑上的积分由紧集有限测度控制，支撑外函数为零。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=76#L75)

### L80 integrable_of_compactSpace

紧空间的全集紧，故任何连续函数均有紧支撑。应用连续紧支撑函数的可积性。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=84#L80)

### L93 类型类实例 L93

把矩阵视为列指标再行指标的函数，使用两层乘积可测结构。各条目投影可测，按乘积构造生成全部可测集。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source#L93)

### L96 派生实例 L96

在本条额外假设下，矩阵是有限个 $R$ 坐标的积。有限个可数集的积可数，有限个局部紧空间的积局部紧。$R$ 使用 Borel 可测结构且第二可数，故积拓扑的 Borel 集由坐标取值的 Borel 条件生成，与矩阵的逐坐标乘积可测结构一致。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source#L96)

### L100 类型类实例 L100

乘法反环的拓扑经 opEquiv 与原空间相同，故也 Polish。单位群通过 $u\mapsto(u,u^{-1})$ 闭嵌入 $R\times R^{\mathrm{op}}$。闭判据来自两条乘积为单位的等式和连续乘法，所以单位群是 Polish 空间的闭子空间，仍为 Polish。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=101#L100)

### L103 派生实例 L103

行和列的指标类型可数，故所有坐标组成至多可数的族。每个坐标空间 $R$ 都有相容的完备可分度量。可数乘积仍有相容的完备可分度量，可将各度量截断至 $1$ 再取带可和权重的加权和，完备性由逐坐标完备性推出，可分性由只在有限坐标改变基点的稠密集合给出。由矩阵的积拓扑得到 `PolishSpace`。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source#L103)

### L105 类型类实例 L105

先给单位群取拓扑的 Borel 可测结构。到 $R$ 的单位元素取值映射连续且单射，因此在所给 Polish 与 Borel 条件下是可测嵌入。comap_eq 表明该 Borel 结构等于从 $R$ 拉回的指定可测结构。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=106#L105)

### L110 类型类实例 L110

把有限矩阵看作有限多个 $R$ 坐标，先逐列取积测度，再逐行取积测度，赋予其测度空间结构。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source#L110)

### L114 inclMatrix

从单位矩阵选取列 $u(j)$，得到第 $j$ 列为标准向量 $e_{u(j)}$，即 $(i,j)$ 项为 $\delta_{i,u(j)}$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source#L114)

### L117 signMatrix

将每个整数单位 $s_i$ 包含到复数后放在第 $i$ 个对角位置，非对角项为零。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source#L117)

### L119 signMatrix_one

输入为单位时每个整数单位分量都等于 $1$，因此对角矩阵为单位矩阵。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source#L119)

### L123 mul_inclMatrix

用 mul_submatrix_one，或展开乘积第 $(i,j)$ 项， Kronecker 因子使求和只取列 $u(j)$，所得为 $M_{i,u(j)}$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=124#L123)

### L126 signMatrix_mul_self

对角矩阵相乘给逐项平方，每个整数单位满足 $\epsilon_i^2=1$，包含到复数后仍成立，故乘积为单位矩阵。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source#L126)

### L130 diagGL

把单位族视为乘积环的单位，再由对角环同态把该单位送到矩阵环的单位，得到所需乘法同态。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=131#L130)

### L133 coe_diagGL

由 diagGL 定义，忘却可逆性后恰是具有 $t_i$ 对角项的矩阵。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source#L133)

### L136 transposeGL

用 $g^{\mathsf T}$ 为矩阵，$(g^{-1})^{\mathsf T}$ 为候选逆。转置反转乘法顺序，两侧乘积分别为 $g^{-1}g$ 及 $gg^{-1}$ 的转置，均为单位矩阵。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source#L136)

### L140 transvectionGL

令 $E_{ij}$ 为矩阵单位。$i\ne j$ 给 $E_{ij}^2=0$。$1+aE_{ij}$ 与 $1-aE_{ij}$ 在两个次序下的乘积都等于 $1$，故构成一般线性群的元素和其逆。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=141#L140)

### L145 intGL

把 $O$ 的子环包含逐项作用到可逆矩阵上，取一般线性群同态的像。像在乘法和取逆下封闭，故得子群。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source#L145)

### L147 mem_intGL

像中矩阵和它的逆都是从 $O$ 逐项包含而来。反过来，若二者条目都在 $O$，就将它们视为 $O$ 上的矩阵。其乘积等式可经单射的矩阵包含在 $R$ 中检验，得到它们互为逆，故原矩阵确实来自 $\operatorname{GL}_n(O)$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=149#L147)

### L153 intGL.map

由 mem_intGL 把每个 $k$ 的条目读成 $O$ 元素。单位矩阵和乘法均可逐项在 $O$ 的包含下检验，因而给到 $O$ 上一般线性群的同态。再逐项施用 $f$，得到所需同态。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=154#L153)

### L158 intGL.map_apply

把 $k_{ij}$ 连同其在 $O$ 的见证组成 $O$ 元素，对它施用 $f$，就是 intGL.map 的 $(i,j)$ 项。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source#L158)

### L160 intGL.map_eq_one

用矩阵外延性判断像是否为单位矩阵。每项条件 $f(k_{ij})=\delta_{ij}$ 与 $f(k_{ij}-\delta_{ij})=0$ 等价，因为 $f$ 保持减法及单位。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=161#L160)

### L163 mem_span_singleton_iff_exists_mul

单个生成元的子模的成员就是 $O$ 标量乘 $a$。将标量作用展开为 $R$ 内的乘法，再用交换性写成 $x=ay$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=164#L163)

### L168 congruenceGL

取 $\operatorname{intGL}$ 中在每个选定行 $e(i)$ 上的 $g-1$ 条目都在 $M$ 的矩阵。单位矩阵满足性质。若 $g,k$ 满足性质，$gk^{-1}$ 仍属 $\operatorname{intGL}$，且 $gk^{-1}-1=(g-k)k^{-1}$。所选行的 $g-k$ 条目在 $M$，$k^{-1}$ 条目在 $O$，所以乘积的条目是这些元素的 $O$ 线性组合，仍在 $M$。用除法封闭的子群判据完成构造。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=171#L168)

### L175 map_conjTranspose_mul_mul

逐项施用 $f$ 与乘积相容。假设 $f(\bar z)=\overline{f(z)}$ 又使它与共轭转置相容，因此把 $f$ 分配到三个因子即可。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=176#L175)

### L178 gram_mul

展开 $(XY)^*=Y^*X^*$，再用矩阵乘法结合律得到右边的分组。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=179#L178)

### L181 gram_mul_of_gram_eq

由 gram_mul，先将 $x^*Jx$ 换成 $J'$，再用 $y^*J'y=J''$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=182#L181)

### L184 gram_inv_of_gram_eq

把 $J'=x^*Jx$ 代入，并按 gram_mul 合并 $x$ 和 $x^{-1}$，剩下单位矩阵对 $J$ 的合同作用。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=185#L184)

### L189 U

取满足 $g^*Jg=J$ 的一般线性群元素。单位元显然满足，gram_mul_of_gram_eq 和 gram_inv_of_gram_eq 分别给乘积与逆的封闭性，故构成子群。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=190#L189)

### L193 USign

将 $J$ 取为给定符号的对角矩阵，所得 $U(J)$ 即这个缩写。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source#L193)

### L197 mem_U

展开 $U(J)$ 作为子类型的定义，其成员条件正是矩阵等式 $g^*Jg=J$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source#L197)

### L199 类型类实例 L199

把酉群元素视为一般线性群元素，再取其底层矩阵，即所需强制转换。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source#L199)

### L203 U.form_mul_inv_eq

从 $g^*Jg=J$ 在右边乘 $g^{-1}$，得到 $Jg^{-1}=g^*J$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source#L203)

### L205 U.coe_inv

在 form_mul_inv_eq 两边左乘 $J$，利用 $J^2=1$，得到 $g^{-1}=Jg^*J$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source#L205)

### L209 U.inv_val_eq_conjTranspose

在 form_mul_inv_eq 取 $J=1$，化简两边即得到 $g^{-1}$ 的矩阵为 $g^*$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=210#L209)

### L212 U.gram_invariant

展开 $(gA)^*=A^*g^*$；用结合律把中间三项合为 $g^*Jg$，再换成 $J$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=213#L212)

### L215 U.form_mulVec_mulVec

将 $\overline{gx}$ 改写后与行列乘积展开重组，题中左侧成为 $\bar x\cdot((g^*Jg)y)$。用 $g^*Jg=J$ 即得右侧。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=216#L215)

### L219 U.of

由于 $M^*JM=J$ 为单位矩阵环元素，乘积为单位推出右因子 $M$ 为单位（isUnit_of_mul_isUnit_right，矩阵环在这里使用相应的可逆性判据）。取这个单位见证，并附上已知的保形等式。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=220#L219)

### L224 U.map

一般线性群上的逐项映射给乘法同态。对 $g^*Jg=J$ 应用逐项 $f$，由 map_conjTranspose_mul_mul 和 $f(J)=J'$ 得 $f(g)^*J'f(g)=J'$，从而同态的值域可限制到 $U(J')$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=226#L224)

### L230 U.mem_range_map

因 $g$ 保持 $J'$，把 $M$ 逐项施用 $f$ 后所得的保形等式可写为 $f(M^*JM)=f(J)$。由 $f$ 单射得 $M^*JM=J$。$J$ 可逆，故 U.of 将 $M$ 构造为 $U(J)$ 元素；用矩阵外延性，其像就是 $g$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=232#L230)

### L235 U.conj

对 $g\in U(J')$ 取 $xgx^{-1}$。依次使用 $x^*Jx=J'$、$g^*J'g=J'$ 及逆矩阵的合同等式，得它保持 $J$。逆构造为 $k\mapsto x^{-1}kx$，以同样的合同公式验证。消去中间的 $x^{-1}x$，得到互逆和乘法相容。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=238#L235)

### L242 U.det

对 $g^*Jg=J$ 取行列式，以行列式的乘法性与共轭转置公式得到 $\overline{\det g}\det J\det g=\det J$。用 $\det J$ 是单位消去它，得到单位模条件。取行列式保乘法，故得到到酉标量群的同态。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=243#L242)

### L245 U.continuous_map

连续映射 $f$ 逐项作用在矩阵上连续，也逐项作用到逆矩阵的坐标上。利用一般线性群拓扑及目标的子空间拓扑，限制到 $U(J)$ 并取值于 $U(J')$ 后仍连续。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=246#L245)

### L252 isClosed_U

在一般线性群上，$g\mapsto g^*Jg$ 连续。Hausdorff 矩阵空间中与常值 $J$ 相等的集合闭，正是 $U(J)$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source#L252)

### L254 类型类实例 L254

由 isClosed_U，$U(J)$ 是局部紧一般线性群的闭子空间，故局部紧。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=255#L254)

### L257 类型类实例 L257

一般线性群是 Polish 空间，因为它可由矩阵和逆矩阵闭嵌入一对矩阵空间；矩阵空间是有限个 Polish 坐标的积。由 isClosed_U，闭子空间 $U(J)$ 仍 Polish。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source#L257)

### L262 isClosed_of_entries_eq_one

对每个满足 $p(i,j)$ 的指标，条目映射和常值 $1$ 都连续，并由假设在 $S$ 上相等。用 EqOn.closure，两者在闭包中仍相等；再用这些等式对 $S$ 的刻画，得到闭包包含于 $S$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=264#L262)

### L268 U.isClosedEmbedding_mat

一般线性群通过矩阵及其逆的图闭嵌入两个矩阵空间，限制到闭子群 $U(J)$ 仍闭嵌入。因 $J$ 可逆，form_mul_inv_eq 将逆矩阵写成连续公式 $J^{-1}g^*J$，所以这张图是底层矩阵映射再复合一个连续函数的图嵌入。沿后者约去，得到只取底层矩阵的闭嵌入。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=271#L268)

### L273 U_one_mem_unitaryGroup

对 $J=1$，由 inv_val_eq_conjTranspose 可将单位群逆矩阵改写为共轭转置，逆元两侧的等式即通常酉矩阵的条件。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=274#L273)

### L276 类型类实例 L276

标准酉矩阵由 U_one_mem_unitaryGroup 满足各条目范数至多 $1$。因此条目落在有限个复闭单位圆盘的积中，该积紧。用 U.isClosedEmbedding_mat 的紧逆像性质，整个 $U(1)$ 紧。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=278#L276)

### L280 类型类实例 L280

由 signMatrix_one，全正号的对角形式等于单位矩阵，沿此等式沿用 $U(1)$ 的紧空间实例。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source#L280)

### L282 U.borelSpace

用 $U(J)$ 的子空间可测结构。它来自一般线性群的 Borel 结构，而子空间拓扑的 Borel 结构正是沿子类型包含拉回的结构。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source#L282)

### L287 类型类实例 L287

矩阵上的体积是有限坐标的积测度。逐层应用乘积测度的 $\sigma$ 有限性实例，得到矩阵体积的 $\sigma$ 有限性。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source#L287)

### L289 isAddHaarMeasure_pi

在函数空间 $n\to A$ 上取各坐标的体积积，应用有限积的 IsAddHaarMeasure 实例，得到加 Haar 测度。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source#L289)

### L291 类型类实例 L291

矩阵的测度就是两层有限函数空间的积体积。两次应用 isAddHaarMeasure_pi，得到其为加 Haar 测度。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=293#L291)

### L300 Heisenberg

数据是一函数 $\beta:W\times W\to\mathbb C$，分别对两个加法变量乘法化，满足 $\beta(x,x)=1$、$|\beta(x,y)|=1$，并且关于一对变量联合连续。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=306#L300)

### L314 Heisenberg.Rep

每个 $x\in W$ 指定一个连续复线性算子 $\rho_x$。要求 $\rho_0$ 为恒等，$\rho_x\rho_y=\beta(x,y)\rho_{x+y}$，每个算子保持范数，而且 $(x,v)\mapsto\rho_x(v)$ 联合连续。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=318#L314)

### L322 Heisenberg.IsVacuum

真空函数 $e$ 连续、可积、偶且逐点等于其复共轭，满足 $e(0)=1$。另要求对任意 $x,y$，积分中将 $e(z)$ 与 $e(x-z-y)$ 相乘并插入相位 $\beta(z,y)\beta(z+y,x)$，所得积分恰为 $e(y)e(x)$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=328#L322)

### L332 Heisenberg.MultiplierAction

要求每个群元素的作用保持 $\beta$ 和测度。给定连续乘子 $\Delta$，在单位处为 $1$，在逆元处取对应复共轭。对任意 $g,h$，将积分核 $e(hx)e(ghy)\beta(x,y)e(x+y)$ 的二重积分乘上 $\Delta(g)\Delta(h)\Delta((gh)^{-1})$，要求结果为 $c(g,h)$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=341#L332)

### L349 twistedNorm

按 $i=0,1,\ldots,p-1$ 的顺序取 $\tau^i(\delta)$ 相乘。空列表的积为 $1$，所以此定义也涵盖 $p=0$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source#L349)

### L353 IsTameAtLevel

要求 $\sigma$ 固定 $m$，存在 $e$ 使其前 $p$ 个迭代值的和模 $m$ 等于 $1$，且 $p>0$、$\sigma^p=1$。此外，对每个 $0<i<p$ 和每个素理想 $P$，若 $\sigma^i(x)\equiv x\pmod P$ 对所有 $x$ 成立，则要求 $m\in P$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=354#L353)

### L358 IsProfiniteRing

要求每列 $x_N$ 存在唯一 $L$，使对每个非零自然数 $M$，在自然数超滤子的意义下最终有 $x_N-L$ 被 $M$ 整除。这就是所定义的极限条件。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=359#L358)

### L363 U.mapEnd

对 $J=1$，用 U.map 把与对合交换的环自同态逐项作用在酉矩阵上。单位形式在该环映射下保持，因此结果为此酉群的乘法自同态。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source#L363)

### L365 twistedNorm_conj

用 $\tau$ 的乘法性展开。第 $i$ 项为 $(\tau^iy)^{-1}\tau^i(\delta)\tau^{i+1}y$，相乘时相邻的 $\tau^{i+1}y$ 成对消去。剩下首项的 $y^{-1}$ 与尾项的 $\tau^py=y$，夹着原扭范数。空积时两侧也等于单位元。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=367#L365)

### L369 twistedNorm_mem

由 $\delta\in K$ 与 $\tau$ 保持 $K$，逐次得每个 $\tau^i(\delta)\in K$。有限积由子群乘法封闭性仍在 $K$，空积为单位元。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=370#L369)

### L372 map_twistedNorm

从相容假设逐次得到 $e(\sigma^i(\delta))=\tau^i(e(\delta))$。因 $e$ 保持有序积与单位，施于扭范数即得目标扭范数。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=373#L372)

### L375 twistedNorm_succ'

把前 $p+1$ 项拆成第零项与后 $p$ 项。后者是原前 $p$ 项逐个作用 $\tau$ 后相乘，由 $\tau$ 保持乘法，等于 $\tau$ 作用在扭范数的结果。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=376#L375)

### L382 IsValuationPair

给定 $a,b\in A$，要求能取子环 $R$ 中的幂等元 $e$，使由 $a,b$ 共同生成的 $R$ 子模包含于 $a-e(a-b)$ 生成的子模。后者生成元可写成 $(1-e)a+eb$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source#L382)

### L384 isValuationPair_valuationSubring

若 $a$ 或 $b$ 为零，选 $e=0$ 或 $1$ 以保留另一项。两者非零时，由赋值子环条件得 $a/b\in O$ 或 $b/a\in O$。前种取 $e=1$，则二者均为 $b$ 的 $O$ 倍数；后种取 $e=0$，则二者均为 $a$ 的 $O$ 倍数。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=385#L384)

### L387 IsValuationPair.top

把目标的环境环取为 $R$ 自身。对 $a,b\in R$，先在原包含 $R\subset A$ 中用假设取幂等元和两个系数。它们都属于 $R$，包含单射把相应等式拉回 $R$，遂得到 $R$ 作为自身全子环的条件。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=388#L387)

### L393 cutGL

在矩阵环中取 $M\mapsto eM+(1-e)I$。由 $e^2=e$，有 $(1-e)^2=1-e$ 和 $e(1-e)=0$，所以该映射保乘法和单位。Units.map 因而给所需的一般线性群自同态。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source#L393)

### L397 U.cutAt

由自伴性，切分矩阵的共轭转置仍按 $e,1-e$ 切分。两者相乘时混合项为零，结果为 $e g^*g+(1-e)I$。因 $g\in U(1)$，该式等于 $I$，故 cutGL 限制为酉群自同态。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean&view=source&end=398#L397)
