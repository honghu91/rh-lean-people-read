# 辅助酉对、局部层与堆叠行列式

辅助对将扭转角色放入剩余矩阵的指定方块。无穷位则用正、负 Fock 字母把权向量写成多项式。最后几个引理给出堆叠行列式及其坐标的变换律。[算术核估计与点形式](/proof/notes?file=src%2FNew%2FRows%2FMemberKernels.lean#l143-exists_modkernel_integral_bound)

### L33 LevelPlaces.ChosenGL

在每个所选位点 $w\mid M$ 取其剩余域上的 $\mathrm{GL}_r(k_w)$，再取这些有限群的直积。[Lean 源码 · 定义](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=33#L32)

### L40 firstBlockHom

在 $M$ 位点把 $g_w\in\mathrm{GL}_r(k_w)$ 扩成关于指标嵌入 $u$ 的 $\operatorname{diag}(g_w,1)$，在 $Q$ 位点取单位。每处的块扩充保乘法，故得到进入全部位点剩余群直积的群同态。[Lean 源码 · 块扩充](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=41#L38)

### L45 auxLevel

在 $M$ 位点取标准包含矩阵各列的逐点稳定子，在 $Q$ 位点取保持其补指标所张空间的抛物子群。将这些子群取直积作为辅助剩余层。[Lean 源码 · 定义](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=47#L43)

### L58 AuxPair

辅助对保留两族有限位点、小侧 Hermitian 空间 $W$、符号和指标次序、到较大秩 $n$ 的嵌入、正负两套列数，以及带无穷位权的角色 $\mu$。其驯部分在两族位点之外为一，且小侧秩 $r$ 严格小于 $n$。[Lean 源码 · 数据结构](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=66#L54)

### L76 AuxPair.levelGroup

在有限最大紧群 $K_0$ 中取 L45 辅助剩余层的原像，即在 $M$ 上固定指定列，在 $Q$ 上保持补块空间。[Lean 源码 · 拉回的层](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=76#L74)

### L80 AuxPair.resDetDatum

对一族 $n\times r$ 剩余矩阵 $X$，若在任一个 $M$ 位点偏离标准包含则给值零。否则在 $Q$ 位点取 $X$ 的嵌入行构成的方阵，施加驯角色于该方阵的行列式，再将各位点的值相乘。[Lean 源码 · 数据函数](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=81#L78)

### L84 AuxPair.κ

在无穷位 $\tau$、高度 $i$ 取混合列数 $k_\tau^+(i)+k_\tau^-(n-i)$。负列经过补高度后给出对偶权的图形部分。[Lean 源码 · 混合权](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=84#L83)

### L88 AuxPair.detExp

混合权的行列式指数是 $e_\tau=-\sum_{i=1}^{n-1}k^-_\tau(i)$，与 L84 的列数一起指定大侧 Weyl 表示。[Lean 源码 · 行列式指数](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=88#L86)

### L92 AuxPair.auxLevelChar

在 $Q$ 位点将嵌入行和列组成的对角块记为 $g_{00}$，取 $\psi_w^{-1}(\det g_{00})$，再取所有这些位点的乘积。在所选抛物子群内，该对角块相乘等于乘积矩阵对应块，故此定义保乘法。[Lean 源码 · 抛物块与角色](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=94#L90)

### L98 AuxPair.levelChar

将有限层元素约化到 L45 的剩余层，再施加 L92 的角色。[Lean 源码 · 定义](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=98#L96)

### L102 AuxPair.FormV

在标准大空间 $I_n$ 取权和行列式指数为 L84、L88，层及有限角色由 L76、L92 指定的代数形式空间。[Lean 源码 · 层形式](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=102#L100)

### L106 AuxPair.chosenGLRep

在 $\pi$ 的辅助层角色空间上，用 L40 的块扩充的整提升作用，再乘 $\prod_{w\mid M}\psi_w(\det g_w)$。在 $M$ 位点，块扩充在共轭下保持固定指定列的子群。在 $Q$ 位点它是单位矩阵，所以保持层及层角色。两个整提升之商属于主同余核，核上的层角色为一，故两个提升作用相同。有限层作用与行列式角色都保乘法，合成给出表示。 [有限约化作用如何下降到层空间](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean#l205-levelrep) · [Lean 源码 · 检查层稳定及表示乘法](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=111#L104)

### L115 AuxPair.formAction

将 L106 应用于大侧代数形式的表示，得到 $\mathrm{ChosenGL}$ 在辅助层形式上的作用。[Lean 源码 · 定义](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=115#L113)

### L119 AuxPair.tensorPoly

以正权和负权 Weyl 基指标的对为张量积基。将每对基向量送到其正 Fock 多项式与负 Fock 多项式的乘积，再线性延拓。[Lean 源码 · 张量积基上的线性组合](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=121#L117)

### L124 AuxPair.tensorPoly_vecMulVec

将 $a$、$b$ 分别按坐标单位向量展开。外积张量的相应系数为 $a_i b_j$。L119 的像为 $\sum_{i,j}a_i b_j P_i^+P_j^-$，用分配律分成 $\operatorname{letterPoly}_+(a)\operatorname{letterPoly}_-(b)$。[Lean 源码 · 两边的有限和展开](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=127#L123)

### L131 AuxPair.harmonicPoly

先用整数 Cartan 矩阵将混合 Weyl 权向量送到正负权的张量积，再应用 L119 将其写成 Fock 多项式。[Lean 源码 · 两次线性映射的复合](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=131#L129)

### L134 AuxPair.a

取固定酉角色 $\upsilon$ 的 $r_-$ 次幂，其中 $r_-$ 为小空间 $W$ 的负号数。[Lean 源码 · 角色定义](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=134#L133)

### L138 AuxPair.b

大侧使用角色 $\mu\upsilon^{\lfloor n/2\rfloor}$，它是 $\mu$ 的秩 $n$ 扭转。[Lean 源码 · 角色定义](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=138#L136)

### L142 AuxPair.pairThetaKernel

对 $W$ 与标准大侧 $I_n$，使用 L134、L138 的角色构造 theta 核。[Lean 源码 · 核的定义](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=142#L140)

### L146 AuxPair.auxDatum

将模 $M^2Q$ 的剩余矩阵进一步约化到每个位点剩余域，用 L80 的数据函数对有限真空命名，得到 Hom 空间上的有限 datum。[Lean 源码 · 有限数据](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=147#L144)

### L151 AuxPair.fockDatum

将 L131 的多项式所给无穷位 Fock 向量与 L146 的有限 datum 配合，形成 theta 核的全局数据。[Lean 源码 · Fock 数据](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=151#L149)

### L155 AuxPair.conjKernel

在小侧阿代尔点 $g$、大侧有限点 $h$，先对坐标向量取共轭，造 L151 的数据并计算 theta 值，再共轭输出。两次共轭抵消半线性，所得是向量上的复线性泛函。[Lean 源码 · 共轭核及线性性](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=156#L153)

### L160 AuxPair.θ

逐个取大侧辅助层的双陪集，在 $h$ 处计算 L155 的泛函作用于 $\Xi(h)$，相加得到小侧的 theta 下降。有限和保持线性。[Lean 源码 · 层上的类和](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=161#L158)

### L167 AuxPair.heckePolyOnForms

在两个共轭位点都避开辅助层的分裂位点，取 Hecke 算子多项式 $\sum_{i=0}^n(-X)^i q^{i(i-1)/2}T_{w,i}$。因局部球面算子保持辅助层角色空间，故可将该算子限制到 $\mathrm{FormV}$。[Lean 源码 · 球面保持性与限制](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=170#L165)

### L173 AuxPair.heckePolyOnForms_eq_smul

若 $y$ 的球面 Hecke 多项式为 $p(X)$，则在底层右正则表示中 Hecke 多项式作用给 $p(X)y$。子空间包含映射与 Hecke 作用交换，所以同一等式在限制的形式空间内成立。[Lean 源码 · 将球面等式传回子空间](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=175#L172)

### L178 AuxPair.rankDiff

记录辅助对的秩差 $t=n-r$，Lean 用自然数减法。辅助对的秩条件使 $t>0$。[Lean 源码 · 定义](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=178#L177)

### L182 AuxPair.testValue

在位点 $w$，令 $q$ 为其范数、$\nu=a.\mathrm{frobValue}(r,w)$。所用的 Hecke 测试值是 $(\nu q^{t-1})^{-1}$。[Lean 源码 · 测试值](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=182#L180)

### L186 AuxPair.Lifts

要求对每个自身与共轭位点均避开辅助层的分裂位点，形式 $y$ 是球面型，且 Hecke 多项式为

$$
\left(\prod_{j=0}^{t-1}(1-q^j\nu T)\right)
H_{z(w)}(q^t\nu T/\nu') ,
$$

其中 $\nu'$ 是大侧角色的 Frobenius 值。第一因子来自增添的 $t$ 个维数，第二因子是以核的两个角色调整过的小侧多项式。[Lean 源码 · 定义](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=188#L184)

### L199 LevelPlaces.chosenModulusSq

取只含所选位点的基本模数 $M$ 的平方，得到 $M^2$ 的模数对象。[Lean 源码 · 模数定义](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=199#L198)

### L201 map_block_eq_blockGL

对有限紧群的矩阵先作分块直和，再按同构 $\varepsilon$ 重编号。约化同态逐项作用，保持零块并逐项约化两个对角块。行列式仍为单位，所以这等于约化两块后在一般线性群中作分块直和并重编号。[Lean 源码 · 比较两边的矩阵元](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=203#L201)

### L205 levelModulus_ideal_le

$M^2Q$ 是 $M^2$ 乘一个整理想，故 $M^2Q\subseteq M^2$。[Lean 源码 · 理想乘积的包含](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=206#L205)

### L208 places_levelModulus_false

当 $c>0$，$M^c$ 的素理想支撑与 $M$ 一样。由素理想的幂和乘积判据，一个素位点包含该模数理想当且仅当它是某个所选位点。[Lean 源码 · 在所有素位点比较支撑](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=210#L208)

### L213 reduceToR₀

用 L205 的理想包含，令 $R_1=\mathcal O_E/M^2Q$ 到 $R_0=\mathcal O_E/M^2$ 的同态把一个剩余类送到相同代表的模 $M^2$ 类。[Lean 源码 · 商环同态](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=214#L212)

### L216 liftMod_mem_supportedOn

对 $R_0$ 上的可逆矩阵，有限酉群提升在模 $M^2$ 的支撑及其共轭之外取单位矩阵。由 L208，该模数的支撑正是所选的 $M$ 位点。 [有限酉群的支撑条件](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l170-gfsupportedon) · [Lean 源码 · 有限层提升的支撑](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=217#L216)

### L224 atPlace_twistPlace_eq_one

有限酉元在 $M$ 的所选位点及其共轭之外局部分量为单位矩阵。扭转位点避开所选位点及其共轭，因此在每个扭转位点的局部分量都是单位矩阵。 [Lean 源码 · 支撑不交](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=225#L224)

### L229 DividedSplitting

记录一个指标分解 $\varepsilon:N\sqcup m\simeq n$，使 $m$ 块中的嵌入 $z:r\hookrightarrow m$ 映到原来的指定指标。记录 $N$ 块里的两个嵌入，并要求正、负图形分别适合 $N$、$m$ 的秩，在相应子块秩及以上的有效列高没有列。[Lean 源码 · 分块条件](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=232#L227)

### L236 AuxPair.genIdele

取模数 $M$ 的标准有限生成 idèle，在 $M$ 的支撑取相应的局部素元，在其他位点取单位。[Lean 源码 · 定义](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=236#L234)

### L240 AuxPair.genIntAdele

L236 的每个局部分量都整，所以可将同一生成元视为整有限阿代尔 $\gamma_M$。[Lean 源码 · 整阿代尔类型](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=240#L238)

### L244 genIdele_apply_of_notMem

模数生成元在模数支撑外取 $1$。用 L208 将模数支撑改写为所选位点族，得声明。[Lean 源码 · 支撑外的生成元](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=245#L244)

### L247 reduction_levelModulus_eq_zero_iff

整有限阿代尔 $x$ 在模 $M^c$ 中为零，等价于逐位的赋值至少是该处模数重数。$\gamma_M$ 在 $M$ 处的赋值为一，其他地方为零，故这些不等式恰等价于 $x/\gamma_M^c$ 逐处整。[Lean 源码 · 比较局部赋值](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=250#L247)

### L256 DividedSplitting.genResidue

将整生成元 $\gamma_M$ 约化到 $R_0$，得 $\bar\gamma_M$。其依赖于辅助对的所选位点，公式不含分块的数据。[Lean 源码 · 约化定义](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=256#L254)

### L258 DividedSplitting.genResidue_smul_eq_iff

为 $S-\operatorname{inc}(u)$ 的各坐标选择整阿代尔代表，记矩阵为 $X$。等式 $\bar\gamma_M(S\bmod M^2)=\bar\gamma_M\operatorname{inc}(u)$ 等价于 $\gamma_M X$ 模 $M^2$ 为零。由 L247，这等价于 $X/\gamma_M$ 整，也就是 $X$ 模 $M$ 为零。用平方自由的 $M$ 的逐位约化判据，得到恰在每个所选位点 $S$ 的约化等于标准包含。[Lean 源码 · 选代表并消去一层模数](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=266#L258)

### L277 stackedDet

将常数矩阵 $\eta$ 放在变量矩阵 $X_\tau$ 的上方，按指标 $j$ 选择列。所得为方阵，取其行列式作为多项式。[Lean 源码 · 堆叠行列式](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=277#L275)

### L280 unitModulus

取整个整数环这一单位理想为模数，等同于模 $1$，无有限位点支撑。[Lean 源码 · 定义](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=280#L279)

### L289 carrierForm

取负定 $I_m^-$ 上的常数形式 $1$，提升到符号 $(2m,m)$ 的酉群。核用角色 $\upsilon^m,1$、单位模数及有限常数据，无穷位多项式为各位负 Fock 方块的行列式的 $2m$ 次幂之积。[Lean 源码 · 载体 theta 提升](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=291#L287)

### L297 carrierXi

固定目标有限点 $h$。在 $I_m$ 的最大紧层取双陪集类和，用角色 $c,1$、单位模数、常数据和常多项式 $1$ 的 theta 核求值。这给出用于求和的代数函数。[Lean 源码 · 载体类和](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=298#L295)

### L304 exists_det_fromCols

设 $Z$ 有 $N$ 列，补充列 $X$ 有 $a$ 列，共同的行数为 $a+N$。选可逆 $U=[U_1\ U_2]$，使 $U_1$ 有 $a$ 列且 $U_1^*Z=0$。这样的 $U_1$ 可从 $\ker Z^*$ 中取独立列再扩为一组基，源码用清列引理取得该基。左乘 $U^*$ 后，$[X\ Z]$ 变成分块下三角。令 $Y=U_1^*$，$\gamma$ 为 $\det(U_2^*Z)/\det(U^*)$ 乘列重排的符号，则

$$
\det([X\ Z]_e)=\gamma\det(YX)=\gamma\det((YX)^{\mathsf T}).
$$

取 $X=U_1$。两组列彼此正交，故左端模平方为 $\det(U_1^*U_1)\det(Z^*Z)$，右端为 $|\gamma|^2\det(U_1^*U_1)^2$。因 $U_1$ 的列独立，$\det(U_1^*U_1)>0$。两边除以此数，得到 $|\gamma|^2\det(YY^*)=\det(Z^*Z)$，故所要的 Gram 界成立，即使 $Z$ 秩不足也适用。 [可逆换基消列](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean#l85-isvaluationpairexists_mul_clear_cols) · [Lean 源码 · 清列、分块行列式与 Gram 比较](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=313#L304)

### L317 twoSidedSubst

对每个位点的变量矩阵代入 $X_\tau\mapsto c_\tau^{\mathsf T}X_\tau g_\tau^{\mathsf T}$。逐一指定变量的像，延为复代数同态。[Lean 源码 · 逐坐标代入](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=318#L315)

### L322 inFirstCols

将列指标拆成前 $p$ 列和补列。把前 $p$ 列的坐标仍作变量，其余坐标视为系数环中的变量，从而把原多项式写成前列变量上的多项式。[Lean 源码 · 变量与系数的拆分](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=323#L320)

### L327 stackedDetProd

对每个位点 $\tau$ 和每个给定的上方常数块 $M_{\tau k}$，构造一个 L277 的行列式，取全部行列式之积。[Lean 源码 · 定义](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=327#L325)

### L332 twoSidedSubst_stackedDetProd

在一个因子中，原上方块为 $M_{\tau k}g_\tau^{\mathsf T}$，代入后下方块为 $c_\tau^{\mathsf T}X_\tau g_\tau^{\mathsf T}$。因此堆叠方阵等于原 $[M_{\tau k};X_\tau]$ 左乘 $\operatorname{diag}(1,c_\tau^{\mathsf T})$、右乘重编号后的 $g_\tau^{\mathsf T}$。行列式提出 $\det c_\tau\det g_\tau$。对于同一位点共有 $|\iota(\tau)|$ 个因子，所以整个比例为 $\prod_\tau(\det c_\tau\det g_\tau)^{|\iota(\tau)|}$。[Lean 源码 · 逐块比较及行列式乘法](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=337#L329)

### L342 firstColsCoord

先按 L322 将 $F$ 写为前列变量上的多项式。与 Weyl 基多项式 $b_l$ 取双线性 Fock 配对，再除以钩长数。这给出仍以其余列为变量的系数多项式。[Lean 源码 · Fock 坐标](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=343#L339)

### L345 twoSidedSubst_firstColsCoord

假设对 $F'$ 的整矩阵代入，其列变换为 $\operatorname{diag}(1,g)$，且结果是 $sF$。把前列及补列拆开后，补列的两侧代入成为系数环同态 $T$，前列只作 $c^{\mathsf T}$ 的行代入。Fock 配对与系数环同态交换；转置伴随性把前列的 $c^{\mathsf T}$ 移到 Weyl 基一边成为 $c$。在该基上，$c$ 的作用用 Schur 矩阵展开。线性性和相同钩长数遂给

$$
T\!\left(\sum_{l'}S_\kappa(c)_{ll'}\,\operatorname{coord}_{l'}(F')\right)
=s\,\operatorname{coord}_{l}(F).
$$

[Fock 配对与环同态、转置代入](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean#l49-map_jet "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 比较前列坐标](/?file=src%2FNew%2FRows%2FStackedDeterminants.lean&view=source&end=353#L345)
