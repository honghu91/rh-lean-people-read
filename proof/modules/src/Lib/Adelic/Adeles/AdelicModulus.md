# 阿代尔绝对值、广义指数和矩阵换元

记 $R=\widehat{\mathcal O}_E$ 为有限整阿代尔，$q_w$ 为有限位 $w$ 的剩余域阶。$[a]$ 表示广义指数，对可逆标量等于 Haar 测度被 $x\mapsto ax$ 推前时的乘数。 [数学证明 · 伊代尔模和共轭不变性](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicAbs.lean)

有限阿代尔上的换元公式适用于任意加性 Haar 测度。全虚数域上采用的全阿代尔 Haar 测度使数域对角格共体积为一。 [数学证明 · 有理点的基本域及有限整部体积](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean)

### L17 v_uniformizer_inv_mul_le_one_iff

若 $\varpi_w$ 是局部均匀化元，则其乘法赋值是指数 $-1$ 的元素。于是 $v(\varpi_w^{-1}y)\le1$ 等价于 $v(y)\le v(\varpi_w)$。因为赋值是离散的，$v(\varpi_w)$ 是严格小于一的最大非零赋值，所以这又等价于 $v(y)<1$，也包含 $y=0$ 的情形。 [Lean 源码 · 用离散赋值的相邻指数比较](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean&view=source&end=18#L17)

### L20 norm_locField_eq_q_zpow

若 $x\ne0$，写 $m=\log v(x)\in\mathbb Z$，其中对数指乘法赋值对应的整数指数。局部绝对值用 $q_w$ 评价这个指数，所以 $|x|_w=q_w^m$。 [Lean 源码 · 展开归一局部绝对值及离散赋值的整数指数](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean&view=source&end=21#L20)

### L23 eq_norm_inv_of_uniformizer

设乘法映射 $\chi$ 在所有赋值指数为 $-1$ 的元上都取 $q_w$。对任意非零 $x$，令 $m=\log v(x)$。则 $x\varpi_w^{m+1}$ 的赋值指数为 $-1$，所以 $\chi(x)q_w^{m+1}=q_w$。消去 $q_w^{m+1}$，得到 $\chi(x)=q_w^{-m}=|x|_w^{-1}$。 [Lean 源码 · 用均匀化元的幂把任意点移到赋值指数 $-1$](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean&view=source&end=25#L23)

### L27 isValuationPair_Ohat

任取有限阿代尔 $a,b$。逐位比较 $v(a_w)$ 与 $v(b_w)$，以 $e$ 表示 $v(a_w)\le v(b_w)$ 的位点集合的幂等元。令 $c=(1-e)a+eb$，逐位选取赋值较大的分量。因此 $a_w,b_w$ 都是 $c_w$ 的整倍数。若 $c_w=0$，两个分量均为零，整系数可取零。将各位点的整系数拼成 $R$ 的元素，得到 $Ra+Rb\subseteq Rc$。反向包含由 $c\in Ra+Rb$ 得到。这正是赋值环对所需的生成元。 [Lean 源码 · 选逐位幂等元并用局部赋值判定整除](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean&view=source&end=28#L27)

### L30 有限整阿代尔的共轭稳定性

CM 共轭将 $w$ 的整数环送到共轭位的整数环，因此保留每个有限位都整的条件。由此得到 $R$ 的共轭稳定结构。 [Lean 源码 · 从逐位整性获得共轭稳定实例](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean&view=source#L30)

### L34 finIdeleAbs

将有限伊代尔在所有无穷位补上一，再取全伊代尔的模。因为无穷位因子全部为一，这就是有限位绝对值的乘积。 [Lean 源码 · 有限伊代尔嵌入后取模](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean&view=source&end=34#L32)

### L38 finIdeleAbs_principalIdele

主有限伊代尔在各有限位取同一个数域元素的局部像。将有限位按对应素理想重编，有限局部归一绝对值之积等于绝对域范数的倒数，故 $|x_f|_f=|\operatorname{Nm}_{E/\mathbb Q}(x)|^{-1}$。 [Lean 源码 · 重编有限位并应用有限部分的范数公式](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean&view=source&end=40#L36)

### L42 finIdeleAbs_locIdele

只在 $w$ 分量取 $x$、其余有限位取一的伊代尔，有限绝对值中只有 $w$ 的因子可能不同于一。因此其模为 $|x|_w$。 [Lean 源码 · 将有限乘积化为唯一可能非单位的分量](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean&view=source&end=43#L42)

### L48 genIndex_eq_inv_finIdeleAbs

若有限伊代尔在每个位都是单位，它把 $R$ 双射到自身，故其广义指数为一，有限绝对值也为一。对只在 $w$ 的赋值指数为 $-1$ 的局部伊代尔 $a$，$aR$ 是在 $w$ 处落在极大理想、其余处仍任意整的子格。因此 $R/aR$ 是 $w$ 的剩余域，$[a]=q_w$。对这个局部的广义指数乘法映射用均匀化元引理，得到对所有局部伊代尔都有 $[a]=|a|_f^{-1}$。 [引用引理 · 整标量的广义指数是商环基数](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean#l85-genindex_eq_card) · [Lean 源码 · 用约化映射识别局部均匀化元的商](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean&view=source&end=59#L53)

两乘法映射相等的子群包含全单位有限伊代尔这个开子群，因此闭。它又包含各单个位点的局部伊代尔。由局部分量生成有限伊代尔的闭子群判据，相等在全群成立。也可将任一伊代尔的有限多个非单位分量逐一提出，余下的便是全单位情形。 [引用引理 · 从所有单个位点的因子推出整个有限伊代尔](/proof/notes?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean#l84-mem_of_locidele_mem) · [Lean 源码 · 把局部指数等式推到全体有限伊代尔](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean&view=source&end=52#L45)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean&view=source&end=59#L48)

### L61 genIndex_eq_inv_norm

在单个局部域中，任一赋值指数为 $-1$ 的元素生成整数环的极大理想，所以它的广义指数是剩余域阶 $q_w$。由均匀化元引理，在全体非零局部元上都得到 $[x]=|x|_w^{-1}$。 [Lean 源码 · 先算极大理想的商，再比较任意赋值](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean&view=source&end=64#L61)

### L66 map_mulVec_haar_finAdele

设 $A$ 为可逆有限阿代尔矩阵。赋值环对上的 Haar 行列式公式说明，向量空间中乘 $A$ 的推前因子是其行列式的广义指数 $[\det A]$。用上一结果换成有限绝对值得

$$
(x\mapsto Ax)_*\mu=|\det A|_f^{-1}\mu .
$$

[引用引理 · 赋值环对上的矩阵 Haar 模等于行列式的模](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean#l98-distribhaarchar_gl_eq_det) · [Lean 源码 · 由行列式的广义指数得到推前系数](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean&view=source&end=69#L66)

### L73 volume_map_mulVec_adele

用保加法群结构的坐标重排，将阿代尔向量空间拆成复无穷位向量与有限阿代尔向量的乘积。矩阵作用分别在两边进行。每个复位的复矩阵 $A_v$ 在实坐标中的行列式是 $|\det A_v|^2$，故无穷部分的 Haar 推前因子为 $\prod_v|\det A_v|^{-2}$。有限部分由上一条得到 $|\det A_f|_f^{-1}$。在乘积上相乘，再沿坐标重排搬回原空间，正好得到

$$
(x\mapsto Ax)_*\operatorname{vol}=|\det A|_{\mathbb A}^{-1}\operatorname{vol}.
$$

[Lean 源码 · 拆开无穷与有限坐标，将两边行列式因子相乘](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean&view=source&end=83#L71)

### L85 det_star

转置不改变行列式，逐项共轭与行列式的多项式公式相容。因此 $\det(A^*)=\overline{\det A}$，同一式也保持单位群中的行列式。 [Lean 源码 · 将共轭转置移过行列式](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean&view=source#L85)

### L90 volume_map_mul_mul_adele

若 $b$ 是一阶可逆矩阵，则在列向量的每一行上，右乘 $b$ 都乘同一标量 $\det b$。所以 $x\mapsto Axb$ 相当于由矩阵 $(\det b)A$ 作左乘，后者行列式是 $(\det b)^n\det A$。应用阿代尔矩阵的换元公式，得到推前因子 $|(\det b)^n\det A|_{\mathbb A}^{-1}$。 [Lean 源码 · 将两侧乘法写成向量乘法并计算 Kronecker 行列式](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean&view=source&end=94#L87)
