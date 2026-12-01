# Hecke 测试向量、特征系统转移与 PEL 数据

### L32 IsTestVector

给定非零 $v$，指定不同的分裂位置 $w_0,w_1$。在 $w_0$，级的局部限制包含于 $J$，而 $J$ 包含于极大紧群。$v$ 在 $J$ 下按满足 IsCuspidalType 的特征 $\chi$ 变换。在 $w_1$，级的局部限制包含于 pro-Iwahori，而 $v$ 被整个极大紧群固定。级整数在 $w_1$ 处可除，在 $w_0,w_1$ 的共轭位置处均不可除。 [Lean 源码](/?file=src%2FLib%2FShimura%2FTransfer%2FPELDataExistence.lean&view=source&end=40#L32)

### L45 exists_local_hecke_element

取 $U=J\cap L\cap tLt^{-1}$，其中 $L$ 为原级在 $w$ 的逆像。$L\cap tLt^{-1}$ 开，故它与极大紧群之交具有有限指数，进而 $U$ 在 $J$ 中也有有限指数。选 $J/U$ 的代表，以 $\bigl([J:U]\chi(j)\bigr)^{-1}$ 为权对 $jzt$ 的群代数元求和。中心和整矩阵条件使支撑落在 GUPlus。$U$ 上 $\chi=1$，级固定性使换代表不改变作用。级空间平均的引理给出 $J$ 下的 $\chi$ 特征条件，再用局部到全局的 mem_heckeAlgebra 得到 Hecke 元素。若 $T(jt\cdot x)=\chi(j)y$，借中心性约去 $z$，逐项消去 $\chi(j)$，每个代表贡献 $y/[J:U]$，总和为 $y$。 [有限平均的级空间性质](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean#l95-heckefun_mem_levelspace) · [Lean 源码](/?file=src%2FLib%2FShimura%2FTransfer%2FPELDataExistence.lean&view=source&end=64#L45)

### L69 exists_test_function

对 $w_1$ 的光滑向量，Iwahori 引理给出赋值严格递增的对角元及对应的单射 Hecke 算子。选非零整数 $N$ 清去其有限阿代尔分母。L45 在 $w_0$ 给出按 $\chi$ 投影且固定 $\varphi$ 的 $b_0$，在 $w_1$ 给出该对角元经中心归一化后的 $b_1$。因 $w_0,w_1$ 的分量条件与 $c$ 的支撑，$b_1$ 和 $b_0c$ 交换。令 $b=b_1b_0$。由 $c\varphi=\varphi$ 和 $b_0\varphi=\varphi$，各幂对 $\varphi$ 的作用化为 $b_1$ 的迭代。用 L45 的作用公式与 Iwahori 平均识别归一化的单射算子。故每一幂始终非零并留在相应固定空间中。 [Iwahori Hecke 算子的单射性](/proof/notes?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean#l85-exists_iwahoriheckehom_injective)

$b c$ 的支撑在 $w_1$ 的对偶分量可写成 pro-Iwahori 元、赋值严格递增的对角元、pro-Iwahori 元的乘积。乘积归纳时，幺幂共轭引理吸收中间的 Iwahori 因子。两个对角元相乘后赋值仍严格递增，故每个正幂的非零陪集项都有这个分解。对偶分量由局部对角化引理共轭到赋值两两不同的对角元，故特征多项式可分。基变换、转置和共轭的特征多项式恒等式把结论传回原矩阵，给出正则性。最后交换 $b_1$ 和 $b_0c$，将正幂写成 $b_0$ 左乘另一 Hecke 元，因而在级固定向量上有指定的 $\chi$ 特征。 [吸收 Iwahori 因子的幺幂共轭](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l320-exists_unipotent_conj_mem_proiwahori) · [局部扭共轭对角化](/proof/notes?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriConjugation.lean#l42-exists_twisted_conj_diag) · [Lean 源码](/?file=src%2FLib%2FShimura%2FTransfer%2FPELDataExistence.lean&view=source&end=114#L69)

### L125 exists_occursInWeight

二次子域有两个复嵌入。按 $\sigma$ 在其上的限制是否为 $s_0$，在矩阵表示的 $\sigma$ 分量用直接嵌入，或用共轭嵌入后的逆转置。再乘各嵌入的行列式逆幂，得到 $\xi$。取 $m$ 足够大，使各经反序和移位的整数权加 $m$ 后都非负，记为 $l_{\sigma,j}$；令 $\mu=a[ E^+:\mathbb Q]m$。在 entryConj 上代入定义，行列式因子抵消，恢复给定权重表示。对二次域标量用 schur_smul，得中心的两个指数 $A$，其中 $A(s_0)=\mu$。将原跳跃展开，一个跳跃 $z$ 满足 $z+\mu=d$，其中 $d$ 是 $l_{\sigma,j}$ 加公共的非负移位，故该权非负。

对可分特征多项式，以每个嵌入的编号根写出 Weyl 迹公式。所需 Vandermonde 行列式非零；反序、逆元和行列式幂的变换将 $\operatorname{tr}\xi(y^{-1})$ 写成各嵌入根的对称多项式 $q_\sigma$ 的乘积求值。对限制为 $s_0$ 的嵌入用权 $l_\sigma$ 的 genericSchur，另一些位置用相应的行列式幂。取 $N$ 为这些 $q_\sigma$ 的总次数之和。

为验证 OccursInWeight，固定任意在特征系统处取值 $1$ 的词组合 $c$。安全位置与支撑条件使每个词的算子在 $w_1$ 的对偶分量平凡。各词在 $\varphi$ 上按特征值作用，故 $c\varphi=\varphi$。L69 取 $b$，使 $(bc)$ 的所有幂在 $\varphi$ 上非零，正幂正则并给指定尖型。若任意 Hecke 元右乘 $c$ 后均为 IsNullHecke，则这些正幂也满足。由定号形式的迹公式将正幂的迹写成离散标记和，再用标记计数恒等式改写为签名 $(1,a-1)$ 的标记和。对每个标记根，用局部 Lagrange 基函数乘其他根上的 $q_\sigma$ 并取 $d$ 次系数。对标记求和时出现指数 $d-l_{\sigma,j}+l_{\sigma,i}$，所以除以 $l_{\sigma,i}=l_{\sigma,j}$ 的非零重数，恰好得到迹权。另一方面，IsNullHecke 令每个 $\alpha$ 的局部系数和为零。嵌入函数的代数独立性把这些等式推广到以 $q_\sigma$ 加权的和，因为 $N+1$ 超过所有所需次数。于是所有正幂的迹为零。由特征零的迹恒等式，算子的特征多项式是变量的纯幂，故算子幂零，与其幂在 $\varphi$ 上始终非零矛盾。这就证明特征系统出现在所给权中。 [定号形式的迹公式](/proof/notes?file=src%2FLib%2FShimura%2FTraceFormula%2FDefiniteTrace.lean#l33-trace_definiteforms) · [标记计数的恒等式](/proof/notes?file=src%2FLib%2FShimura%2FTraceFormula%2FMarkedEqDefinite.lean#l41-sum_countterm_marked_eq_definite) · [Lagrange 加权求和](/proof/notes?file=src%2FLib%2FGeneral%2FCombinatorics%2FAverage.lean#l16-sum_lagrange_smul_rootcoeffeval) · [推广到对称多项式权的消去](/proof/notes?file=src%2FLib%2FGeneral%2FCombinatorics%2FAverage.lean#l46-map_prod_rootcoeffeval_eq_zero) · [Lean 源码](/?file=src%2FLib%2FShimura%2FTransfer%2FPELDataExistence.lean&view=source&end=218#L125)

### L228 exists_lagrangian

用极大链定理将 $S$ 扩张为极大两两正交集合 $M$。交错性和差的乘法律使正交对称。若 $x$ 对所有 $y\in M$ 正交，就可把 $x$ 加入而保持条件，极大性给 $x\in M$；反向由两两正交性。故 $M$ 等于自己的消去子，包含零且在取差下封闭，由此给出拉格朗日子群。 [Lean 源码](/?file=src%2FLib%2FShimura%2FTransfer%2FPELDataExistence.lean&view=source&end=233#L228)

### L240 exists_pel

令 $\beta$ 为 $c_0(d)$ 在整数环中的像，故 $\bar\beta=1-\beta$。在 $v_0$ 选 $\sigma$，其他位置在代表及其共轭间选择，使其在二次子域上的限制与 $\sigma$ 相反。对给定的代数整数 $c$，取整数基 $b_i$ 和列表 $v=(c,b_i)_i$。令 $d_0=\sum_{x\in v}(1-\bar x x)=\sum_i n_i b_i$，其中按列表位置求和。$d_0$ 共轭不变，故 $\sum_i n_i\bar b_i=d_0$。在 $v$ 后加入各 $b_i+n_i$；展开平方，所得范数和为 $2|v|-\bar c c+\sum_i n_i^2$。再加入 $1+\sum_i n_i^2$ 个零后，该范数和等于列表长度减 $\bar c c$。加任意个 $1$ 保持该关系，且列表已含整数基。取列表长度为 $r-3$ 就给出所需填充。因此 $1$ 和 $\beta$ 有共同的填充阈值。取超过该阈值和 $B$ 中范数上界的阶乘 $s$，令 $R=s+1$。

在最大实子域用分式理想的二生成元关系将 $1$ 写成线性组合。结合 StablyUnram 给出的平方为负一的纯虚整数和阿代尔基本域近似，构造 $\xi$。用整数 $z$ 的反对称部分 $z-\bar z$ 调整纯虚起点；基本域给统一的逼近误差，故可将各指定嵌入的虚部移到正侧。不同理想与迹对偶的关系给全部整有限阿代尔上的 $\psi_f(u\xi)=1$，并给 $sc-1=m\xi$，其中 $m$ 属于绝对不同理想。用 $R^2\xi$ 定义交错 Fourier 配对。$R$ 倍落入整格的向量组成各向同性集，由 L228 扩为自消去子。自消去子包含整格，故可降到扭模。令 $T$ 为对整格正交的扭类。将正交等式用于单坐标的整向量，再用 $sc-1=m\xi$ 和迹对偶，知 $(sc-1)R^2$ 杀掉 $T$。这个杀死元非零，因为 $s>1$ 时 $1/s$ 不是代数整数。由阿代尔挠群计数公式，被非零整数环元素杀死的扭类只有有限多个，所以 $T$ 有限。若素数 $p$ 整除 $s$，则该杀死元模 $p\mathcal O_E$ 等于 $-1$，故 $T$ 中被 $p$ 杀掉的元素只能为零。由 Cauchy 定理，$p$ 不能整除 $|T|$。故 $|T|$ 与阶乘 $s$ 互素。因 $2\mid s$，$|T|$ 为奇数。 [纯虚整数的存在](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean#l235-stablyunramexists_i_c%E2%82%80) · [阿代尔基本域](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean#l104-exists_hasfunddomain_toadele) · [各向同性集扩为拉格朗日](/proof/notes?file=src%2FLib%2FShimura%2FTransfer%2FPELDataExistence.lean#l228-exists_lagrangian) · [阿代尔挠类的计数](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FThetaCoords.lean#l35-card_torsionbyset_adelictorsion)

取切出次数判据给出的 $i$，令 $N=R^{i+1}|T|$。阶乘的选择使 $N$ 在 $B$ 中各处为单位。若非零级整数 $\mathfrak N$ 可被 $N$ 整除，则对 $j\le i$，任一经 $R^j$ 倍落入 $T$ 的扭类都被 $\mathfrak N$ 杀掉。连同虚部正性、两种填充和拉格朗日条件，得到 PEL 数据。对安全位 $w$，级条件保证 $R,|T|$ 是局部单位。由二次子域分裂且素于判别式，取剩余素数 $p$、整数 $b$ 及另一个上方位置，使 $\beta-b$ 在两个位置中，且与其共轭互素。若级理想与 $w(p,\bar\beta-b)$ 有共同素因子，它或者是 $w$，或者位于二次子域的共轭位置，均违背 IsSafe。这给出 IsGoodAt 的条件。 [切出次数判据](/proof/notes?file=src%2FLib%2FShimura%2FThetaModuli%2FCutOutIdeals.lean#l30-eventually_iscutdegree) · [Lean 源码](/?file=src%2FLib%2FShimura%2FTransfer%2FPELDataExistence.lean&view=source&end=321#L240)
