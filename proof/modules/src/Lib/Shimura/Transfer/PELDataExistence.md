# Hecke 测试向量、特征系统转移与 PEL 数据

### L32 IsTestVector

给定非零 $v$，指定两个不同的分裂位置及各自的级条件。在 $w_0$，级的限制包含于紧群 $J$，且 $v$ 按满足 IsCuspidalType 的特征 $\chi$ 变换。在 $w_1$，级的限制包含于 pro-Iwahori，且 $v$ 被整个极大紧群固定。其余局部条件记录级整数在两共轭位置及 $w_1$ 的可除性。 [Lean 源码](/?file=src%2FLib%2FShimura%2FTransfer%2FPELDataExistence.lean&view=source&end=40#L32)

### L45 exists_local_hecke_element

取 $U=J\cap L\cap tLt^{-1}$，其中 $L$ 是原级在 $w$ 的逆像。$U$ 开且 $J$ 包含于紧群，故其指数有限。在 $J/U$ 上选代表，以 $\bigl([J:U]\chi(j)\bigr)^{-1}$ 为权，对 $jzt$ 的群代数元求和。它支撑在所给集合内，且各代表的中心及整矩阵条件使支撑落在 GUPlus。$U$ 上 $\chi=1$，换代表不改变在固定向量上的作用；heckeFun_mem_levelSpace 给 $J$ 下的 $\chi$ 特征条件，局部到全局的 mem_heckeAlgebra 给 Hecke 元素。若 $T(jt\cdot x)=\chi(j)y$，先用中心性约去 $z$，再逐项消去 $\chi(j)$，每个代表贡献 $y/[J:U]$，总和为 $y$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FTransfer%2FPELDataExistence.lean&view=source&end=64#L45)

### L69 exists_test_function

在 $w_1$ 的光滑向量上取 exists_iwahoriHeckeHom_injective 给出的严格递增对角赋值及单射 Hecke 算子，选非零整数 $N$ 清其有限阿代尔分母。L45 在 $w_0$ 给按 $\chi$ 投影并固定 $\varphi$ 的 $b_0$，在 $w_1$ 给上述对角元与中心归一化对应的 $b_1$。$w_0$ 与 $w_1$ 的分量条件及 $c$ 的支撑使 $b_1$ 与 $b_0c$ 交换。令 $b=b_1b_0$。由初始固定性、$c\varphi=\varphi$ 和 $b_0\varphi=\varphi$，归纳时每一幂对 $\varphi$ 的作用可写成 $b_1$ 的迭代。用 L45 的恒等式与 Iwahori 平均识别归一后的单射算子，故各幂的值保持非零，并留在相应固定空间。

$b c$ 的支撑在 $w_1$ 的对偶分量具有 pro-Iwahori、严格递增赋值对角元、pro-Iwahori 的分解。单幂成立，乘积步骤用 exists_unipotent_conj_mem_proIwahori 吸收中间 Iwahori 因子，新的对角赋值仍严格递增。故任一正幂的非零陪集贡献都具有该分解。由 exists_twisted_conj_diag，它在局部共轭到对角元，其特征根赋值两两不同，所以特征多项式可分；基变换、转置和共轭的特征多项式公式把结论传回原矩阵。这给正则性。最后交换 $b_1$ 与 $b_0c$，将正幂写成 $b_0$ 作用在另一个级固定向量上，得到所需 $\chi$ 特征性质。 [Lean 源码](/?file=src%2FLib%2FShimura%2FTransfer%2FPELDataExistence.lean&view=source&end=114#L69)

### L125 exists_occursInWeight

二次子域有两个复嵌入。按 $\sigma$ 在其上的限制是否为 $s_0$，在矩阵表示的 $\sigma$ 分量用直接嵌入，或用共轭嵌入后的逆转置。再乘各嵌入的行列式逆幂，得到 $\xi$。取 $m$ 足够大，使各经反序和移位的整数权加 $m$ 后都非负，记为 $l_{\sigma,j}$；令 $\mu=a[ E^+:\mathbb Q]m$。在 entryConj 上代入定义，行列式因子抵消，恢复给定权重表示。对二次域标量用 schur_smul，得中心的两个指数 $A$，其中 $A(s_0)=\mu$。将原跳跃展开，一个跳跃 $z$ 满足 $z+\mu=d$，其中 $d$ 是 $l_{\sigma,j}$ 加公共的非负移位，故该权非负。

对可分特征多项式，以每个嵌入的编号根写出 Weyl 迹公式。所需 Vandermonde 行列式非零；反序、逆元和行列式幂的变换将 $\operatorname{tr}\xi(y^{-1})$ 写成各嵌入根的对称多项式 $q_\sigma$ 的乘积求值。对限制为 $s_0$ 的嵌入用权 $l_\sigma$ 的 genericSchur，另一些位置用相应的行列式幂。取 $N$ 为这些 $q_\sigma$ 的总次数之和。

为验证 OccursInWeight，固定在特征系统处取值 $1$ 的任意词组合 $c$。由安全位置和局部支撑，每个词的算子在 $w_1$ 的对偶分量平凡；作用在 $\varphi$ 上给相应特征值，所以 $c\varphi=\varphi$。L69 取 $b$ 使 $(bc)$ 的所有幂在 $\varphi$ 上非零，正幂正则并给指定尖型。若所有 Hecke 元乘 $c$ 后均满足 IsNullHecke，则特别适用于这些正幂。用 trace_definiteForms 将正幂的迹写成离散标记和，再以 sum_countTerm_marked_eq_definite 将它改写成签名为 $(1,a-1)$ 的标记和。对每个标记根，取局部 Lagrange 基函数乘其他根上的 $q_\sigma$，并取 $d$ 次系数；用 sum_lagrange_smul_rootCoeffEval 求和时出现指数 $d-l_{\sigma,j}+l_{\sigma,i}$，所以除去 $l_{\sigma,i}=l_{\sigma,j}$ 的非零重数，正好给上述迹权。另一方面，IsNullHecke 使每个 $\alpha$ 的局部系数和为零。代数独立的嵌入函数及 map_prod_rootCoeffEval_eq_zero 将这些等式推广到以 $q_\sigma$ 加权的和，因 $N+1$ 足以覆盖各总次数。这迫使所有正幂的迹为零，进而特征多项式是纯幂、算子幂零，与其幂在 $\varphi$ 上始终非零矛盾。故该权中出现给定特征系统。 [Lean 源码](/?file=src%2FLib%2FShimura%2FTransfer%2FPELDataExistence.lean&view=source&end=218#L125)

### L228 exists_lagrangian

用极大链定理将 $S$ 扩张为极大两两正交集合 $M$。交错性和差的乘法律使正交对称。若 $x$ 对所有 $y\in M$ 正交，就可把 $x$ 加入而保持条件，极大性给 $x\in M$；反向由两两正交性。故 $M$ 等于自己的消去子，包含零且在取差下封闭，由此给出拉格朗日子群。 [Lean 源码](/?file=src%2FLib%2FShimura%2FTransfer%2FPELDataExistence.lean&view=source&end=233#L228)

### L240 exists_pel

令 $\beta$ 为 $c_0(d)$ 在整数环中的像，故 $\bar\beta=1-\beta$。在 $v_0$ 选 $\sigma$，其他位置在代表及其共轭间选择，使其在二次子域上的限制与 $\sigma$ 相反。对任一整数 $c$，从含 $c$ 与整数基的列表开始，将各范数和与所需标量的差用整数基展开。源码把校正项和它的共轭合并为若干 $\bar a a$，并添加 $1$ 与 $0$ 的项，既保持张成整个整数环，又可达到一切充分大的长度。这给 $1$ 和 $\beta$ 的共同填充阈值。取超过该阈值及 $B$ 中范数上界的阶乘 $s$，令 $R=s+1$。

在最大实子域用分式理想的二生成元关系解 $1$ 的线性组合，再将 StablyUnram 给的纯虚方向与阿代尔基本域近似结合，构造 $\xi$。具体用整数 $z$ 的反对称部分 $z-\bar z$ 调整纯虚起点，在各指定嵌入将虚部移到正侧。不同理想与迹对偶的关系给全部整有限阿代尔上的 $\psi_f(u\xi)=1$，并得 $sc-1=m\xi$，其中 $m$ 属于绝对不同理想。用 $R^2\xi$ 定义交错 Fourier 配对。$R$ 倍落整格的向量组成各向同性集合，由 L228 扩为自消去子；它包含整格，因而可降到扭模。令 $T$ 是对整格正交的扭类。以单坐标整向量测试正交，并用 $sc-1=m\xi$ 及迹对偶，知 $T$ 被 $(sc-1)R^2$ 杀死。故若素数同时整除 $s$ 与 $|T|$，它应在上述杀死元的某上方素理想内，但后者模该素理想等于 $-1$，矛盾。于是 $|T|$ 与 $s$ 互素，且为奇数。

取切出次数定理给的 $i$，令 $N=R^{i+1}|T|$。阶乘的选取使 $N$ 在 $B$ 中各位置均为单位。若非零级整数 $\mathfrak N$ 被 $N$ 整除，则对 $j\le i$，$R^j$ 倍进 $T$ 的类由 $\mathfrak N$ 杀死。连同正虚部、两种填充及拉格朗日条件，这组数据给 PEL。最后对安全位 $w$，由级条件知 $R,|T|$ 都是局部单位。由二次子域分裂且素于判别式取 $p,b$ 和另一个上方位置，使 $\beta-b$ 在两个位置中并与共轭互素。若级理想与 $w(p,\bar\beta-b)$ 有共同素因子，它或者是 $w$，或者位于二次子域的共轭位置，均违反 IsSafe。由此给 IsGoodAt 的全部条件。 [Lean 源码](/?file=src%2FLib%2FShimura%2FTransfer%2FPELDataExistence.lean&view=source&end=321#L240)
