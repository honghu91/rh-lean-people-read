# 赋值弧与 theta 截面的整正规生成

### L21 exists_arc

由稠密性和指标集有限，$s$ 是某个 $\eta_i$ 的像点的特化。置 $O=\mathcal O_{S,s}$。将特化给出的环同态 $O\to\mathbb C$ 用 exists_factor_valuationRing 分解过支配它的赋值子环 $W$。$O$ 的极大理想有限生成。在 $W$ 中由整除全序，取一个非单位 $x$ 整除所有这些生成元的像，并把相应的商记为 $k_j\in W$。令 $A\subseteq W$ 为 $O$ 的像和这些商生成的域内子环。在 $A$ 中取包含 $(x)$ 的极小素理想 $\mathfrak p$。
 
取 $\mathbb C/A$ 的超越基 $T$，令 $B=A[T]$。扩张 $\mathfrak pB$ 仍为素理想。以 exists_le_valuationSubring 选支配 $B_{\mathfrak pB}$ 的赋值子环 $U\subseteq\mathbb C$，其极大理想缩回 $B$ 为 $\mathfrak pB$。取 $U$ 中位于该扩张理想之上的极小素理想 $\mathfrak q$，置 $V=U_{\mathfrak q}$。$O\to V$ 将极大理想送入极大理想，因为生成元的像为 $xk_j$，而 $x\in\mathfrak p$。因此 $\operatorname{Spec}V\to\operatorname{Spec}O\to S$ 的闭点映到 $s$。复合 $O\to V\hookrightarrow\mathbb C$ 是最初由 $\eta_i$ 得到的环映射，所以在 $\operatorname{Spec}\mathbb C$ 上的限制为 $\eta_i$。
 
还须把 $V$ 的值群嵌入非负实数的乘法值域。对 $z\in\mathbb C$ 令 $D_z=\{v\in V:vz\in V\}$。若素理想 $J\subset V$ 包含 $D_z$，$J$ 在 $B$ 中的缩回包含某个非零 $w\in B$。因 $z$ 在 $\operatorname{Frac}B$ 上代数，可取 $wz$ 在 $B$ 上整，故 $wz\in V$。缩回包含于 $\mathfrak pB$。限制到包含 $w$ 的任意有限变量多项式子环，其中 $\mathfrak p$ 的扩张在 $(x)$ 之上极小（对素理想缩回及忠实平坦延拓），故由主理想定理高度至多一。含非零 $w$ 的缩回在整环中高度至少一，因此等于这个扩张。让有限变量集合增大，得到 $J$ 包含 $\mathfrak pB$ 的像。由 $\mathfrak q$ 的极小性和局部化，这说明 $\sqrt{D_z}$ 包含 $\mathfrak m_V$。于是对任意赋值大于 $1$ 的 $y$，$y^{-1}\in\mathfrak m_V$，某个幂 $y^{-n}$ 落入 $D_z$，即 $v(z)\le v(y)^n$。值群满足乘法 Archimedean 条件，由 isRankLeOne_iff_mulArchimedean 得到实值表示。重标值群保持同一赋值子环，故保留刚构造的弧与两端条件。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaNormality%2FNormalGeneration.lean&view=source&end=69#L21)

### L72 isProper_pi

在结构映射为 proper 的对象构成的满子范畴中形成有限积。proper 态射可换基且可复合，并满足这里用于积比较的 separated 条件，所以忘到 $\mathrm{Over}(S)$ 保持此积。由 PreservesProduct.iso，普通相对积与该子范畴中积的像同构，故其结构映射仍 proper。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaNormality%2FNormalGeneration.lean&view=source&end=76#L72)

### L89 formSpan

$\operatorname{formSpan}_R(x,m)$ 是各 $x_i$ 在 $A$ 中的 $R$ 线性张成的第 $m$ 次子模幂，也就是所有 $m$ 次齐次式在 $x$ 处的取值子模。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaNormality%2FNormalGeneration.lean&view=source#L89)

### L91 map_homogeneousSubmodule_eq_formSpan

由 homogeneousSubmodule_one_pow，将 $m$ 次齐次子模写成一次子模的 $m$ 次幂。代入 $x$ 的代数同态保持子模幂，也将由变量 $X_i$ 张成的一次子模送到由 $x_i$ 张成的子模。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaNormality%2FNormalGeneration.lean&view=source&end=93#L91)

### L97 IsIntegralCoords

IsIntegralCoords 要求有同一个缩放因子 $s\in\mathbb C$ 使每个坐标 $p_j=w_j/s$，并有某一个 $p_c$ 的赋值为 $1$。所有 $p_j$ 已被要求属于赋值环。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaNormality%2FNormalGeneration.lean&view=source&end=98#L97)

### L100 thetaNorm_smul

theta 平移是复线性的，所以每个挠点处 $\operatorname{sizeAt}(cf)$ 等于 $v(c)\operatorname{sizeAt}(f)$。在非负实数中以常数相乘与取上确界交换，得到所求。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaNormality%2FNormalGeneration.lean&view=source&end=101#L100)

### L103 thetaNorm_zero

零函数的每个平移值都为零，故各处大小以及其上确界都为零。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaNormality%2FNormalGeneration.lean&view=source#L103)

### L105 thetaNorm_pow

由 sizeAt_pow，$f^a$ 在 $aB$ 下的逐点大小是 $f$ 的逐点大小的 $a$ 次方。非负实数的自然次幂与此上确界交换。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaNormality%2FNormalGeneration.lean&view=source&end=106#L105)

### L108 dualLattice_nsmul_le

设 $u$ 属于 $rB$ 相对于 $L_0$ 的对偶格。对任意 $\ell\in L$，$(1/r)\ell\in L_0$，且 $(rB)$ 的 Riemann 形式在 $u,(1/r)\ell$ 上的值就是 $B$ 的形式在 $u,\ell$ 上的值。前者为整数，故 $u$ 属于 $B$ 相对于 $L$ 的对偶格。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaNormality%2FNormalGeneration.lean&view=source&end=109#L108)

### L113 IsAmpleType.thetaNorm_thetaShift

对偶格中的 $u$ 由 exists_nsmul_mem_of_mem_dualLattice 是模 $L$ 的挠点。由 sizeAt_thetaShift，$U_u f$ 在 $x$ 处的大小是 $f$ 在 $x+u$ 的大小。$x\mapsto x+u$ 置换全部挠点，上确界不变。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaNormality%2FNormalGeneration.lean&view=source&end=116#L113)

### L121 HasGoodReduction.normBall

半径 $\|f\|$ 的球先限制为赋值环上的 theta 子模，再与所有挠点处的条件取交。每一条件是映射 $g\mapsto (U_x g)(0)$ 对赋值不超过 $\|f\|$ 的子模的原像。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaNormality%2FNormalGeneration.lean&view=source&end=123#L121)

### L125 HasGoodReduction.mem_normBall

由交子模的成员条件，$f$ 必须是相应 theta 函数，且各挠点处大小不超过半径。对该 theta 函数，bddAbove_of_mem_sizes 保证大小有上界，因此逐点不等式等价于其上确界不等式。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaNormality%2FNormalGeneration.lean&view=source&end=127#L125)

### L129 HasGoodReduction.thetaShift_mem_normBall

对偶格的平移保持 theta 空间（thetaShift_mem_of_dual）且保持范数（thetaNorm_thetaShift）。将两个结论代入 L125。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaNormality%2FNormalGeneration.lean&view=source&end=130#L129)

### L134 HasGoodReduction.pow

将 Appell–Humbert 数据、正性和乘子的有限阶条件按非零的 $r^j$ 放大，使用 IsAmpleType.nsmul。若原来 $N L^\vee\subseteq L$ 且 $v(N)=1$，则放大后的对偶格中每个 $u$ 都满足 $r^j u\in L^\vee$，故使用 $Nr^j$ 作见证，赋值仍为 $1$。$r>1$、$v(r)=1$ 及范数乘性沿用。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaNormality%2FNormalGeneration.lean&view=source&end=136#L134)

### L142 HasGoodReduction.exists_smul_thetaNorm_eq

$g=0$ 时取 $c=0,x=0$。否则在 $L_0$ 的 Appell–Humbert 数据上，以 $g,f$ 为单元素族、以恒为 $1$ 的权调用 exists_proportional_orbit_lattice。良约化的对偶格条件给出所需的单位整数 $N$，因为 $L_0$ 的对偶格包含于 $L$ 的对偶格。得到 $\gamma\ne0$，使在 $L_0$ 对偶平移稳定的任意赋值环子模内，$f$ 的成员关系等价于 $\gamma g$ 的成员关系。将此用于以 $f$、$\gamma g$ 为中心函数所定义的范数球。这些球由 L129 稳定，故两者范数相等。
 
再对所有 $b\in L_0^\vee$ 取 $U_b^{-1}(M)$ 的交。它包含 $f$。两次平移等于和的平移乘 Riemann 指数因子，该因子由 valuation_exp_riemannForm 为赋值环单位，所以此交稳定。于是 $\gamma g$ 属于这个交，取 $b=0$ 得 $\gamma g\in M$。取 $c=\gamma^{-1}$、$x=\gamma g$，用 L100 得所需范数等式。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaNormality%2FNormalGeneration.lean&view=source&end=154#L142)

### L160 HasGoodReduction.mem_of_mem_normBall

若 $f=0$，由球条件和非零 theta 函数范数为正，$g=0$。否则用 L142 写 $g=cx$，其中 $x\in M$ 且 $\|g\|=v(c)\|f\|$。因 $0<\|f\|$ 且 $\|g\|\le\|f\|$，有 $v(c)\le1$，故 $c$ 属于赋值环，$g\in M$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaNormality%2FNormalGeneration.lean&view=source&end=162#L160)

### L168 HasGoodReduction.normBall_pow

由 $r>1$，写 $r=a+1$。对正整数次幂归纳，用 thetaSpace.mul 和 sizeAt_mul 得左侧包含于右侧。每个乘积在每一挠点处的大小不超过各半径之积，子模乘积由这些乘积生成。
 
设 $M$ 为左侧。对右侧任一函数，用 L160，将问题化为对每个 $rB$ 关于 $L$ 的对偶向量 $b$ 证明 $U_b^{rB}(f^r)\in M$。为此再用 L160，此时采用辅助函数 $h_b=f^a U_{rb}^B f$。因为 $rb\in L^\vee$，$h_b$ 在 $L$ 上属于原来的 $r$ 次 theta 空间，平移不变性和范数乘性给出 $\|h_b\|=\|f^r\|=\|U_b^{rB}(f^r)\|$。在 $L_0$ 上，$h_b$ 与 $U_b^{rB}(f^r)$ 具有同一个扭转乘子，因为在 $B$ 下沿 $rb$ 的乘子扭转正是在 $rB$ 下沿 $b$ 的扭转。若 $c$ 属于 $rB$ 关于 $L_0$ 的对偶格，L108 使 $c\in L^\vee$。此时 $U_c^{rB}h_b=(U_c^B f)^a U_c^B(U_{rb}^B f)$ 是 $r$ 个原球元素的乘积，由 L129 属于 $M$。内外两次用 L160 即得反向包含。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaNormality%2FNormalGeneration.lean&view=source&end=182#L168)

### L190 HasGoodReduction.normBall_pow_pow

对 $j$ 归纳。$j=0$ 是球的一次幂。已知 $r^j$ 次的等式，对 $r^jB$、放大的 $L_0$ 数据和 $f^{r^j}$ 应用 L168。由幂的乘法公式及 $r^{j+1}=r^j r$，得到下一次等式。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaNormality%2FNormalGeneration.lean&view=source&end=192#L190)

### L194 HasGoodReduction.exists_eq_smul_normBall

在 L142 中取 $L_0=L$，取 $M$ 为半径 $\|f\|$ 的球。由 L125，$f\in M$，而 L129 给出其全部对偶平移也属于球。其余 theta 数据由良约化假设给出。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaNormality%2FNormalGeneration.lean&view=source&end=196#L194)

### L210 HasGoodReduction.finrank_reduction_eq

令 $M=\operatorname{im}x$，它是有限赋值环模且无扭。赋值环是 Bézout 环，所以 $M$ 平坦。有限平坦模在局部环上自由。取有限基 $(b_i)$。由于 $f$ 的范数正，$\ker x\subseteq\ker y$，故 $y$ 下降到 $M$。$\phi$ 满射，所以下降映射的像是 $k$ 子空间，且由各 $b_i$ 的像张成。若这些像有一个 $k$ 线性关系，沿 $\phi$ 提升系数，得到 $z\in M$ 且 $\|z\|<\|f\|$。用 L194 写 $z=a z_0$、$z_0\in M$，并有 $v(a)<1$，故 $z$ 的所有基系数都在极大理想 $\ker\phi$，原关系的系数全为零。因此像维数为基的基数。
 
复数域是赋值环的分式域。平坦局部化使 $(b_i)$ 在复函数空间中仍线性无关。因此 $M$ 的复线性张成同样具有此维数。另一方面它包含于 theta 空间，且由 L194 任一 theta 函数都是某个 $M$ 元素的复标量倍，所以这一张成恰为 theta 空间。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaNormality%2FNormalGeneration.lean&view=source&end=229#L210)

### L234 HasGoodReduction.thetaNorm_lt_iff_coords

写 $p_{b,j}=x_j(a_b)/s_b$，选取 $c_b$ 使 $v(p_{b,c_b})=1$。因 $x$ 满到球，任一球元素 $y$ 均满足 $v(y(a_b)/s_b)\le1$。若 $\|x_j\|<\|f\|$，由 L194 有 $x_j=a y$，其中 $y$ 在球中且 $v(a)<1$，所以所有 $v(p_{b,j})<1$。
 
反过来，假设所有 $v(p_{b,j})<1$。选 $a_b$ 代表零类，考虑满足 $v(y(a_b)/s_b)<1$ 的赋值环子模 $M$。对任一对偶向量 $u$，选 $a_d$ 代表 $a_b+u$。theta 的变换律使 $U_u x_j$ 在 $a_b$ 的缩放值等于 $p_{d,j}$ 乘以一个与 $j$ 无关的因子。把同一式用于 $j=c_d$，因 $v(p_{d,c_d})=1$ 且 $U_u x_{c_d}$ 仍在球中，该因子的赋值至多 $1$。故 $U_u x_j\in M$。若 $\|x_j\|=\|f\|$，L160 使整个球都包含于 $M$，与 $v(p_{b,c_b})=1$ 矛盾。$x_j$ 在球中，故范数严格小于半径。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaNormality%2FNormalGeneration.lean&view=source&end=248#L234)
