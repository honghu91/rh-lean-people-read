# theta 函数的赋值范数与正交性

### L17 torsionPoints

把 $V/L$ 的挠子模沿商映射拉回。由商映射与整数倍相容，拉回的成员条件是存在非零自然数 $n$ 使 $nx\in L$。因此可用此条件作为子模的底集。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=18#L17)

### L22 IsAmpleType

IsAmpleType 同时要求 Appell–Humbert 数据、Riemann 形式正性，以及某个非零自然数 $n$ 使 $\chi(\ell)^n=1$ 对每个 $\ell\in L$ 成立。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=23#L22)

### L29 LatticeForm.sizeAt

在挠点 $x$ 处，先施行扭 theta 平移 $U_x$，再在零点取值并施行赋值 $v$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source#L29)

### L33 LatticeForm.thetaNorm

$\|f\|$ 定义为 $f$ 在全部模 $L$ 挠点处的大小在非负实数中的条件上确界。全秩格情形下，该值域的有界性见 L128。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source#L33)

### L37 LatticeForm.sizes

构造次数 $B$ 的大小函数时，选取满足 IsAmpleType 的乘子 $\chi$ 及其 theta 空间中的 $f$，取 $x\mapsto \operatorname{sizeAt}_B(f,x)$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=38#L37)

### L42 HasMultiplicativeNorm

HasMultiplicativeNorm 要求对任意次数 $B,C$ 及相应的两个大小函数，逐点乘积的上确界等于两个上确界的乘积。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=43#L42)

### L47 HasGoodReduction

在 IsAmpleType 之外，良约化还要求存在 $N$ 满足 $v(N)=1$ 且 $NL^\vee\subseteq L$，所给 $r$ 满足 $r>1$、$v(r)=1$，以及范数乘性。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=51#L47)

### L55 LatticeForm.HasShiftBound

位移 $w$ 的界为 $C$ 意味着所有次数 $B$ 的大小函数 $\phi$、所有挠点 $y$ 都满足 $\phi(y)^2\le C\sup_x\phi(x)\phi(x+w)$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source#L55)

### L61 sizeAt_mul

次数相加的 theta 平移在逐点乘积上分别作用到两因子。取零点值和乘法赋值，得到逐点大小相乘。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=62#L61)

### L64 sizeAt_pow

自然数倍次数下，平移 $f^n$ 得到平移 $f$ 后的 $n$ 次幂。取值并用 $v$ 保持幂，得到大小函数的 $n$ 次幂。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source#L64)

### L66 valuation_eq_one_of_pow_eq_one

取赋值得 $v(\zeta)^n=1$。在非负实数中 $n\ne0$ 蕴含该等式的底数为 $1$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=67#L66)

### L69 IsAppellHumbert.valuation_exp_riemannForm

给两个挠点选使其落入格点的非零整数倍。exp_riemannForm_pow_eq_one 给出该 Riemann 指数因子的一个非零次幂为 $1$，再用 L66。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=72#L69)

### L74 IsAppellHumbert.sizeAt_thetaShift

两次平移等于沿 $x+w$ 的平移乘一个 Riemann 指数因子。由 L69，该因子赋值为 $1$，故取零点值和赋值后只剩在 $x+w$ 的大小。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=76#L74)

### L78 factorsThrough_mkQ_of_mem_sizes

若 $x,y$ 模 $L$ 同类，则 $y-x\in L$。由 L74，将 $y$ 处大小写为先沿 $y-x$ 平移后在 $x$ 取大小。格点平移在 theta 空间中仅乘上相应的乘子或其逆，乘子有限阶，故由 L66 赋值为 $1$。两处大小相等。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=81#L78)

### L83 mul_shift_mem_sizes

以 $f,g$ 表示 $\phi,\psi$。先沿 $w$ 平移 $g$，其大小变成 $x\mapsto\psi(x+w)$。乘上 $f$ 后次数为 $B+B'$，正性由两形式相加得到。若两个原乘子的阶分别被非零 $n,m$ 杀掉，而 $rw\in L$、$r\ne0$，则 $nmr$ 同时消去两个原乘子和 $w$ 引起的 Riemann 指数扭转（exp_riemannForm_pow_eq_one）。因此乘积仍带 IsAmpleType 数据，L61 给出指定的大小函数。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=88#L83)

### L92 finite_range_nsmul_torsion

满足 $nx\in L$ 的挠点的商类落入 $n^{-1}L$ 在 $V/L$ 的像。这个像是有限生成格 $L$ 经缩放、再取商所得的像，且被非零 $n$ 杀掉，故由 finite_of_fg_torsion 为有限群。$p$ 只依赖商类，所以所述值域有限。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=96#L92)

### L99 isCocompact_of_isFullRankLattice

取实格基。每个 $x$ 减去其格基坐标的整数部分对应的格向量后，剩余各坐标落在基本平行体中。norm_fract_le 用格基向量的范数和统一界住此余量，所以一个紧闭球连同格平移覆盖 $V$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=101#L99)

### L105 eq_zero_of_small_mesh

取 L99 给出的紧集 $K$，使每个点与 $K$ 中某点只差一个格向量。若 $f(z)\ne0$，由连续性与 $K$ 的紧性，所有充分接近零的线性映射 $d$ 都令 $f(z-d(k))\ne0$ 对全体 $k\in K$ 成立。取满足题设的这类 $d$，以及其左逆 $c$。选 $k\in K$ 使 $c(z)-k\in L$，则 $c(z-d(k))=c(z)-k\in L$，从而 $f(z-d(k))=0$，矛盾。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=108#L105)

### L112 eq_zero_of_torsionPoints

对 $n>0$ 取 $d=n^{-1}\mathrm{id}$ 及左逆 $c=n\,\mathrm{id}$。$d$ 随 $n$ 增大趋于零。$c(y)\in L$ 即说明 $y$ 是题设的挠点，故 $f(y)=0$。将可微性给出的连续性和这些映射代入 L105。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=115#L112)

### L118 LatticeForm.HasShiftBound.of_doubling

设 $m$ 为所有共同可用常数 $D$ 的下确界。逐个固定大小函数和点取下确界，因非负实数常数乘法与此非空下确界交换，$m$ 自身也可用。对每个原大小函数 $\phi$，L83 使 $\phi^2$ 成为二倍次数的大小函数。假设应用于 $D=m$，给出 $\phi(y)^4\le mC(\sup_x\phi(x)\phi(x+w))^2$。开方表明 $\sqrt{mC}$ 也是可用常数，故 $m\le\sqrt{mC}$。若 $m=0$，则 $m\le C$。否则平方并消去 $m$ 同样得 $m\le C$。增大常数到 $C$ 即得结论。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=124#L118)

### L128 bddAbove_of_mem_sizes

令 $\phi$ 由 $g$ 给出。若 $g=0$，直接有界。否则取非零 $n$ 消去乘子，考虑 $F(z)=g(2z)^n$。由 theta 变换律，它与 $g^{4n}$ 有同样的 $4nB$ 数据。沿 $\ell$ 平移 $z$ 时对 $g$ 使用 $2\ell$，Riemann 指数放大四倍，乘子被 $n$ 消去。$F$ 非零。由 thetaSpace_le_of_thetaShift_mem，把 $g^{4n}$ 展开为 $4nB$ 对偶格平移 $U_tF$ 的有限复线性组合，系数记为 $c_i$。该对偶格有某个非零整数 $N$ 使每个 $Nt$ 都落入 $L$。
 
对任一挠点 $x$，取非零 $m$ 使 $mx\in L$。在被 $Nm$ 杀掉的模 $L$ 挠点中，$\phi$ 只取有限多个值（L78、L92），记其上确界为 $M$。这些点在 $z\mapsto 2(z+t)$ 下仍留在其中。由平移公式与 $F$ 的定义，$U_tF$ 在 $z$ 的大小是 $\phi(2(z+t))^n$。对上述有限展开使用赋值的超度量不等式及 L64，逐点得到 $\phi(z)^{4n}\le(\sup_i v(c_i))M^n$。取上确界得 $M^{4n}\le(\sup_i v(c_i))M^n$。若 $M>1$，用 $n+1\le4n$ 并消去 $M^n$ 得 $M\le \sup_i v(c_i)$。若 $M\le1$ 则已有界。因此 $\max(1,\sup_i v(c_i))$ 对所有 $x$ 有效。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=147#L128)

### L149 size_le_iSup

L128 保证值域有上界，所以每个 $\phi(x)$ 都不超过该值域的上确界。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source#L149)

### L153 mul_le_iSup_of_hasShiftBound

令 $d=y-x-w$，$S_k=\sup_z\phi(z)\psi(z+w+kd)$。假设次数 $B+B'$ 对位移 $d$ 有常数 $1$ 的界。若要证的不等式失败，则在 $x$ 处取值得 $S_0<\phi(x)\psi(y)\le S_1$。记 $F_k(z)=\phi(z)\psi(z+w+kd)$。L83 说明 $F_{k+1}$ 是次数 $B+B'$ 的大小函数，故可用位移 $d$ 的界。右边逐点有 $F_{k+1}(z)F_{k+1}(z+d)=F_{k+2}(z)F_k(z+d)$，用 L149 得 $S_{k+1}^2\le S_kS_{k+2}$。若 $S_k<S_{k+1}$，则 $S_{k+1}>0$，故刚得的不等式迫使 $S_k>0$。于是 $S_kS_{k+1}<S_{k+1}^2\le S_kS_{k+2}$，消去 $S_k$ 得 $S_{k+1}<S_{k+2}$。归纳得严格递增。然而存在非零 $n$ 使 $nd\in L$，由 L78 有 $S_n=S_0$，矛盾。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=162#L153)

### L165 IsAmpleType.nsmul

自然数倍 $n$ 保持 Appell–Humbert 的方程，非零 $n$ 保持正性。若 $\chi$ 的某个非零次幂是 $1$，则同一个幂也消去 $\chi^n$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=166#L165)

### L168 IsAmpleType.thetaNorm_pos

若每个挠点的 $f$ 值都为零，由 L112 得 $f=0$。故某个挠点取值非零，平移定义只另乘一个非零指数因子，于是该点大小为正。以 L149 与上确界比较，得 $\|f\|>0$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=170#L168)

### L175 LatticeForm.HasShiftBound.of_isPosRiemann_sub

写 $\phi=\operatorname{size}_{B'}(f)$，置 $D=B-B'$。用原乘子除以 $f$ 的乘子，得到次数 $D$ 的正 Appell–Humbert 数据，有限阶由两原阶的乘积保证。按 exists_theta_ne_zero 取非零 theta 函数 $g$，记其大小为 $\psi$，则 $\sup\psi>0$。固定 $x$，要证 $\phi(x)^2$ 的界，可以先乘上 $(\sup\psi)^2$，逐个以 $\psi(s)^2$ 证明后取上确界。
 
对每个挠点 $s$，取 $u$ 使 $B$ 的 Riemann 配对 $B(u,-)$ 等于 $B'(s-x,-)$。由 $B$ 的非退化性，$u$ 存在且唯一。先取非零整数将 $s-x$ 乘进 $L$，则同一整数倍的 $u$ 在 $B$ 的对偶格。再乘一个使对偶格落入 $L$ 的非零整数，故 $u$ 是挠点。函数 $(U_{u-(s-x)}^{B'}f)(U_u^D g)$ 的次数为 $B$，两个乘子的 Riemann 扭转之和是 $B(u,-)-B'(s-x,-)=0$，故它用的乘子正是题设的 $\chi$。在 $s-u$ 处，L61 与 L74 给出的大小为 $\phi(x)\psi(s)$。用题设的位移界，右侧每个乘积被 $(\sup\psi)^2\sup_z\phi(z)\phi(z+w)$ 控制，再乘 $C$。对 $s$ 取上确界并消去正的 $(\sup\psi)^2$，即得次数 $B'$ 的位移界。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=192#L175)

### L197 IsAmpleType.eventually_isPosRiemann_smul_sub

$(1/m)A$ 随 $m\to\infty$ 趋于零，故由 eventually_add_neg，最终 $B-(1/m)A$ 仍正。同时 $m$ 最终非零。乘以正的 $m$ 即得 $mB-A$ 的正性。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=200#L197)

### L209 IsAppellHumbert.sum_shift_mul_shift

设有限指标集为 $T$，$a_s$ 是对偶格点，并假设任一对偶格平移都能置换它们模 $L$ 的类。定义 theta 空间上的算子 $Q(x)=\sum_s(U_{-a_s}x)(z)\,U_{a_s}f$。将它与任一对偶格平移 $U_t$ 交换时，用题设的置换重新编号。由 thetaShift_add_mem，相差格点的平移只差一个标量。成对的平移互为逆，所产生的标量相消。因此 $Q$ 与所有 $U_t$ 交换。由 theta 群的 Schur 引理，$Q=c\,\mathrm{id}$。 [theta 群的 Schur 引理](/proof/notes?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean#l212-isappellhumbertschur_lemma)
 
设 theta 空间维数为 $d$。由 finrank_sq_eq_relIndex，$d$ 是指数的自然数平方根。每个秩一和项的迹为 $(U_{-a_s}U_{a_s}f)(z)=f(z)$，所以 $dc=|T|f(z)$。对 $Q$ 施于 $g$ 并在 $w$ 取值，再乘 $d$，便是所述等式。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=221#L209)

### L226 IsAppellHumbert.exists_proportional_orbit_lattice

令 $T=L^\vee/L$，取代表 $a_s$。由维数公式 $T$ 有限，被 $N$ 杀掉，故 $|T|$ 整除 $N$ 的一个幂，在 $O$ 中为单位。选 $z$ 使给定的 $f_i(z)\ne0$。对任一给定族 $h_j$（这里分别用 $f$ 和 $g$），定义 $u_{j,s}=c(-a_s)(U_{-a_s}h_j)(z)$，在全部有限的 $(j,s)$ 上取赋值最大的一个 $\alpha_h$。于是 $u_{j,s}=\lambda_{j,s}\alpha_h$，$\lambda_{j,s}\in O$。
 
若 $M$ 包含 $\alpha_h x$ 的各个 $c(a_s)U_{a_s}$ 平移，则以 $\lambda_{j,s}/(c(a_s)c(-a_s))$ 为系数在 $M$ 中取和，再乘上 theta 空间维数。分母按假设为 $O$ 的单位。由 L209（在 $T$ 上用平移置换），所得和是 $|T|\,x(z)h_j$，消去单位 $|T|$ 得 $x(z)h_j\in M$。若 $\alpha_h=0$，用 $M=0$、$x=f_i$，便推出整个 $h$ 族为零，与假设矛盾。
 
取 $\gamma=\alpha_g/\alpha_f$。若全体 $g_k$ 在稳定的 $M$ 中，以达到 $\alpha_g$ 的加权平移除以 $\alpha_f$ 作 $x$，使 $\alpha_f x\in M$ 且 $x(z)=\gamma$。对 $f$ 族用上一步，得全体 $\gamma f_j\in M$。反向以达到 $\alpha_f$ 的加权平移除以 $\alpha_f$ 作 $x$，于是 $x(z)=1$。稳定性使 $\alpha_g x$ 属于 $M$，因为它是某个 $\gamma f_j$ 的加权平移。对 $g$ 族用上一步，得全体 $g_k\in M$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean&view=source&end=250#L226)
