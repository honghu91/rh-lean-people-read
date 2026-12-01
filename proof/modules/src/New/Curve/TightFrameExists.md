# 构造任意充分长且含单位坐标的紧框架

### L12 Parameters.coe_trace_eq_sum

$E/K$ 的 Galois 自同构由选定的无穷位编号。将域迹写成 Galois 共轭之和，再沿固定的基域复嵌入读值，即得到 $\operatorname{Tr}_{E/K}(z)=\sum_\tau\Phi_\tau(z)$。[Lean 源码 · 迹按 Galois 自同构重编号](/?file=src%2FNew%2FCurve%2FTightFrameExists.lean&view=source&end=13#L12)

### L15 Parameters.herm_mem_quadInt

若 $\alpha^{-1}x,\alpha^{-1}y$ 在各有限位点整，则 $x\bar y$ 在局部属于 $\alpha\bar\alpha$ 倍的整数环。令 $D$ 为相对不同理想的生成元。由 $\alpha\bar\alpha D$ 逐处为单位，得 $D x\bar y$ 逐处整，所以 $x\bar y$ 属于相对逆不同理想。取相对域迹即落在 $\mathcal O_K$，写成嵌入的和就是所求 Hermitian 和。 [有限位点的不同理想单位条件](/proof/notes?file=src%2FNew%2FData%2FWeilDataOfE.lean#l211-parametersv_alpha_mul_reldifferentgen) · [相对迹的嵌入公式](/proof/notes?file=src%2FNew%2FCurve%2FTightFrameExists.lean#l12-parameterscoe_trace_eq_sum) · [Lean 源码 · 相对逆微分理想及域迹](/?file=src%2FNew%2FCurve%2FTightFrameExists.lean&view=source&end=23#L15)

### L29 Parameters.adeleExtension_alpha

对嵌入 $\varphi:E\to\mathbb C_p$，在它诱导的位点读出 $\alpha$。若该位点整除 $c_0=(1+\sqrt{-d})/2$，则读数为 $\varphi(\mathrm{relDifferentGen})^{-1}$。否则按 $\alpha$ 的局部定义取 $1$。[Lean 源码 · 两类位点的定义](/?file=src%2FNew%2FCurve%2FTightFrameExists.lean&view=source&end=31#L25)

### L36 Parameters.norm_iota_periodFactor

记 $s_1=s_0/u_0$ 为周期因子，$f$ 为无穷位点数。Chowla–Selberg 单位 $u_0$ 的 $p$ 进范数为一，且 $s_0^f=\chi_{\rm fin}(\alpha)^{-1}$。有限乘子的范数等式给 $|\iota_p(s_1)|^f=\prod_\tau\|\alpha\|_{\iota_p\circ\overline{\Phi_\tau}}^{-1}$。各权嵌入在基域上取值相同，故是否落在 $c_0$ 的支撑与 $\tau$ 无关。在支撑上，相对不同理想在固定基域的 Galois 作用下不变，故生成元的各共轭仅相差单位，局部范数相同。在支撑外各范数均为一。因此各因子相等，取 $f$ 次正根得 $|\iota_p(s_1)|=\|\alpha\|_{\iota_p\circ\overline{\Phi_\tau}}^{-1}$。 [有限乘子的局部范数公式](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean#l79-weildatanorm_map_chifin) · [周期因子的定义](/proof/notes?file=src%2FNew%2FCurve%2FPeriodDefs.lean#l46-parametersperiodfactor) · [局部幂等定义的取值](/proof/notes?file=src%2FNew%2FCurve%2FTightFrameExists.lean#l29-parametersadeleextension_alpha) · [Lean 源码 · 取幂、乘子范数及各嵌入的赋值](/?file=src%2FNew%2FCurve%2FTightFrameExists.lean&view=source&end=43#L33)

### L45 Parameters.norm_periodFactor_mul_conj_le_one

若 $\alpha^{-1}y$ 整，则它沿每个权嵌入的范数至多一。由 L36，该范数就是 $|\iota_p(s_1\overline{\Phi_\tau(y)})|$，故得到所求界。[Lean 源码 · 将周期因子换成局部 $\alpha^{-1}$](/?file=src%2FNew%2FCurve%2FTightFrameExists.lean&view=source&end=48#L45)

### L52 Parameters.norm_iota_periodFactor_eq_one

若 $p\nmid N_1$，相对微分理想生成元在 $p$ 上方是单位，因为它整除 $N_1$。由 L29，$\alpha$ 在这些位点范数一，再由 L36 得周期因子的 $p$ 进范数也为一。[Lean 源码 · 微分理想生成元整除导子](/?file=src%2FNew%2FCurve%2FTightFrameExists.lean&view=source&end=55#L52)

### L59 Parameters.isTightFrame_zeta_pow

取原始 $N_1$ 次单位根的各幂 $\zeta^i$，每个取 $k$ 次。单位根的有限整性给框架的格条件。任意两个嵌入的 Hermitian 和为 $k\sum_i(\Phi_\sigma(\zeta)/\Phi_\tau(\zeta))^i$。同一嵌入时这是 $kN_1$。不同嵌入在生成元 $\zeta$ 上取值不同，公比为非平凡单位根，故几何和为零。这就是长度 $kN_1$ 的紧框架条件。[Lean 源码 · 单位根幂的正交性](/?file=src%2FNew%2FCurve%2FTightFrameExists.lean&view=source&end=66#L57)

### L71 Parameters.exists_cyclotomic_different_factor

令 $\ell\mid N$ 为素数，写 $N=\ell^{a+1}M$，其中 $\ell\nmid M$，并取 $r=N/\ell$。所以 $M$ 恰含 $N$ 中除 $\ell$ 外的素因子。由圆分因子分解，写成

$$
X^N-1=(X^r-1)\Phi_N(X)Q(X).
$$

在原始根 $\zeta$ 求导，得 $N=\zeta(\zeta^r-1)\Phi_N'(\zeta)Q(\zeta)$。再记 $Y=\zeta^{\ell^a}$、$Z=Y^\ell$。由 $\Phi_N(X)=\Phi_{\ell M}(X^{\ell^a})$ 和 $\Phi_M(Y^\ell)=\Phi_M(Y)\Phi_{\ell M}(Y)$ 的多项式恒等式，求导后有

$$
\zeta\,\Phi_M(Y)\Phi_N'(\zeta)=\ell^{a+1}Z\Phi_M'(Z).
$$

合并两式并用 $Y^M-1=\Phi_M(Y)H(Y)$。消去非零的 $\Phi_M(Y)$，得 $M=Q(\zeta)H(Y)Z\Phi_M'(Z)$。取 $V=\zeta^{-1}H(Y)Z\Phi_M'(Z)$，因 $\zeta$ 为单位，$V$ 属于原环。由 $M=\zeta Q(\zeta)V$ 得 $V\mid M$。回代第一式得到 $(\zeta^r-1)\Phi_N'(\zeta)M=NV$。 [Lean 源码 · 圆分多项式的两次求导及整除](/?file=src%2FNew%2FCurve%2FTightFrameExists.lean&view=source&end=85#L68)

### L90 Parameters.exists_isTightFrame

给定 $m\ge(dN_1)^6(R+1)$，要构造长度 $m$、每个重数至少为 $R$ 的紧框架，其中有一个向量的各周期归一化坐标都是单位。令 $N=N_1$，$n_0=(d+1)/4=c_0\bar c_0$。$N$ 的每个素因子都整除 $n_0$，故后者在 $\mathbb Z/N$ 中幂零。映射 $z\mapsto n_0z^2+z$ 的两点差为 $(z-z')(1+n_0(z+z'))$。第二因子可逆，故该映射在有限环上为双射。取 $0\le z<N$ 使 $n_0z^2+z+1=Ne_0$，令 $t=\bar c_0+n_0z$。由 $c_0+\bar c_0=1$，得 $t+\bar t=1+2n_0z$、$t\bar t=n_0Ne_0$。 [Lean 源码 · 在有限环求解二次条件](/?file=src%2FNew%2FCurve%2FTightFrameExists.lean&view=source&end=105#L87)

**构造第二种长度的框架。** 对每个素因子 $\ell\mid N$，取 L71 的 $r_\ell,M_\ell,V_\ell$，令 $a_\ell=\zeta^{r_\ell}$。使用下列向量，其中 $0\le j<r_\ell$、$0\le i,k<\ell$：

$$
u_{\ell,j,k,i}
=\zeta^j\!\left(\mathbf1_{k=0}a_\ell^i
+\frac{tM_\ell}{N}(a_\ell^i-a_\ell^k)\right).
$$

若两嵌入对 $a_\ell$ 的取值不同，按 $i,k$ 求和的各项由 $\ell$ 次单位根正交性为零。若取值相同，按 $j$ 求和的公比是 $r_\ell$ 次单位根，除非两嵌入在 $\zeta$ 上相同从而重合，否则和为零。记 $b_\ell=tM_\ell/N$。对同一嵌入，首项、交叉项与平方项分别贡献 $N$、$N(b_\ell+\bar b_\ell)$ 与 $2\ell N|b_\ell|^2$。代入 $t$ 的恒等式，得这一组的框架长度

$$
c_\ell=N+M_\ell\bigl(1+2n_0(z+\ell M_\ell e_0)\bigr).
$$

逐个有限位点检验整性。在 $c_0$ 的支撑上，乘相对不同理想生成元后，圆分引理消去 $(a_\ell-1)M_\ell/N$ 的分母，而 $a_\ell^i-a_\ell^k$ 有因子 $a_\ell-1$。在其他位点 $c_0$ 为单位。因为 $t(c_0+n_0z)=n_0Ne_0$，有 $N\mid t(c_0^N-(-n_0z)^N)$，又由 $N\mid n_0^N$ 得 $N\mid t c_0^N$，所以可消去剩余分母。故该组满足框架的整条件。 [圆分不同理想的整除公式](/proof/notes?file=src%2FNew%2FCurve%2FTightFrameExists.lean#l71-parametersexists_cyclotomic_different_factor) · [Lean 源码 · 框架向量及正交和](/?file=src%2FNew%2FCurve%2FTightFrameExists.lean&view=source&end=130#L113) · [Lean 源码 · 两类位点的清分母](/?file=src%2FNew%2FCurve%2FTightFrameExists.lean&view=source&end=148#L140)

**调整长度。** 合并这些组得长度 $c=\sum_{\ell\mid N}c_\ell$，和只遍历素因子。对每个 $p\mid N$，除 $c_p$ 外各项模 $p$ 为零，而 $c_p\equiv M_p\ne0\bmod p$，因为 $p\mid n_0$。故 $c,N$ 互素。由 $z<N$ 有 $e_0\le(n_0+1)N$，且 $\ell,M_\ell$ 及素因子个数都至多为 $N$，故 $c+N\le(3+2n_0(n_0+2))N^5\le d^6N^5$。所以题设保证 $m'=m-R(c+N)\ge(c-1)(N-1)$。取 $0\le A<N$ 使 $Ac\equiv m'\bmod N$。差 $m'-Ac\ge-(N-1)$ 又被 $N$ 整除，因而非负，可写成 $BN$。取 $A+R$ 份长度 $c$ 的框架和 $B+R$ 份长度 $N$ 的单位根框架，合成所需长度。

若 $|\iota_p(s_1)|=1$，取单位根框架的向量 $1$。否则 $p\mid N$，并且各权嵌入处都在 $c_0$ 支撑上。取 $\ell=p,j=0,k=1,i=0$ 的向量。乘相对微分理想生成元，该向量变成 $-tV_p$。因 $V_p\mid M_p$ 且 $p\nmid M_p$，$V_p$ 是单位。$t$ 在这些位点约化为 $1$，也是单位。因此由 L36，这个向量在 $\iota_p(s_1\overline{\Phi_\tau(u)})$ 的每个坐标都具有模一。[Lean 源码 · 两个互素长度的合成](/?file=src%2FNew%2FCurve%2FTightFrameExists.lean&view=source&end=117#L104) · [Lean 源码 · 选择所有坐标均为单位的向量](/?file=src%2FNew%2FCurve%2FTightFrameExists.lean&view=source&end=139#L131)

[Lean 源码](/?file=src%2FNew%2FCurve%2FTightFrameExists.lean&view=source&end=148#L90)
