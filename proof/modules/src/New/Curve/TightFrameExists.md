# 构造任意充分长且含单位坐标的紧框架

### L12 Parameters.coe_trace_eq_sum

$E/K$ 的 Galois 自同构由选定的无穷位编号。将域迹写成 Galois 共轭之和，再沿固定的基域复嵌入读值，即得到 $\operatorname{Tr}_{E/K}(z)=\sum_\tau\Phi_\tau(z)$。[Lean 源码 · 迹按 Galois 自同构重编号](/?file=src%2FNew%2FCurve%2FTightFrameExists.lean&view=source&end=13#L12)

### L15 Parameters.herm_mem_quadInt

若 $\alpha^{-1}x,\alpha^{-1}y$ 逐处整，则由 $\alpha$ 及其共轭的局部微分理想尺度，$x\bar y$ 乘相对微分理想生成元后逐处整。因此 $x\bar y$ 属于相对逆微分理想，其域迹属于 $\mathcal O_K$。用 L12 写出这一个域迹，便是所求的 Hermitian 和。[Lean 源码 · 相对逆微分理想及域迹](/?file=src%2FNew%2FCurve%2FTightFrameExists.lean&view=source&end=23#L15)

### L29 Parameters.adeleExtension_alpha

对嵌入 $\varphi:E\to\mathbb C_p$，在它诱导的位点读出 $\alpha$。若该位点整除 $c_0=(1+\sqrt{-d})/2$，则读数为 $\varphi(\mathrm{relDifferentGen})^{-1}$。否则按 $\alpha$ 的局部定义取 $1$。[Lean 源码 · 两类位点的定义](/?file=src%2FNew%2FCurve%2FTightFrameExists.lean&view=source&end=31#L25)

### L36 Parameters.norm_iota_periodFactor

设 $s_1$ 是周期因子。将等式两端取 $f$ 次幂。用真空根的定义和 Chowla–Selberg 归一化，左侧化为有限乘子的范数及基域周期因子的范数比。再用 L29，并沿固定基域的 Galois 作用比较微分理想生成元在各权嵌入下的局部赋值，所得正好是 $\|\alpha\|_{\iota_p\circ\overline{\Phi_\tau}}^{-f}$。两边非负，开 $f$ 次根得到 $|\iota_p(s_1)|=\|\alpha\|_{\iota_p\circ\overline{\Phi_\tau}}^{-1}$。[Lean 源码 · 取幂、乘子范数及各嵌入的赋值](/?file=src%2FNew%2FCurve%2FTightFrameExists.lean&view=source&end=43#L33)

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

将两式相乘比较，且 $Y^M-1=\Phi_M(Y)H(Y)$，可消去非零的 $\Phi_M(Y)$，得 $M=Q(\zeta)H(Y)Z\Phi_M'(Z)$。故 $V=M/(\zeta Q(\zeta))$ 由环内的乘积给出，且 $V\mid M$。回代第一式即得 $(\zeta^r-1)\Phi_N'(\zeta)M=NV$。[Lean 源码 · 圆分多项式的两次求导及整除](/?file=src%2FNew%2FCurve%2FTightFrameExists.lean&view=source&end=85#L68)

### L90 Parameters.exists_isTightFrame

令 $N=N_1$，$n_0=(d+1)/4=c_0\bar c_0$。$N$ 的每个素因子都整除 $n_0$，所以 $n_0$ 在 $\mathbb Z/N$ 中幂零。映射 $z\mapsto n_0z^2+z$ 的差可因式分解为 $(z-z')(1+n_0(z+z'))$。第二因子是单位，故该映射在有限环上是双射。取 $0\le z<N$ 使 $n_0z^2+z+1=Ne_0$，并置 $t=\bar c_0+n_0z$。于是 $t+\bar t=1+2n_0z$，$t\bar t=n_0Ne_0$。[Lean 源码 · 在有限环求解二次条件](/?file=src%2FNew%2FCurve%2FTightFrameExists.lean&view=source&end=105#L87)

**构造第二种长度的框架。** 对每个素因子 $\ell\mid N$，取 L71 的 $r_\ell,M_\ell,V_\ell$，令 $a_\ell=\zeta^{r_\ell}$。使用下列向量，其中 $0\le j<r_\ell$、$0\le i,k<\ell$：

$$
u_{\ell,j,k,i}
=\zeta^j\!\left(\mathbf1_{k=0}a_\ell^i
+\frac{tM_\ell}{N}(a_\ell^i-a_\ell^k)\right).
$$

对不同嵌入先按 $i,k$ 使用 $\ell$ 次单位根正交性。如果两处 $a_\ell$ 的像相同，再按 $j$ 作几何和，仍只有两嵌入完全相同时留下贡献。记 $b_\ell=tM_\ell/N$。对同一嵌入，首项、交叉项和平方项分别给 $N$、$N(b_\ell+\bar b_\ell)$ 及 $2\ell N|b_\ell|^2$。代入前面的恒等式，该组框架长度为

$$
c_\ell=N+M_\ell\bigl(1+2n_0(z+\ell M_\ell e_0)\bigr).
$$

有限整性逐位验证。在 $c_0$ 支撑处，乘相对微分理想生成元后，L71 消去 $(a_\ell-1)M_\ell/N$ 的分母，也就消去 $(a_\ell^i-a_\ell^k)$ 的分母。在其他位点 $c_0$ 是单位，由 $t(c_0+n_0z)=n_0Ne_0$ 及 $N\mid n_0^N$ 得 $N\mid t c_0^N$，足以消去剩余分母。故该组满足框架的整条件。[Lean 源码 · 框架向量及正交和](/?file=src%2FNew%2FCurve%2FTightFrameExists.lean&view=source&end=130#L113) · [Lean 源码 · 两类位点的清分母](/?file=src%2FNew%2FCurve%2FTightFrameExists.lean&view=source&end=148#L140)

**调整长度并找到一个单位向量。** 合并这些组，长度 $c=\sum_{\ell\mid N}c_\ell$。对每个 $p\mid N$，除 $c_p$ 外各项模 $p$ 都为零，而 $c_p\equiv M_p\ne0$。故 $c,N$ 互素。由题设的充分大界有 $m\ge R(c+N)+(c-1)(N-1)$，故可用至少 $R$ 份长度 $c$ 的框架和至少 $R$ 份长度 $N$ 的单位根框架实现总长度 $m$。

若 $|\iota_p(s_1)|=1$，取单位根框架的向量 $1$。否则 $p\mid N$，并且各权嵌入处都在 $c_0$ 支撑上。取 $\ell=p,j=0,k=1,i=0$ 的向量。乘相对微分理想生成元，该向量变成 $-tV_p$。因 $V_p\mid M_p$ 且 $p\nmid M_p$，$V_p$ 是单位。$t$ 在这些位点约化为 $1$，也是单位。因此由 L36，这个向量在 $\iota_p(s_1\overline{\Phi_\tau(u)})$ 的每个坐标都具有模一。[Lean 源码 · 两个互素长度的合成](/?file=src%2FNew%2FCurve%2FTightFrameExists.lean&view=source&end=117#L104) · [Lean 源码 · 选择所有坐标均为单位的向量](/?file=src%2FNew%2FCurve%2FTightFrameExists.lean&view=source&end=139#L131)

[Lean 源码](/?file=src%2FNew%2FCurve%2FTightFrameExists.lean&view=source&end=148#L90)
