# 从正定端取得所有起始行

先证明首列下降满射，再证明小侧的形式能被大一秩空间上的限制检测。这样，正定端的代数形式就能经下降和限制张成主网格的起始行。[把限制写成线性映射](/proof/notes?file=src%2FNew%2FExchange%2FGridFirstColumns.lean#l47-dataexists_restrict_bordered)

### L21 Data.iotaPlus_adjoint_weightedChain

固定网格与扭转。令 $a_i,d_i$ 为首列第 $i$ 步的提升与下降，$w_i$ 为该步的三角形剩余环一般线性群阶。记 $U_0=y$、$U_{i+1}=w_i a_i U_i$ 与 $I_i\phi=\mathrm{iotaPlus}(\vartheta,z,i)\phi$。当 $i<m$ 时，下降递归给 $I_i\phi=w_i d_i I_{i+1}\phi$。对互补型核，提升积分换边公式与双线性积分中的标量移动给出 [提升积分的双线性换边](/proof/notes?file=src%2FLib%2FWeil%2FLift%2FArrow.lean#l80-isarrowintegral_mul_formlift_swap)

$$
\int I_{i+1}\phi\,U_{i+1}
=\int w_i d_i I_{i+1}\phi\,U_i
=\int I_i\phi\,U_i.
$$

积的商测度随节点取对应的商测度。迭代即得 $\int I_i\phi\,U_i=\int I_0\phi\,y$。每当 $i<m$，三角形模数的主同余核保持该边的数据点，有限 Weil 变换剩下行列式角色。无扭转网格上该角色平凡，有扭转网格上它也在主同余核与未支撑位点平凡。分别在源、目标用这一点，得 $I_i\phi$ 和 $U_{i+1}$ 被相应主同余核固定。[Lean 源码 · 双线性换边及两端的层不变性](/?file=src%2FNew%2FExchange%2FRowsReached.lean&view=source&end=34#L18)

### L39 Data.gridLevelForms_eq_map_iotaPlus

取 $z=\mathrm{true}$ 和平凡扭转。L21 使下降 $I_0$ 的像落在所需层上。正定端的层是开的，型核是尖点核，所以该层空间有限维，下降像有正交投影。设原点层中的 $z_0$ 与此像正交。取共轭型的 $y=\overline{z_0}$，提升到 $U_m$。L21 在末端给主同余层不变性，所以可用 $\phi=\overline{U_m}$ 作测试。$I_m$ 是恒等，故

$$
\|U_m\|_{\mathrm{Pet}}^2
=\int I_m\overline{U_m}\,U_m
=\int I_0\overline{U_m}\,\overline{z_0}
=0 .
$$

带权提升链在原点层上单射，故 $z_0=0$。下降像的正交补为零，有正交投影即意味着像等于全空间。[带权提升的单射性](/proof/notes?file=src%2FNew%2FExchange%2FTriangleNorms.lean#l47-istriangleeq_zero_of_weightedchain) · [Lean 源码 · 以末端共轭形式测试](/?file=src%2FNew%2FExchange%2FRowsReached.lean&view=source&end=56#L36)

### L67 eq_zero_of_petersson_restrict_eq_zero

设小空间的秩为 $n$，大空间由它添一条正线得到。两侧型参数分别满足尺度 $4A,2A$ 的大间隙条件，小侧参数的绝对值至多 $L$。假设

$$
8(n+1)^2<A,\quad N<A,\quad 2f(n+1)+2\le A,\quad
g_{\rm prod}\kappa^2\le\beta,\quad
2000(n+L+1)^6\le\beta,\quad f\le\beta,\quad
m\ge\beta^{20A(f+1)} .
$$

这里 $\kappa$ 是尖点常数，$f$ 是无穷位数。大侧主同余层的生成元在每个无穷位的绝对值至少为 $m^{3n+2}$。为每个无穷位按假设 $H$ 选实点 $\omega_w$，满足 $\|\omega_w\|^2\le\beta$，且小侧系数与大侧共轭系数沿嵌入的重叠积分的模至少为 $v/\beta^N$。这里 $v$ 是小侧 $\|u-1\|\le1$ 的 Haar 体积。以 $\omega=(\omega_w)_w$ 为共同的检测点。假设 $y$ 在所选的小侧层上，并与大侧所有 $x\mapsto\phi((x\oplus1)\omega)$ 正交。给定 $\|y\|_\infty\le S$，将证明 $\|y\|_\infty\le S/2$。[Lean 源码 · 参数、重叠假设与缩半归约](/?file=src%2FNew%2FExchange%2FRowsReached.lean&view=source&end=98#L64)

令 $K$ 为小侧型核，即各位的形式次数乘共轭矩阵系数的乘积。由矩阵系数衰减，$|K(u)|\prod_w\|u_w\|^{2A}$ 和下文的平移差都可用尾积分控制。具体令 $B(u)=\prod_w d_w(2/\|u_w\|)^{2A}$，$d_w$ 为形式次数。乘积 Haar 积分和尾界给

$$
J:=\int B\ \le\ \frac{m}{16\beta\,(\beta^N(2\beta)^{3A})^f}.
$$

**第一极小值较大时。** 记 $\lambda(x)$ 为移到 $x$ 后的格第一极小值，取 $\delta=m^{-2}$。若 $\lambda(x)\ge(\delta/(g_{\rm prod}\kappa^2))^n$，由 $g_{\rm prod}\kappa^2\le\beta\le m$ 得 $\lambda(x)m^{3n+2}\ge m^2$。因此深层 Poincaré 周期估计可取误差参数 $m$。对任意大侧实点 $\alpha$，以大侧型核的 Poincaré 形式测试。其限制周期由正交假设为零。将误差界除以正的层体积得到

$$
\bigl|R(C_{\alpha,\omega})y(x)\bigr|
\le \frac{10S}{m}\prod_w
\bigl(32\|\alpha_w\|^2\|\omega_w\|^2\bigr)^A v,
\qquad
C_{\alpha,\omega}(r)=
\prod_w\overline{\psi'_w(\alpha_w^{-1}(r_w\oplus1)\omega_w)} .
$$

这里 $R(C)y(x)=\int C(r)y(x(r,1))\,dr$，$\psi'_w$ 是大侧矩阵系数。取 $\alpha=(u\oplus1)\omega$，换元 $r\mapsto ur$，左边成为 $|R(C_{\omega,\omega})y(x(u,1))|$。$\|\alpha_w\|^2\le\beta\|u_w\|^2$，故右边至多 $\frac{10S}{m}((32\beta^2)^A v)^f\prod_w\|u_w\|^{2A}$。乘以 $|K(u)|$，逐位用 $4A$ 次幂衰减。每位余下的因子为 $(2/\|u_w\|)^{2A}$，常数多出 $2^{2A}$。因为 $\beta\ge16$，有 $4\cdot32\beta^2\le(2\beta)^3$。因此积分的模至多 $\frac{10S}{m}((2\beta)^{3A}v)^f J$。另一方面，Fubini 和型核的秩一卷积公式将同一积分化为

$$
y(x)\int C_{\omega,\omega}(r)\frac{\overline{K(r)}}{K(1)}\,dr .
$$

该系数按位分解，模至少为 $(v/\beta^N)^f$。除以这个下界，代入 $J$，所得至多 $10S/(16\beta)\le S/2$。[Poincaré 主项和误差的证明](/proof/notes?file=src%2FNew%2FDiscreteSeries%2FRestrictionLemma.lean#l25-norm_poincare_period_sub_le) · [型核的秩一卷积](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean#l168-spaceisformrealconv_translate) · [Lean 源码 · 消去测试周期并除以重叠量](/?file=src%2FNew%2FExchange%2FRowsReached.lean&view=source&end=118#L99)

**第一极小值较小时。** 短向量尖点引理把 $\|y(x)\|$ 控制为 $u$ 满足 $\operatorname{dist}(u,1)\le\delta$ 时的平移差上界。由于 $R(K)y=y$，换元把平移差写为

$$
y(x(u,1))-y(x)=\int \bigl(K(u^{-1}r)-K(r)\bigr)y(x(r,1))\,dr .
$$

逐位用矩阵系数的 Lipschitz 界和 $|\psi_w|\le1$，乘积的归一化系数差至多 $\beta^2m^{-2}$。再结合差的三角不等式和两项的 $4A$ 次幂衰减，取平方根给 $|K(u^{-1}r)-K(r)|\le(\beta/m)(B(u^{-1}r)+B(r))$。Haar 平移不变，故差的模至多 $2\beta JS/m\le S/2$。两种情形都得到缩半，从任一有限上界反复迭代便有 $y=0$。[短向量尖点引理](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FCuspStep.lean#l78-spaceisformnorm_le_of_firstminimum_lt) · [矩阵系数的 Lipschitz 界](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FTailBounds.lean#l18-norm_dscoeff_sub_le) · [Lean 源码 · 小极小值时的卷积比较](/?file=src%2FNew%2FExchange%2FRowsReached.lean&view=source&end=135#L119)

[Lean 源码](/?file=src%2FNew%2FExchange%2FRowsReached.lean&view=source&end=135#L67)

### L142 Data.eq_zero_of_orthogonal_gridLevelForms

在 L67 取 $V=Y_0$，由 $\mathrm{gridSigns\_zero}$ 识别 $Z_{0,0}=Y_0\oplus\langle1\rangle$。令 $n=r$、$A=r^4$、$N=20(2r+1)^2$、$\beta=(\sqrt{g_{\rm prod}})^{\lceil x\rceil}$、$m=\beta^{20A(f+1)}$。网格参数界给权上界和两侧型核的间隙。主层生成元是 $\bar\pi_G^{b_1}$，由 $\pi_G\bar\pi_G=g_{\rm prod}$ 与数据的尺度比较，得每个无穷位的生成元绝对值至少为 $m^{3r+2}$。两侧参数陡峭，故可用两因子限制构造取 $\omega_w$。用间隙参数 $r^7$ 的 Laplace 估计给重叠积分模下界 $v/\beta^N$，该构造的矩阵范数估计给 $\|\omega_w\|^2\le\beta$。应用 L67，得到检测所选层全部 $Y_0$ 形式的实点。 [两因子限制的构造](/proof/notes?file=src%2FNew%2FDiscreteSeries%2FRestrictionLemma.lean#l200-issteepexists_istwofactor_restriction) · [重叠积分的 Laplace 下界](/proof/notes?file=src%2FNew%2FDiscreteSeries%2FRestrictionLemma.lean#l134-istwofactorlaplace_method) · [网格参数的陡峭性](/proof/notes?file=src%2FNew%2FExchange%2FSteepParameters.lean#l13-dataexists_issteep) · [Lean 源码 · 令参数满足缩半引理并代入 Laplace 下界](/?file=src%2FNew%2FExchange%2FRowsReached.lean&view=source&end=162#L137)
