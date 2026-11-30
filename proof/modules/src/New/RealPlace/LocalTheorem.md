# Bessel 核配对的逐层递推与局部估计

设 $F$ 为层数据，$\Gamma$ 为其尺度，$g_0$ 为尺度单位元，$n=\varrho+1$，$D=|\iota|$。记 $\theta_l$ 为第 $l$ 层测度，$\mathbb M$ 为全层群测度，$\mathbb M_j$ 为第 $j$ 层以下的卷积。记 $w_p,w_q$ 为长度 $j$ 的 Weyl 元素，$d=w_q^{-1}w_p$。核 $k_l$ 的下标表示已经对第 $l$ 层及以上平均。 [逐层平均的递推公式](/proof/notes?file=src%2FNew%2FRealPlace%2FFloorKernels.lean#l42-levelispairingkernelupperpairing_eq_integral_succ) · [权重与 Plancherel 界](/proof/notes?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean)

## 核、形式和权重

### L32 Level.headDensity

设 $d_a=k+1+2(\varrho-a-1)$，为第 $a$ 层 Heisenberg 向量坐标的维数。头部的密度为 $\kappa_j(p,q)=\prod_{a<j}\operatorname{md}(p_aq_a)^{d_a/2}$，其中 $p_a,q_a$ 是单位元。 [维数计算](/proof/notes?file=src%2FNew%2FRealPlace%2FSize.lean#l41-card_succ_le_floorof) · [Lean 源码 · 逐层模数的乘积](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=33#L30)

### L36 translatePairing

给定向量值函数 $W,W'$ 与群元 $d$，定义核 $k^d(x,y)=\langle W(x),W'(dy)\rangle$，内积对第一变量共轭线性。 [Lean 源码 · 用左平移后的第二个值向量配对](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=36#L35)

### L40 Place.IsBessel

频率 $\eta$ 的 Bessel 函数 $W$ 有界可测，且对每个 Bessel 幺幂元 $u$ 满足 $W(ux)=\psi(\eta\operatorname{simpleRootSum}(u))W(x)$。根和取自标架块的超对角项。 [Lean 源码 · 有界可测性与字符变换律](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=41#L38)

### L45 Level.IsCut

截断的 Bessel 函数频率是 $g_0^{-1}$。若 $W(x)\ne0$，则存在 Bessel 幺幂元 $u$ 使 $ux$ 落在层盒中。这把 $W$ 的支撑限制在盒沿幺幂群左平移所得的集合内。 [Lean 源码 · 从非零值取盒内代表](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=46#L43)

### L50 Level.pairingNorm

配对范数 $\mathcal N(W,W')$ 是 $|\langle W(x),W'(y)\rangle|^2$ 对 $x,y$ 分别用全上段测度 $\theta_{\varrho+1}*\cdots*\theta_0$ 的非负积分。 [Lean 源码 · 平方积分的两个变量](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=50#L48)

### L53 Level.formIntegrandOne

固定相对位置 $x$，取自配对核 $k^1$ 和扭转配对核 $k^d$，此处两核都用 $W$。将 $k_j^1(g,gx)$ 与 $k_j^d(w^{-1}g,w^{-1}gx)$ 的复共轭相乘。 [Lean 源码 · 两个平均核的乘积](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=54#L52)

### L59 Level.formIntegrand

在上一条的第 $j+1$ 层形式中，用 $\sigma g$ 作基点，用 $\sigma w_p\tau^{-1}$ 作平移，用 $d=w_q^{-1}w_p$ 作扭转。于是共轭核的基点为 $\tau w_p^{-1}g$。乘上 $\omega(\sigma\tau^{-1})$ 后对 $\sigma,\tau$ 各用 $\theta_j$ 积分。 [Lean 源码 · 用第 $j$ 层的两个积分变量](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=60#L56)

### L64 Level.floorForm

第 $j$ 层形式 $\mathcal I_j(p,q;\omega)$ 是上述双重积分对位置 $x$ 用 $\mathbb M$、对基点 $g$ 用 $\mathbb M_j$ 积分，再乘头部密度 $\kappa_j(p,q)$ 的实值。 [Lean 源码 · 位置和基点的积测度](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=65#L62)

### L69 Level.formModulus

固定相对位置 $x$，先对同一个双重积分取模，再对基点用 $\mathbb M_j$ 积分，得 $\mathcal F_j(x;\omega)$。 [Lean 源码 · 在基点积分前取模](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=69#L67)

### L74 Level.formMajorant

令 $P_j(k;g,y)=\int|k_{j+1}(\sigma g,\sigma y)|\,d\theta_j(\sigma)$。上界形式 $\mathcal I_j^+(x)$ 对 $g$ 用 $\mathbb M_j$ 积分，被积函数是 $P_j(k^1;g,gx)$ 与 $P_j(k^d;w_p^{-1}g,w_p^{-1}gx)$ 的乘积。此处自配对用 $W,W$，扭转配对用 $W,W'$。 [Lean 源码 · 两个逐层核模积分的乘积](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=76#L71)

### L80 Gauge.selfNormProduct

记 $Z_0(x)$ 为自配对核的第零层自范数，$Z'_j(x)$ 为扭转核的第 $j$ 层自范数。用于平方界的乘积为

$$
\mathcal D_j(x)=
\left(\prod_{a<j}\operatorname{floorModulus}(a,p_a^{-1})\right)^2
C_\Gamma^3 Z_0(x)Z'_j(x).
$$

[自范数的定义](/proof/notes?file=src%2FNew%2FRealPlace%2FLevelGauge.lean#l276-levelselfnorm) · [Lean 源码 · 收集头部模数和全层常数](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=81#L78)

### L92 frameGram_diag_mul

若 $t\in Q_{b+1}\cap H_b$，轨道点的稳定子条件说明 $tf_{b+1}=f_{b+1}$。右乘 $t$ 时 $h(f_{b+1},ytf_{b+1})=h(f_{b+1},yf_{b+1})$。左乘时用 $t$ 为等距变换，$h(f_{b+1},tyf_{b+1})=h(t^{-1}f_{b+1},yf_{b+1})$，也等于同一对角项。 [Lean 源码 · 固定标架向量并保持配对](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=96#L90)

## 小体积与自范数

### L101 Gauge.pivotModulus_sq_le_of_capped

设当 $\sigma\in H_l$ 且 $k(\sigma g,\sigma gx)\ne0$ 时，至少有一个 $a\ge l$ 的可取值体积至多 $\epsilon$。写 $L=\Lambda^{10^4n}$。对 $\varrho-l$ 归纳，目标是

$$
P_l(k;g,gx)^2
\le \epsilon^s L^{\varrho-l}\,
\frac{B_l(g)}{\mathcal P_l(g,gx)}.
$$

当已经没有可选层时，由 $P_l\ne0$ 取核的非零见证，就会与假设矛盾。 [从核模积分取非零见证](/proof/notes?file=src%2FNew%2FRealPlace%2FFloorKernels.lean#l18-levelexists_ne_zero_of_pivotmodulus) · [Lean 源码 · 下降归纳的起点](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=106#L98)

递推中用第 $l$ 层的 Cauchy–Schwarz，引入权 $u=\mathcal P_l/\mathcal P_{l+1}$，其近点质量至多 $L$。若当前可取值体积至多 $\epsilon$，则 $\epsilon^s u\ge1$，可用 $A_l=\mathcal P_l|k_{l+1}|^2$ 控制核的平方。否则对于 $\tau\in H_{l+1}$，左移 $\sigma g$ 到 $\tau\sigma g$ 保持当前可取值体积，核的非零见证必由更高层的某个小体积给出。因此可以先用 $|k_{l+1}|\le P_{l+1}$，再用归纳假设，以 $B_{l+1}$ 控制平方。两种情况合并为

$$
|k_{l+1}(\sigma g,\sigma gx)|^2
\le u(\sigma g)\,
\epsilon^s L^{\varrho-l-1}
\frac{(A_l+B_{l+1})(\sigma g)}{\mathcal P_l(g,gx)}.
$$

这里 $\mathcal P_l$ 在 $H_l$ 下保持。对第二因子积分恰出现 $B_l$，再乘 $u$ 的质量界即得目标。 [层 Cauchy–Schwarz](/proof/notes?file=src%2FNew%2FRealPlace%2FFloorKernels.lean#l84-levelispairingkernelpivotmodulus_sq_le) · [逆体积的层质量](/proof/notes?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean#l35-gaugefloormassle_floorweight_div) · [Lean 源码 · 当前层小与更高层小的两种情况](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=115#L107)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=115#L101)

### L120 Gauge.lintegral_selfNorm_le

设 $\mathbb M$ 为 Haar 测度，令 $X$ 为大小受限的位置集，$E=(\prod_{a<\varrho}K_a)\iint|k(g,y)|^2\,d\theta_{\rm all}(g)d\theta_{\rm all}(y)$。目标为 $\int_X Z_j(x)\,d\mathbb M(x)\le nE$。对 $l$ 从 $n$ 向下归纳，分解 $\mathbb M=\eta_{<l}*\rho_l$。令

$$
U_l(g,y)=\int \mathbf 1_X(g^{-1}\nu y)\,d\eta_{<l}(\nu),\qquad
\Phi_l(g,y)=(+\infty\cdot U_l(g,y))\wedge|k_{l+1}(g,y)|^2 .
$$

这样 $\Phi_l$ 只保留能以正质量落在 $X$ 的核平方。归纳同时控制 $lE+\int_X Z_l\le nE$，以及 $\Phi_l$ 对 $\theta_l*\cdots*\theta_0$ 与 $\rho_l$ 的双重积分乘 $\prod_{a<l,\ a<\varrho}K_a$ 至多 $E$。在 $l=n$ 时 $Z_n=0$、$k_{n+1}=k$，取 $\rho_n=\theta_{\rm all}$，两个上界立即成立。 [Lean 源码 · 支撑截断和下降归纳的不变量](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=135#L117)

从 $l+1$ 降到 $l$，取 $\rho_l=\eta_l*\rho_{l+1}$。由 $Z_l=Z_{l+1}+\int A_l$，只需将新增项限在 $E$。在这一项中用 Haar 左不变性换元 $y=gx$，再展开 $\mathbb M=\eta_{<l}*\rho_l$。$y$ 的幺幂平移对核只产生单位模的字符。剩余的位置指示函数与体积权恰是权重积分界的被积函数，给因子 $\prod_{a<l}K_a$。若 $U_l=0$，这部分积分也为零，所以可用 $\Phi_l$ 的归纳积分界，得新增项至多 $E$。 [自范数的加法递推](/proof/notes?file=src%2FNew%2FRealPlace%2FFloorKernels.lean#l93-levelispairingkernelselfnorm_eq_add_succ) · [体积权积分界](/proof/notes?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean#l62-gaugelintegral_floorweight_le) · [Lean 源码 · 估计新加入的层质量](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=148#L136)

为传递 $\Phi_l$ 的积分界，把第 $l+1$ 层的 $\theta_{l+1}$ 从第一个积分的卷积中拆出。利用 $\rho_l$ 是 Haar 测度去掉 $\eta_{<l}$ 后的因子、$\eta_{<l}$ 与 $H_{l+1}$ 的点质量交换，可在第二个变量作同一左移。再展开 $\rho_l=\eta_l*\rho_{l+1}$。若 $U_{l+1}(g,y)=0$，则第 $l$ 层截断对 $\eta_l$ 几乎处处为零。否则对 $l<\varrho$ 使用 Heisenberg 的 Plancherel 界。此处 $\varepsilon=0$，扭转元与 $\mathcal N_l\subseteq H_l\subseteq H_j$ 交换，故所需的频率和尺度分别为 $g_0^{-1},g_0$。 [Haar 分解后的左移公式](/proof/notes?file=src%2FNew%2FRealPlace%2FLevelGauge.lean#l211-levellintegral_mul_left_eq_of_factor) · [Lean 源码 · 拆卷积与同步平移](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=164#L149)

对该 Plancherel 界的支撑条件，取一个使 $g$ 进入盒的近点见证，分解为较高层的校正元与较早幺幂元。每个支撑点有位置见证 $g^{-1}\mu n y\in X$。将两个这样的位置与同一个盒内基点比较，得到相对差除以 $g_0$ 后的大小至多 $14$。盒内基点有大小 $1$，所以 Plancherel 的 $\Lambda$ 指数是 $100n(1+14+31)=4600n$。模数和字符因子合起来正是 $K_l$，将截断平方积分推进到 $\Phi_{l+1}$。在 $l=\varrho$ 时，$\eta_l$ 是单位点质量，改在最上层测度用质量至多 $1$ 的 Cauchy–Schwarz。于是两条归纳界都传递，到 $j$ 后舍去非负的 $jE$ 即得结论。 [Heisenberg 层 Plancherel](/proof/notes?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean#l194-gaugeparseval_heisenbergmeasure_of_box) · [Lean 源码 · 验证支撑大小与顶层情形](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=175#L165)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=175#L120)

## 截断的 Bessel 核

### L178 Level.enorm_floorForm_le

对 $\mathcal I_j$ 的复值积分用三角不等式，再按 $\mathbb M\times\mathbb M_j$ 的两个变量取非负积分。内积分就是 $\mathcal F_j(x;\omega)$。最后用头部密度实值的模至多原非负扩展实数，得 $|\mathcal I_j|\le\kappa_j\int\mathcal F_j\,d\mathbb M$。 [Lean 源码 · 从形式的模到取模后的积分](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=181#L177)

### L183 Level.stackMeasure_top

顶端的两层为 $\varrho$ 和 $n=\varrho+1$，这时对应的两个 Heisenberg 测度都退化为单位点质量，且 $\theta_n=\mu_H$。故 $\operatorname{stackMeasure}(\varrho,2)=\mu_H*\theta_\varrho$。 [Lean 源码 · 删除两个单位点质量](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=184#L183)

### L186 Gauge.isCompact_hasMatSize

有大小 $j$ 的矩阵在有限个坐标上都落在紧集 $B_j$ 中，组成一个紧集。酉群到矩阵空间的包含是闭嵌入，故该紧集在酉群中的原像仍紧。 [Lean 源码 · 由矩阵紧集取闭嵌入原像](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=187#L186)

### L191 Level.IsCut.isNear_of_ne_zero

由 $W(x)\ne0$，取得 Bessel 幺幂元 $u$ 使 $ux$ 落在盒中。因为 Bessel 幺幂群包含于每个 $Q_j$，同一个 $u$ 见证 $x$ 在任一第 $j$ 层近。 [Lean 源码 · 将截断条件改写为近点](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=192#L189)

### L197 Level.IsCut.formModulus_le_formMajorant

对定义 $\mathcal F_j$ 中的两重复值积分逐次用三角不等式。由 $|\omega|\le1$ 可去掉该因子。留下的两个核模分别依赖 $\sigma$ 和 $\tau$，所以积分分解成对应的两个 $P_j$ 的乘积。再对 $g$ 积分，正是 $W'=W$ 时的 $\mathcal I_j^+(x)$。 [Lean 源码 · 两次取模后分解积分](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=203#L194)

### L209 Gauge.hasMatSize_of_ne_zero

由 $W(y)\ne0$，取得 $u\in\mathcal N_{<\varrho}$ 使 $uy$ 落在盒中。第二次非零说明 $x^{-1}w_p^{-1}y$ 在第 $\varrho$ 层近。因 $x^{-1}\in H_\varrho$，可把近点条件送回 $w_p^{-1}y$。于是对 $y$ 应用头部大小引理，得其矩阵大小至多 $60n^2$。 [头部大小引理](/proof/notes?file=src%2FNew%2FRealPlace%2FSize.lean#l168-sizehasmatsize_of_ishead) · [Lean 源码 · 两个非零值给两个盒条件](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=213#L207)

### L218 Gauge.inner_besselCorrelation

设 $J_W(\gamma)=\int W(y)\otimes W(\gamma^{-1}y)^*\,d\mu(y)$。展开 $J_W(w_px)$ 和 $J_W(w_qx)$ 的内积，得到对两个坐标及两个积分变量求和。对每个坐标，若两个对应的 $W$ 因子都非零，上一条把 $y$ 或 $y'$ 限在紧的大小截集内。连续性给积测度下各坐标项的可积性，允许把有限求和移入积分。分别把两个坐标和收回为内积，便得到

$$
\iint \langle W(y),W(y')\rangle\,
\overline{\langle W((w_px)^{-1}y),W((w_qx)^{-1}y')\rangle}
\,d\mu(y)\,d\mu(y').
$$

[相关张量的定义](/proof/notes?file=src%2FNew%2FFilling%2FBesselSystem.lean#l49-besselcorrelation) · [Lean 源码 · 紧支撑允许交换积分和坐标求和](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=227#L215)

### L231 Gauge.isPairingKernel_translatePairing

设 $W$ 截断、$W'$ 同频率且有界可测。核 $k^d(g,y)=\langle W(g),W'(dy)\rangle$ 可测。对其第 $l+1$ 层平均，在 $(u g,v y)$ 代入 $u,v\in\mathcal N_{<l}$。积分变量 $\sigma$ 几乎处处在 $H_{l+1}$。将幺幂因子改写成 $\sigma u\sigma^{-1}$ 和 $d\sigma v\sigma^{-1}d^{-1}$，再用两个 Bessel 变换律。共轭线性的第一变量带负号。在相关的超对角项上，$\sigma$ 的共轭保持根坐标，故可提出共同的字符

$$
\psi\!\left(g_0^{-1}\bigl(
\operatorname{simpleRootSum}(d v d^{-1})-\operatorname{simpleRootSum}(u)
\bigr)\right).
$$

长度 $j$ 的两个 Weyl 元素都与 $H_j$ 交换，所以 $d$ 也与 $H_j$ 交换。 [Lean 源码 · 两个 Bessel 字符合成核的变换律](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=250#L243)

此外核模至多两函数的界的乘积。其非零要求第一变量在最上层近，故平均时只有上段测度在该近点条件内的部分有贡献。该质量由各层的有限近点质量控制，给核模积分的统一有限界。若 $g$ 在第 $l$ 层不近，则 $\sigma g$ 对几乎所有 $\sigma\in H_l$ 都无法满足截断支撑，因而 $k_l^d(g,y)=0$。这验证了核条件的支撑与可积性两项。 [上段测度的近点质量](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l41-leveluppermeasure_isnear_le) · [Lean 源码 · 核的有限积分与支撑](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=242#L229)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=251#L231)

### L255 Gauge.isPairingKernel_self

对上一条取 $W'=W$、两组头部单位元相同，Weyl 比值就是单位元。于是自配对核在任一层满足同一核条件。 [Lean 源码 · Weyl 比值取单位元](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=256#L253)

### L261 Level.formIntegrandOne_eq

分别用上段核递推，把两个第 $j$ 层平均写成 $\theta_j$ 下的第 $j+1$ 层平均。复共轭可移进第二个积分，两个积分的乘积便是权 $\omega=1$ 的双重积分，其中第二个基点为 $\tau w_p^{-1}g$。 [核的递推](/proof/notes?file=src%2FNew%2FRealPlace%2FFloorKernels.lean#l42-levelispairingkernelupperpairing_eq_integral_succ) · [Lean 源码 · 展开两个平均并交换共轭和积分](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=264#L258)

## 从一层积分到下一层

### L270 Level.integral_succ_floor_eq

设 $\theta_b$ 是 $t=v(c)^{-1}n$ 的分布，其中 $c$ 用密度 $\rho(c)\,dc$，$n$ 用支撑在 $Q_{b+1}\cap H_b$ 的测度 $\zeta$。写 $\omega(s)=\psi(\eta Z_{bb}(s))$。在 $\mathcal I_b$ 的双重积分中固定 $\sigma\in H_b$，将第二个变量写作 $\tau=t\sigma$。被积函数对 $\tau$ 的左移稳定子为 $Q_{b+1}\cap H_b$，因为共轭核及标架对角项在此稳定子下保持。因此层测度的右移公式允许这样的换元。换元后 $\sigma\tau^{-1}=t^{-1}$，且共轭核的基点为 $t w_p^{-1}\sigma g$。 [层测度的右移公式](/proof/notes?file=src%2FNew%2FRealPlace%2FLevelGauge.lean#l159-levellintegral_floormeasure_mul_right) · [Lean 源码 · 对第二个层变量作右移](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=295#L266)

将 $t=v(c)^{-1}n$ 代入。由 $n^{-1}$ 保持标架向量，$\omega(t^{-1})=\omega(v(c))$。$n$ 与 $w_p$ 交换，而第一核在 $n$ 左移下不变，所以两核可共同以 $n\sigma g$ 为基点，平移元取 $w_pv(c)$。基点的分布变为 $\zeta*\theta_b*\mathbb M_b$。这对任意非负测试函数成立，故两个复值被积函数有相同的推前测度。 [标架对角项的稳定性](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l92-framegram_diag_mul) · [Lean 源码 · 展开 $t$ 的分布并比较两重积分](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=295#L281)

因 $\int\mathcal I_b^+\,d\mathbb M<\infty$，原双重被积函数可积，因此同分布的另一被积函数也可积。Fubini 给出对 $c$ 的积分，再因 $\rho(c)$ 几乎处处有限，将加密度积分写成乘 $\rho(c)$ 的普通积分。乘外部标量及头部密度，就得到题设的 $\Psi(c)$ 可积且 $\int\Psi(c)\,dc=t_0\mathcal I_b(p,q;\omega)$，其中 $t_0$ 是题设的复标量。 [Lean 源码 · 从同分布转移可积性并合并密度](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=303#L296)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=303#L270)

### L310 Gauge.integral_floorForm_succ

在 $a<\varrho$ 的层取 $v(c)$ 为单层 Weyl 元，$\zeta=\eta_a$，$\rho(c)=\operatorname{md}(c)^{d_a}$。这正是 $\theta_a$ 的卷积定义，而 $\eta_a$ 支撑在 $Q_{a+1}\cap H_a$。几乎处处 $c$ 是单位。把同一个 $c$ 添入 $p,q$ 的第 $a$ 项，两个头部的 Weyl 比值保持，$w_p$ 延长为 $w_pv(c)$，头部密度多乘 $\operatorname{md}(c)^{d_a}$。同时 $\mathbb M_{a+1}=\eta_a*\theta_a*\mathbb M_a$，且 $Z_{aa}(v(c))=c$。用权 $1$ 的两种被积形式相等，将上一条的 $\Psi$ 识别为 $\psi(\eta c)t\,\mathcal I_{a+1}((p,c),(q,c);1)$。故其积分等于 $t\,\mathcal I_a(p,q;\psi(\eta Z_{aa}))$。 [单层 Weyl 元的对角项](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean#l223-framegram_floorweyl) · [Lean 源码 · 按同一个新坐标延长两组头部](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=318#L305)

## 位置积分与频率界

### L326 Gauge.lintegral_positions_le

设 $S$ 包含在第二个尺度 $\Gamma'$ 的大小受限位置集中，且 $f(x)^2\le e^2\mathcal D_j(x)$。取方根后在 $S$ 上用 Cauchy–Schwarz，将 $Z_0Z'_j$ 的方根积分化为两份自范数积分的几何平均。对它们分别用 $\Gamma'$ 的位置积分界。扭转核的第二变量有 $w_q^{-1}w_p$ 平移，故用 Weyl 比值的换元公式。记 $M_p=\prod_{a<j}\operatorname{floorModulus}(a,p_a^{-1})$。从头部密度、$M_p$ 及 Weyl 换元来的合并因子，其平方为

$$
\kappa_j(p,q)^2M_p^2\prod_{a<j}\operatorname{md}(p_a/q_a)^{d_a+1}
=\prod_{a<j}\operatorname{md}(q_a)^{-1}.
$$

因为 $q$ 是头部，$\prod_{a<j}q_a^{-1}$ 的大小至多 $1$，这个平方因子至多 $\Lambda^2$。 [自范数的位置积分界](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l120-gaugelintegral_selfnorm_le) · [Weyl 比值的换元](/proof/notes?file=src%2FNew%2FRealPlace%2FLevelGauge.lean#l144-levellintegral_weylratio_mul) · [Lean 源码 · Cauchy–Schwarz 和模数的消去](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=343#L323)

两份配对范数之积至多 $\Theta^2$。剩余共同因子为 $\prod_{l<\varrho}K'_l$，展开得 $\prod_{l<\varrho}\operatorname{floorModulus}(l,g_0)$、$c^{D\varrho}$ 和 $(\Lambda')^{4600n\varrho}$。两个自范数积分各有因子 $n$，取几何平均后仍为 $n$，可吸收到 $(\Lambda')^{50000n^2}$。最后 $C_\Gamma^{3/2}=\Lambda^{1500000n^3}$，连同上面的 $\Lambda$ 得到原式。 [Lean 源码 · 展开常数并放大幂界](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=343#L337)

### L349 Gauge.sq_lintegral_le_selfNormProduct

设 $f(g)^2\le K C_\Gamma(B_j/\mathcal P_j)(g)(B'_j/\mathcal P_j)(w_p^{-1}g)$。两份平方和的支撑说明在 $f(g)\ne0$ 时，$g,w_p^{-1}g$ 都在第 $j$ 层近。可把两个分母倒数换成逆权，再交叉配对，令

$$
U(g)=B_j(g)\operatorname{invWeight}_j(x,w_p^{-1}g),\qquad
V(g)=B'_j(w_p^{-1}g)\operatorname{invWeight}_j(x,g).
$$

Cauchy–Schwarz 给 $(\int f)^2\le K C_\Gamma\int U\int V$，积分均对 $\mathbb M_j$。 [平方和的近点支撑](/proof/notes?file=src%2FNew%2FRealPlace%2FFloorKernels.lean#l73-levelispairingkernelweightedsquaresum_invariant_support) · [Lean 源码 · 交叉分配两份逆权](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=363#L349)

对 $V$，先移去 $w_p^{-1}$，使被积函数成为 $B'_j(g)\operatorname{invWeight}_j(x,w_p g)$。这个换元适用，因为平方和及逆权在 $H_j$ 下保持，且 $w_p$ 与 $H_j$ 交换。将 $\mathbb M_j$ 分解为较早幺幂测度与层测度卷积。对 $U,V$ 分别用共轭头部和原头部的逆权积分界，各获得 $M_pC_\Gamma$。剩余两积分为 $Z_j,Z'_j$，再用 $Z_j\le Z_0$，得 $K\mathcal D_j(x)$。 [层卷积的 Weyl 换元](/proof/notes?file=src%2FNew%2FRealPlace%2FLevelGauge.lean#l228-levellintegral_stackmeasure_mul_left) · [逆权积分界](/proof/notes?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean#l98-gaugelintegral_mul_invweight_le) · [Lean 源码 · 两份自范数与三个全层常数](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=361#L354)

### L368 Gauge.formMajorant_sq_le

对 $\mathcal I_j^+(x)$ 的两份核模积分作点态比较。扭转核用层质量 $V$ 的 Cauchy–Schwarz，再用平均核平方的积分界，得 $V B'_j(w_p^{-1}g)/\mathcal P_j(w_p^{-1}g)$。若 $\sigma\ge1$，自配对核用同样的界，乘上 $\sigma^s\ge1$ 即可。 [平均核的平方积分界](/proof/notes?file=src%2FNew%2FRealPlace%2FFloorKernels.lean#l23-levellintegral_upperpairing_sq_le) · [Lean 源码 · 对两个核应用层质量界](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=376#L365)

若 $\sigma<1$ 且乘积非零，从扭转核的模积分取见证 $\tau\in H_j$，使 $W(\tau w_p^{-1}g)$ 和 $W'(\tau w_q^{-1}gx)$ 都非零。它们分别给第 $j$ 层近点条件。由于 $H_j$ 与两个 Weyl 元素都交换，对任意 $\rho\in H_j$，$w_p^{-1}\rho g,w_q^{-1}\rho gx$ 也在该层近。于是自配对核在 $\rho g$ 非零时，题设给出后续某层的可取值体积至多 $\sigma$。小体积的核模估计给 $\sigma^s(\Lambda^{10^4n})^{\varrho-j}B_j(g)/\mathcal P_j(g)$。这个 $\Lambda$ 因子至多 $C_\Gamma$，并可用 $V\ge1$ 补上另一因子 $V$。代入上条的综合界，得到 $\mathcal I_j^+(x)^2\le\sigma^s V^2\mathcal D_j(x)$。 [小体积的核模估计](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l101-gaugepivotmodulus_sq_le_of_capped) · [Lean 源码 · 由扭转核见证触发小体积条件](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=380#L372)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=380#L368)

### L389 Gauge.formModulus_sq_le_of_char

设 $\psi(\eta z)=\psi(\xi z)$ 对大小至多 $200n^2$ 的 $z$ 成立。固定基点 $g$，若双重积分非零，可在两份层测度的支撑 $H_j$ 中选 $\sigma,\tau$，使两个平均核同时非零。由此得 $g,w_p^{-1}g$ 在第 $j$ 层近。头部尺度引理给共同的 $t\in H_j$，使 $tg$ 和 $tw_p^{-1}g$ 的大小分别至多 $60n^2,99n^2$。故两个核的轨道点在乘 $t$ 后，分别在大小 $60n^2+6$ 与 $99n^2+6$ 的截集内。 [两份矩阵的头部尺度](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l203-gaugeexists_hasmatsize_of_isnear) · [Lean 源码 · 从非零积分得到共同的轨道支撑](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=402#L389)

字符的参数 $Z_{jj}(\sigma\tau^{-1})$ 等于两个轨道点的 Hermitian 配对。共同乘 $t$ 保持这个配对。用 Gram 矩阵和两份轨道点的大小界，其大小至多 $159n^2+15\le200n^2$，故可换用 $\psi(\xi\,\cdot)$。以第二份核取共轭，内积分可写成频率 $-\xi$ 的振幅的共轭。对外积分用 Cauchy–Schwarz，一因子是第一份核的平方积分，另一因子是振幅的平方积分。把后者经轨道点推到二次曲面，用大小 $60n^2+6$ 的纤维界及第二层坐标大小 $99n^2$ 的分片 Plancherel。代价为 $(c/\operatorname{md}\xi)^D$ 乘至多 $C_\Gamma$，所剩是两份平均核的平方积分。再逐一用 $B_j/\mathcal P_j$ 作界并代入综合不等式，得到 $\mathcal F_j(x;\omega)^2\le(c/\operatorname{md}\xi)^D\mathcal D_j(x)$。 [标架对角项的轨道配对公式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean#l219-framegram_eq_form_orbitpoint) · [分片 Plancherel](/proof/notes?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean#l141-gaugeamplitude_support_and_plancherel) · [Lean 源码 · 换字符并将振幅积分送到二次曲面](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=416#L403)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=416#L389)

### L421 Gauge.formModulus_sq_le_of_heads

设 $j=i+1$ 且 $\xi=g_0^{-1}(p_i^{-1}-q_i^{-1})$ 是单位。此时取 $\omega=1$，改用两份第 $j$ 层核的点态乘积。令 $A_i(g)=\mathcal P_i(g,gx)|k_j(g,gx)|^2$，另令

$$
r(g)=\mathcal P_j(g,gx)\operatorname{invWeight}_i(x,w_{p,i}g).
$$

定义 $u(g)=r(g)|k'_j(g,gx)|^2$，并在 $w_pg$ 不为第 $j$ 层近点时置零。核乘积非零时，其平方等于 $A_i(g)\operatorname{invWeight}_j(x,w_p^{-1}g)\,u(w_p^{-1}g)$。这是因为 $w_{p,i}w_p^{-1}$ 为第 $i$ 层的单层 Weyl 元的逆，属于 $Q_i$，故两份第 $i$ 层权相同，近点条件也保持。对这两个因子用 Cauchy–Schwarz。第一因子用长 $j$ 的逆权积分界，剩余的 $A_i$ 层积分至多 $Z_i\le Z_0$。第二因子移去 $w_p^{-1}$，再将 $\mathbb M_j$ 展开，先估计 $\int u(ng)\,d\eta_i(n)$。 [自范数递推及其单调性](/proof/notes?file=src%2FNew%2FRealPlace%2FFloorKernels.lean#l93-levelispairingkernelselfnorm_eq_add_succ) · [Lean 源码 · 将两个核的平方分配给两份积分](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=436#L421) · [Lean 源码 · 非零时的权相消](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=458#L454)

在 $\mathcal N_i$ 上，$r(ng)=r(g)$。扭转元 $d=w_q^{-1}w_p$ 共轭后只改变这一层贡献的根坐标，故

$$
g_0^{-1}\bigl(\operatorname{simpleRootSum}(dnd^{-1})
-\operatorname{simpleRootSum}(n)\bigr)
=-\xi p_i\,\operatorname{simpleRootSum}(n).
$$

用 Heisenberg 的 Plancherel 界，频率取 $-\xi p_i$，尺度取 $p_i^{-1}$，所以频率乘尺度的模数为 $\operatorname{md}\xi$。非零的 $u(ng)$ 给 $ng,w_p ng$ 的近点见证，头部大小界给 $\tau_n\in H_j$，使 $\tau_nng$ 大小至多 $99n^2$，并给 $p_i$ 大小至多 $10n$。对于支撑点 $m,n$，$\tau_m,\tau_n$ 都固定第 $i$ 个对偶基向量，因此 $\tau_m m(\tau_m n)^{-1}$ 的该列等于 $(\tau_m mg)(\tau_n ng)^{-1}$ 的该列。由两矩阵的大小界，减单位列并乘 $p_i$ 后即得 Plancherel 所需的差列控制。产生的 $\Lambda$ 幂可吸收到 $C_\Gamma$。 [Heisenberg 层的 Plancherel 界](/proof/notes?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean#l194-gaugeparseval_heisenbergmeasure_of_box) · [Lean 源码 · 根坐标的频率和差列的大小](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=449#L436)

较高层核的平方积分至多 $B'_j(g)/\mathcal P_j(g,gx)$。乘回 $r(g)$ 后，$\mathcal P_j$ 消去，只剩 $B'_j$ 与长 $i$ 的逆权。用长 $i$ 的逆权积分界，再乘 Plancherel 所给的第 $i$ 层模数，得到 $\prod_{a<j}\operatorname{floorModulus}(a,p_a^{-1})$ 及 $Z'_j$。与第一因子合并，正好给 $(c/\operatorname{md}\xi)^D\mathcal D_j(x)$。 [逆权积分界](/proof/notes?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean#l98-gaugelintegral_mul_invweight_le) · [Lean 源码 · 提取末层模数并合并两项](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=453#L450)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean&view=source&end=458#L421)
