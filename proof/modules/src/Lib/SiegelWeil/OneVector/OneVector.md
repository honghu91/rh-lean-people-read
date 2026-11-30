# 单向量的 Siegel 公式

从 theta 积分换到有限双陪集时，类权重来自每个类的有理稳定子。 [数学证明 · 商积分与类和](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean#l29-spaceintegral_quotmeasure_eq_classsum)

字符筛选使用幺幂作用的二次相位，按斜率求和时则用对向零项的积分公式。 [数学证明 · 幺幂作用的混合系数](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l332-spacesplittingsourceterm_radicalelt) · [数学证明 · 对向零项的积分](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l221-spacesplittingsymm_homsource_zeroterm_eq_integral)

### L26 integral_fourierChar_mul_inv_pow

设 $k\ge1$ 为整数。令 $p(t)=t^ke^{-t}/k!$（$t\ge0$），并在 $t<0$ 处取零。它连续且可积。采用核 $e^{-2\pi itz}$，Laplace 积分给出

$$
\widehat p(z)=\frac1{k!}\int_0^\infty t^k e^{-(1+2\pi iz)t}\,dt
=(1+2\pi iz)^{-(k+1)}.
$$

因为 $k+1\ge2$，其模长至多 $(1+4\pi^2z^2)^{-1}$，故 Fourier 变换也可积。逐点反演便给出 $x\ge0$ 时

$$
\int_{\mathbb R}e^{2\pi ixz}(1+2\pi iz)^{-(k+1)}\,dz
=x^k e^{-x}/k! .
$$

[Lean 源码 · 计算 Laplace 积分并检查 Fourier 反演的可积性](/?file=src%2FLib%2FSiegelWeil%2FOneVector%2FOneVector.lean&view=source&end=35#L24)

### L41 classSum_norm_eq

设 $E$ 是带有所需 Weil 数据的 CM 域，$N=|\kappa|\ge3$，$K$ 为有限阿代尔酉群的开水平子群。设 $\Phi_0$ 是有限阿代尔向量空间上的非负、局部常值、紧支撑函数，并且在 $K$ 下不变。令 $\alpha=\bar\alpha\in E$，各无穷位的值 $a_v=\Re\Phi_v(\alpha)$ 都为正。记 $q(x)=\bar x\cdot x$，并设

$$
\sigma(h)=\sum_{\substack{x\in E^N\\q(x)=\alpha}}\Phi_0(h^{-1}x),
\qquad F(z)=\int_{\mathbb A_{E,f}^N}
\Phi_0(x)\,\psi_f\!\left(\tfrac12 z(q(x)-\alpha)\right)\,dx
\quad(z=\bar z).
$$

要证每个 $\sigma(h)$ 的级数收敛，且以类稳定子的倒数加权求和时，

$$
\operatorname{classSum}_K(\sigma)
=\operatorname{classSum}_K(1)\,|D_E|^{1/4}
\prod_{v\mid\infty}\frac{\pi^N a_v^{N-1}}{(N-1)!}
\int_{(\mathbb A_{E,f})^{\bar z=z}}F(z)\,dz .
$$

[Lean 源码 · 条件、测度和公式](/?file=src%2FLib%2FSiegelWeil%2FOneVector%2FOneVector.lean&view=source&end=49#L37)

**构造 Weil 向量。** 取一个双曲平面的标准分解 $D$。在它的混合模型中，要构造一个向量 $f$，使系数为 $\gamma(x)\Phi_0(x_f)$，其中 $\gamma(x)=\exp(-\sum_v q(x)_v)$。Schwartz–Bruhat 函数的陪集分解把问题化为 $\Phi_0$ 是有限整格的伸缩平移的指示函数。对伸缩参数 $u$，取无穷分量为 $(2\pi\Im\Phi_v(j))^{-1/2}$、有限分量为 $\alpha_{\mathrm{Weil}}u^{-1}$ 的阿代尔单位。适配标架的真空系数定理给出一个非零常数乘以所需 Gaussian 和相应的整格指示函数。施加 Heisenberg 平移把整格移到指定陪集，再除以该常数。有限线性组合即给出所需 $f$。 [Lean 源码 · 归约到陪集指示函数](/?file=src%2FLib%2FSiegelWeil%2FOneVector%2FOneVector.lean&view=source&end=54#L50) · [引用引理 · 适配标架的真空系数](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l615-spacesplittingisadaptedmixedterm_omega_vacelem) · [Lean 源码 · 调整尺度和平移](/?file=src%2FLib%2FSiegelWeil%2FOneVector%2FOneVector.lean&view=source&end=161#L151)

**归一化自共轭参数的基本域。** 写 $R=E^+$，$\mathcal P=\prod_{v\mid\infty}\mathbb R\times(\mathbb A_{E,f})^{\bar z=z}$，记 $p:\mathcal P\to\mathbb A_E$ 为自然嵌入，$\iota:R\to\mathcal P$ 为对角嵌入。取自共轭有限逆不同 $C_1$，其 Haar 测度归一为 $1$。由迹对偶和相对不同为单位理想，$C_1$ 在 $R$ 中的原像为 $\mathfrak d_R^{-1}$。对任意自共轭有限参数 $z$，先取迹一元 $\tau$，用有限阿代尔逼近使 $\tau z$ 与某个 $e\in E$ 的差为整，再取迹得到 $z-(e+\bar e)$ 为整，因而属于 $C_1$。故有限参数空间由 $R$ 的像与 $C_1$ 覆盖。基本域引理给出 $\iota(R)$ 的乘积基本域 $\mathcal D=\Omega\times C_1$，其中 $\Omega$ 是无穷处的有界基本域。其体积为

$$
\operatorname{vol}(\mathcal D)
=\sqrt{|D_R|}\operatorname{Nm}(\mathfrak d_R^{-1})
=|D_R|^{-1/2}=|D_E|^{-1/4}.
$$

[数学证明 · 乘积基本域](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean#l119-exists_funddomain_prod) · [数学证明 · 判别式平方公式](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean#l152-abs_discr_eq_discr_sq) · [数学证明 · 有限逆不同的测度](/proof/notes?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean#l40-volume_codifferent) · [Lean 源码 · 计算有限原像并取迹逼近](/?file=src%2FLib%2FSiegelWeil%2FOneVector%2FOneVector.lean&view=source&end=70#L55)

**用字符积分筛出范数 $\alpha$。** 对参数 $z\in\mathcal P$，施加幺幂元的 Weil 作用，并乘以相位 $\psi(p(z)\alpha/2)^{-1}$，得向量 $o(z)$，其混合系数为

$$
o(z)[x]=\gamma(x)\Phi_0(x_f)\,
\psi\!\left(\tfrac12 p(z)(q(x)-\alpha)\right).
$$

$o$ 连续，故可在相对紧的 $\mathcal D$ 上积分。对有理向量 $x$，$y=q(x)-\alpha$ 属于 $R$，所以相位是 $\mathcal P/\iota(R)$ 上的字符。当 $y\ne0$ 时它非平凡。若它恒为 $1$，对任意阿代尔 $t$ 代入 $p(z)=t+\bar t$，半迹公式给出 $\psi(ty)=1$，违反加性字符配对的非退化性。平移不变性使非平凡字符的积分为零，平凡字符的积分则为 $\operatorname{vol}(\mathcal D)$。于是令

$$
g=e^{\sum_v a_v}|D_E|^{1/4}\int_{\mathcal D}o(z)\,dz .
$$

对有理向量，在 $q(x)=\alpha$ 的分量上，前面的指数恰好消去 $\gamma(x)$，判别式因子恰好消去基本域体积。在酉作用下，混合系数把 $x$ 换成 $h^{-1}x$，其范数保持不变。对有理向量求和便得到 $\theta(\omega(1,h)g)=\sigma(h_f)$，左侧的 theta 求和引理同时给出右侧的收敛。 [Lean 源码 · 写出幺幂作用的字符因子](/?file=src%2FLib%2FSiegelWeil%2FOneVector%2FOneVector.lean&view=source&end=80#L76) · [数学证明 · 半迹公式](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleSelfDual.lean#l20-stdaddchar_half) · [数学证明 · 加性字符的非退化性](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean#l79-eq_zero_of_forall_stdaddchar_eq_one) · [Lean 源码 · 取得可积性](/?file=src%2FLib%2FSiegelWeil%2FOneVector%2FOneVector.lean&view=source&end=104#L102) · [Lean 源码 · 计算字符平均并与 theta 求和对应](/?file=src%2FLib%2FSiegelWeil%2FOneVector%2FOneVector.lean&view=source&end=131#L112)

**将类和改写为零项之和。** 因为 $K$ 固定 $\Phi_0$，而有理酉元保持有理向量集与范数，$\sigma$ 可下沉到双陪集。商积分与类和公式对 $\sigma$ 和常数函数 $1$ 给出相同的水平指数因子。两式相除，$\operatorname{classSum}_K(\sigma)$ 等于 $\operatorname{classSum}_K(1)$ 乘以 theta 的商空间平均。因 $N>2$，Siegel–Weil 公式把该平均写成 $\sum_L\operatorname{ev}_L(g)$，并保证零项泛函的算子范数可求和。 [引用引理 · 双陪集的积分权重](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean#l29-spaceintegral_quotmeasure_eq_classsum) · [数学证明 · 收敛范围内的 Siegel–Weil 公式](/proof/notes?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelWeilFormula.lean#l20-siegel_weil) · [Lean 源码 · 按水平计算商积分](/?file=src%2FLib%2FSiegelWeil%2FOneVector%2FOneVector.lean&view=source&end=138#L132)

**按斜率展开零项之和。** 双曲平面的极大全各向同性子空间是一维的。一条线若含首坐标不为零的向量 $(y_1,y_2)$，各向同性条件说明 $\beta=j y_2/y_1$ 属于 $R$，而线由 $D.l+j^{-1}\beta D.k$ 张成。首坐标总为零的线为 $D.k$，其零项在 $x=0$ 处取混合系数。因为 $q(0)=0\ne\alpha$，它在 $g$ 上为零。对斜率为 $\beta$ 的线，在对向分解中把零项写成混合系数的积分。斜率带来的相位把参数从 $z$ 平移到 $z+\iota(\beta)$。多出的有理常数相位为 $1$，所以该线在 $o(z)$ 上的零项为 $P(z+\iota(\beta))$，其中

$$
P(t,z_f)=F(z_f)\prod_v G_v(t_v),
\qquad
G_v(t)=e^{2\pi i a_vt}
\left(\int_{\mathbb C}e^{-(1+2\pi it)|w|^2}\,dw\right)^N .
$$

这个乘积分解来自混合系数中相互独立的有限分量和无穷坐标。因为 $\sum_L\|\operatorname{ev}_L\|<\infty$ 且 $\int_{\mathcal D}\|o(z)\|\,dz<\infty$，斜率各项在基本域上的绝对积分之和有限。以 $\mathcal D$ 的有理平移铺满 $\mathcal P$，便有 $P\in L^1$，且 $\sum_L\operatorname{ev}_L(g)=e^{\sum_v a_v}|D_E|^{1/4}\int_{\mathcal P}P$。 [Lean 源码 · 参数化斜率和剩余直线](/?file=src%2FLib%2FSiegelWeil%2FOneVector%2FOneVector.lean&view=source&end=75#L71) · [引用引理 · 对向零项的积分](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l221-spacesplittingsymm_homsource_zeroterm_eq_integral) · [Lean 源码 · 写成平移后的有限与无穷乘积](/?file=src%2FLib%2FSiegelWeil%2FOneVector%2FOneVector.lean&view=source&end=101#L81) · [Lean 源码 · 用绝对可和性展开基本域积分](/?file=src%2FLib%2FSiegelWeil%2FOneVector%2FOneVector.lean&view=source&end=111#L105) · [Lean 源码 · 处理剩余直线并验证斜率穷尽](/?file=src%2FLib%2FSiegelWeil%2FOneVector%2FOneVector.lean&view=source&end=150#L143)

**算出无穷处因子。** 内层复 Gaussian 积分为 $\pi/(1+2\pi it)$。因此 $G_v\in L^1$，且其绝对积分为正。由 $P\in L^1$，对绝对值应用 Tonelli 可知 $F\in L^1$，从而可以分离各积分。用本页的 Fourier 反演等式，取 $k=N-1$、$x=a_v$，得

$$
\int_{\mathbb R}G_v(t)\,dt
=\pi^N\frac{a_v^{N-1}e^{-a_v}}{(N-1)!}.
$$

这个乘积中的指数因子消去 $g$ 的归一化因子 $e^{\sum_v a_v}$。代回类和恒等式即得结论。 [数学证明 · Laplace 核的 Fourier 反演](#l26-integral_fourierchar_mul_inv_pow) · [Lean 源码 · 分离积分并化简归一化因子](/?file=src%2FLib%2FSiegelWeil%2FOneVector%2FOneVector.lean&view=source&end=142#L138)

[Lean 源码](/?file=src%2FLib%2FSiegelWeil%2FOneVector%2FOneVector.lean&view=source&end=161#L41)
