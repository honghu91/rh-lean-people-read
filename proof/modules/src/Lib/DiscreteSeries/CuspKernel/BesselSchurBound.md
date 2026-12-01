# Bessel 向量的卷积与 Schur 正交性

记 $G$ 为带双侧 Haar 测度的局部紧 Polish 群。$S\le G$ 带允许构造截断函数的反演不变 s-有限测度。记 $\nu$ 为由该截断函数构造的 s-有限轨道测度。对左 $S$ 不变的被积函数，可按商空间 $S\backslash G$ 上的测度计算其 $\nu$ 积分。以下先证明卷积公式，再用再生核的性质求出卷积后的平方范数。 [数学证明 · 轨道测度与右平移](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean#l168-identdistrib_orbitmeasure_mul_right)

再生核的平移积分恒等式还给出卷积幂等性。 [数学说明 · 幂等核的条件](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean#l84-isidempotentkernel)

### L15 convolve

对于向量值函数 $F$ 和标量函数 $x$，取卷积约定

$$
(F*x)(y)=\int_G x(a^{-1})F(ya)\,da .
$$

若 $F$ 也是标量函数，换元 $b=ya$ 还可写成 $\int_G F(b)x(b^{-1}y)\,db$。 [Lean 源码 · 向量值卷积的定义](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=16#L13)

### L22 IsBesselFunction

$F:G_1\to\mathbb C^I$ 有界且强可测。对 $u\in\mathcal U$，要求 $F(uy)=\exp(\sigma(u)-\overline{\sigma(u)})F(y)$，其中 $\sigma$ 是简单根坐标的和。对嵌入的 $h\in U(\kappa)$，要求 $F(\iota(h)y)=\operatorname{rep}(h)F(y)$。第一条作用乘单位复数，第二条作用乘酉矩阵。 [Lean 源码 · 有界可测和两条左变换律](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=24#L18)

### L28 besselValueRep

酉矩阵在 Euclidean 空间 $\mathbb C^I$ 上的矩阵乘法给出连续线性等距算子，其逆是共轭转置。把表示中的每个酉矩阵看作这样的算子，得到取值于酉算子群的表示。 [Lean 源码 · 将酉矩阵表示读成连续线性算子表示](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=29#L26)

### L46 lintegral_enorm_sq

若 $F\in L^1(\nu)\cap L^\infty(\nu)$，则 $\|F\|^2\le\|F\|_\infty\|F\|$ 几乎处处，所以 $\|F\|^2$ 可积。其普通实积分非负，转为扩展非负实数后等于 $\int^-\|F\|^2\,d\nu$。 [Lean 源码 · 用本性有界性验证范数平方可积](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=47#L43)

### L49 IsIdempotentKernel.integral_inv_mul_translate

设 $\psi$ 是连续可积的 Hermitian 再生核，$d=\psi(1)\ne0$。再生条件

$$
\int_G \psi(b)\psi((b x)^{-1}y)\,db=\frac{\psi(x^{-1})\psi(y)}{\psi(1)}
$$

取 $x=g^{-1}$，再用双侧 Haar 测度下保测的反演 $a=b^{-1}$，即得 $\int_G\psi(a^{-1})\psi(gay)\,da=\psi(g)\psi(y)/d$。在自卷积公式中取单位元，利用 $\psi(b^{-1})=\overline{\psi(b)}$，还得到 $d=\int_G|\psi(b)|^2db>0$。 [再生核和自卷积条件](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean#l84-isidempotentkernel "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 反演后取平移参数](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=51#L49)

### L53 convolve_star

写 $x^\star(y)=\overline{x(y^{-1})}$。由 $\psi*x=x$，在 $y^{-1}$ 求值后取共轭，使用 $\overline{\psi(y^{-1}a)}=\psi(a^{-1}y)$，得到

$$
x^\star(y)=\int_G x^\star(a)\psi(a^{-1}y)\,da=(x^\star*\psi)(y).
$$

最后一式用的是标量卷积的等价写法。 [Lean 源码 · 反演和共轭把左再生变为右再生](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=56#L53)

### L60 integrable_convolve

设 $x,z\in L^1(G)$。对卷积的被积函数取绝对值，再按 $y$ 积分。右平移 $y\mapsto ya$ 保持 Haar 测度，反演也保测，故 Tonelli 给出

$$
\int_G\int_G |z(a^{-1})x(ya)|\,da\,dy=\|z\|_1\|x\|_1<\infty .
$$

用积分三角不等式，得 $x*z\in L^1(G)$。 [Lean 源码 · 用右平移保测的斜乘积控制可积性](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=61#L60)

### L70 IsBoundedMeasurable.continuous_convolve

设 $F$ 有界强可测，$x\in L^1(G)$。用 $b=ya$ 将 $(F*x)(y)$ 写成 $\int_G x(b^{-1}y)F(b)\,db$。权函数 $b\mapsto x(b^{-1}y)$ 是 $x(\cdot^{-1})$ 的左平移，随 $y$ 在 $L^1$ 范数下连续。与有界 $F$ 配对的算子范数至多 $\|F\|_\infty$，故卷积连续。 [Lean 源码 · 将卷积识别为平移后的 $L^1$ 权与 $L^\infty$ 向量的配对](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=73#L67)

### L75 IsBoundedMeasurable.convolve_right

卷积连续。由 $\|(F*x)(y)\|\le \|F\|_\infty\int_G |x(a^{-1})|\,da=\|F\|_\infty\|x\|_1$，它还是有界函数。 [Lean 源码 · 用统一的积分范数界和连续性](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=77#L75)

### L81 IsBoundedMeasurable.integrable_smul

固定 $y$。$a\mapsto F(ya)$ 强可测且范数一致有界，乘上可积标量 $x(a)$ 后，范数被 $\|F\|_\infty |x(a)|$ 控制，因此可积。 [Lean 源码 · 有界强可测因子乘上可积权](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=82#L79)

### L84 IsBoundedMeasurable.convolve_assoc

展开 $((F*x)*z)(y)$。被积函数的范数被 $\|F\|_\infty|z(b^{-1})||x(a^{-1})|$ 控制，故可用 Fubini。对固定 $b$ 令 $c=ba$，把向量项写成 $F(yc)$，并用 $a^{-1}=c^{-1}b$ 重写标量项。先对 $b$ 积分，得到 $\int_G x(c^{-1}b)z(b^{-1})\,db=(x*z)(c^{-1})$。于是 $((F*x)*z)(y)=(F*(x*z))(y)$。 [Lean 源码 · 用斜乘积换元和 Fubini 证明向量值卷积结合律](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=85#L84)

### L92 IsBoundedMeasurable.lintegral_sq_convolve

取值空间为复 Hilbert 空间。设 $F$ 有界强可测且 $\nu$ 可积，左 $S$ 作用满足 $F(sy)=c(s)F(y)$，其中 $|c(s)|=1$。假设 $\psi$ 有界且为上述再生核，$F*\psi=F$，$x\in L^1(G)$ 且 $\psi*x=x$。设 $A=F*x$。卷积保持该左变换律，也使 $A$ 有界。$x=\psi*x$ 同样有界，所以 $x$ 属于 $L^2(G)$。 [Lean 源码 · Schur 正交性所需的前提与有界性](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=41#L34) · [Lean 源码 · 取卷积的有界性](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=95#L89)

**将平方范数改写为内积。** 采用第二变量线性的内积。令 $b(a,y)=\langle A(ya),x(a)F(y)\rangle$。两个向量同时左乘同一个单位复数，所以 $b(a,\cdot)$ 左 $S$ 不变。对固定的 $y$，反演 $a$ 给出 $\int_G b(a,ya^{-1})\,da=\langle A(y),A(y)\rangle$。又有 $|b(a,y)|\le\|A\|_\infty |x(a)|\|F(y)\|$，从而 $b$ 在乘积测度下可积。轨道测度的右平移公式适用于 $b$ 及其绝对值，故将 $y$ 换为 $ya^{-1}$ 也保持各切片的绝对积分。这验证了两次交换积分所需的可积性。于是

$$
\begin{aligned}
\int_G \|A(y)\|^2\,d\nu(y)
 &=\int_G\int_G b(a,y)\,da\,d\nu(y)\\
 &=\int_G\langle (A*x^\star)(y),F(y)\rangle\,d\nu(y).
\end{aligned}
$$

末行由内积对第一变量共轭线性，因而 $x(a)$ 可用 $\overline{x(a)}=x^\star(a^{-1})$ 移入第一变量。 [Lean 源码 · 右移商变量、验证两份乘积可积性](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=103#L96) · [Lean 源码 · 两次 Fubini 和内积移入积分](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=115#L107)

**用再生核消去卷积。** 对任意可积 $w$，展开 $(\psi*w)*\psi$。先对两个 $\psi$ 因子积分，代入 L49 的平移公式，得到

$$
((\psi*w)*\psi)(g)=\frac{(\psi*w)(1)}{d}\,\psi(g).
$$

取 $w=x*x^\star$。结合律、$\psi*x=x$ 和 $x^\star*\psi=x^\star$ 给出 $(\psi*w)*\psi=w$ 及 $\psi*w=w$。而 $w(1)=\int_G |x(a)|^2\,da$，所以 $x*x^\star=(\|x\|_2^2/d)\psi$。再用结合律和 $F*\psi=F$，得到 $A*x^\star=(\|x\|_2^2/d)F$。代入上一段，得

$$
\|F*x\|_{L^2(\nu)}^2=\frac{\|x\|_{L^2(G)}^2}{d}\,\|F\|_{L^2(\nu)}^2 .
$$

系数是非负实数，故内积中的共轭不改变它。范数平方可积时用 L46 在普通积分与扩展非负积分之间转换，得到 Lean 的等式。 [Lean 源码 · 两侧再生卷积化成核的一个常数倍](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=111#L104) · [Lean 源码 · 合并积分和非负范数平方](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=115#L112)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=115#L92)

### L119 IsBoundedMeasurable.lintegral_sq_convolve_convolve_le

沿用 L92 的假设。给定 $z\in L^1(G)$，令 $z^\vee(a)=z(a^{-1})$ 及 $q=x*z^\vee$。由结合律，$(F*x)*z^\vee=F*q$，且 $\psi*q=q$。$q$ 可积，因左再生等式和核有界而有界，所以也在 $L^2(G)$ 中。第一次应用 Schur 等式给出 $\|F*q\|_{L^2(\nu)}^2=(\|q\|_2^2/d)\|F\|_{L^2(\nu)}^2$。 [Lean 源码 · 合并两个标量权并验证合并后的权满足左再生](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=125#L117)

**估计合并后的权。** 用共轭反演得 $q^\star*\psi=q^\star$。在 $G$ 上对标量函数 $q^\star$ 应用 Schur 等式，取平凡轨道子群，得到 $\|q^\star*x\|_2^2=\|q\|_2^2\|x\|_2^2/d$。再将结合律在单位元取值，得到

$$
\|q\|_2^2=(q^\star*q)(1)
=((q^\star*x)*z^\vee)(1)
=\int_G (q^\star*x)(a)z(a)\,da .
$$

Cauchy–Schwarz 使这个值的平方至多 $\|q^\star*x\|_2^2\int^-_G|z|^2$。若 $\|q\|_2^2>0$，在扩展非负实数中约去该有限正因子，得到 $\|q\|_2^2\le(\|x\|_2^2/d)\int^-_G|z|^2$。若 $\|q\|_2^2=0$，该不等式直接成立。代回第一次的 Schur 等式即得

$$
\int_G^-\|(F*x)*z^\vee\|^2\,d\nu
\le \frac{\|x\|_2^2}{d}\,\frac{\|F\|_{L^2(\nu)}^2}{d}\,\int_G^-|z|^2 .
$$

这里最后一个积分允许无穷，乘法按扩展非负实数约定。 [Lean 源码 · 在平凡商上用 Schur 等式并以 Cauchy–Schwarz 估计权的平方积分](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=132#L126) · [Lean 源码 · 代回外层卷积的 Schur 等式](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=137#L133)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBesselSchurBound.lean&view=source&end=137#L119)
