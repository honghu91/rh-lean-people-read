# 卷积、圆周平均与幂等核的消失性质

本文中的群积分使用 Haar 测度。先整理乘积积分、卷积和 Cauchy–Schwarz 的形式，再证明在给定高度函数和平移条件下，幂等核消去某个子群的不变函数。这条消失引理用于尖点形式的常数项。 [消失引理在尖点形式中的应用](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean#l99-spaceisformnorm_le_of_dist_le)

### L22 IsBoundedMeasurable

要求 $F:Z\to X$ 强可测，并存在同一个常数 $C$ 使每个 $z$ 上都有 $\|F(z)\|\le C$。强可测性用于 Bochner 积分，点态有界性可直接用于每次平移后的积分。 [Lean 源码 · 强可测性与全域范数界](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source&end=24#L20)

### L28 扩展非负实数的一有限

扩展非负实数的 $1$ 来自有限实数，所以 $1\ne\infty$。这个事实可作为 $L^1$ 估计的参数条件。 [Lean 源码 · 指数一不同于无穷](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source#L28)

### L30 IsBoundedMeasurable.of

在第二可数空间的 Borel 可测结构下，连续映射强可测。若再给出一个统一范数界，就得到上面定义的有界强可测条件。 [Lean 源码 · 由连续性和有界性构造条件](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source&end=32#L30)

### L34 IsBoundedMeasurable.comp

把 $F$ 与可测映射 $j$ 复合。强可测函数的简单函数逼近仍可与 $j$ 复合，因此 $F\circ j$ 强可测。$F$ 在全域上的范数界直接传给复合。 [Lean 源码 · 复合保留强可测性和范数上界](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source&end=35#L34)

### L37 IsBoundedMeasurable.memLp_top

点态范数界也给出几乎处处的范数界。强可测性和这个界说明 $F$ 属于 $L^\infty(\mu)$。 [Lean 源码 · 点态上界推出本性有界](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source&end=38#L37)

### L40 IsBoundedMeasurable.integrable_mul_comp

若 $c$ 可积，且 $F$ 有界强可测、$j$ 可测，则 $c(a)F(j(a))$ 与一个强可测函数几乎处处相等，且其模至多为 $C|c(a)|$，其中 $C$ 是 $F$ 的界。因此乘积可积。 [Lean 源码 · 用 $L^1$ 和 $L^\infty$ 的乘积判据](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source&end=42#L40)

### L46 sq_lintegral_le

设 $f,g\ge0$ 几乎处处可测，且点态有 $h^2\le fg$。于是 $h\le\sqrt f\sqrt g$，对扩展非负积分用单调性和 Cauchy–Schwarz，

$$
\left(\int^-h\,d\mu\right)^2
\le\left(\int^-\sqrt f\sqrt g\,d\mu\right)^2
\le\left(\int^-f\,d\mu\right)\left(\int^-g\,d\mu\right).
$$

平方根与不等式均在扩展非负实数中理解。若某因子的积分为零，该因子几乎处处为零，故乘积和 $h$ 的积分也为零。 [Lean 源码 · 对平方根权应用 Hölder 的二次情形](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source&end=49#L44)

### L55 MeasureTheory.MeasurePreserving.fubini

设两因子测度均为 s-有限测度。设可测映射 $T$ 满足 $T_*(\nu\times\mu)=\rho$，且 $F$ 对 $\rho$ 可积。推前测度的积分公式说明 $F\circ T$ 对乘积测度可积，并有相同的积分。再按乘积的两个坐标应用 Fubini，得到

$$
\int\!\int F(T(k,g))\,d\mu(g)\,d\nu(k)=\int F\,d\rho .
$$

[Lean 源码 · 先推前测度换元，再把乘积积分展开](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source&end=58#L53)

### L63 integral_skew_product

设两因子测度均为 s-有限测度。设 $(k,g)\mapsto T_k(g)$ 联合可测，且各 $T_k$ 保持 $\mu$。对任一可测集 $B$，记 $B_k$ 为它在 $k$ 处的切片。由 $\mu(T_k^{-1}(B_k))=\mu(B_k)$，按切片积分可知 $(k,g)\mapsto(k,T_k(g))$ 保持 $\nu\times\mu$。若 $f$ 对乘积测度可积，利用保测性和 Fubini，函数 $g\mapsto\int f(k,T_k(g))\,d\nu(k)$ 可积，且

$$
\int\!\left(\int f(k,T_k(g))\,d\nu(k)\right)d\mu(g)
=\int\!\left(\int f(k,g)\,d\mu(g)\right)d\nu(k).
$$

[Lean 源码 · 证明斜乘积保测并交换积分顺序](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source&end=68#L60)

### L73 integral_conv

取 s-有限测度，群的乘法与求逆均可测，且被积函数取值于复 Banach 空间。设 $\mu$ 左不变，$k$ 对 $\nu$ 可积，$\alpha$ 对 $\mu$ 可积，$F$ 有界强可测，$j$ 可测。双重被积函数 $k(x)\alpha(g)F(j(x)g)$ 的范数被 $|k(x)||\alpha(g)|\|F\|_\infty$ 控制，因此两种积分顺序相等。对固定 $x$ 再换元 $g'=j(x)g$，并用 Fubini，得该积分等于

$$
\int \beta(g')F(g')\,d\mu(g'),\qquad
\beta(g')=\int k(x)\alpha(j(x)^{-1}g')\,d\nu(x).
$$

这把两个权的作用合并为一个卷积权。 [Lean 源码 · 用乘积可积性、左平移与 Fubini 合并两权](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source&end=80#L70)

### L84 IsIdempotentKernel

复函数 $e$ 是连续且可积的，满足 $e(g^{-1})=\overline{e(g)}$、$e(1)\ne0$，并且对所有 $x,y$ 有

$$
\int e(z)e((zx)^{-1}y)\,dz=\frac{e(x^{-1})e(y)}{e(1)}.
$$

这个恒等式控制核乘积的平移积分，取 $x=1$ 就得到卷积幂等性。 [Lean 源码 · 连续性、可积性、Hermitian 条件和平移积分恒等式](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source&end=89#L82)

### L91 IsIdempotentKernel.convolution_self

在再生公式中令 $x=1$。由于 $e(1)\ne0$，右边的系数为一，从而 $\int e(z)e(z^{-1}y)\,dz=e(y)$。 [Lean 源码 · 在平移参数的单位元处取值](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source&end=92#L91)

### L104 integral_idem_mul_eq_zero

设 $G$ 局部紧且第二可数，$e$ 为上述幂等核。给定连续高度函数 $H:G\to\mathbb R$ 和可积矩条件 $|e(g)|\ell(g)\in L^1$，满足 $|H(xg)-H(x)|\le\ell(g)$。设 $D\le G\times\mathbb C^\times$，对 $(z,c)\in D$ 有 $H(zg)=H(g)-\log|c|$。假设任意单位元邻域 $W$ 都允许选一个 $|\tau|\ne1$，使每个 $x$ 都有 $b_x\in W$ 且 $(xb_xx^{-1},\tau)\in D$。若有界连续函数 $f$ 左不变于 $N=\{r:(r,1)\in D\}$，须证 $\int e(g)f(xg)\,dg=0$ 对所有 $x$ 成立。 [Lean 源码 · 高度、矩条件与可选择的共轭平移](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source&end=109#L98)

**限制到卷积投影的像。** 在有界连续函数空间上令 $Tf(x)=\int e(g)f(xg)\,dg$。可积的 $|e|\|f\|_\infty$ 给出连续性所需的支配，且 $\|Tf\|_\infty\le\|e\|_1\|f\|_\infty$。由 Fubini、左平移和 $e*e=e$，有 $T^2=T$。$T$ 与左平移交换。令 $\mathcal P$ 为 $T$ 固定且左 $N$ 不变的函数空间，则 $Tf\in\mathcal P$。只需证明 $\mathcal P=\{0\}$。 [Lean 源码 · 定义卷积算子与其不变固定空间](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source&end=126#L110)

**找到接近恒等的平移。** 由 Haar 测度上左平移对 $L^1$ 范数的连续性，选取 $W$ 使 $\|e-e(b^{-1}\cdot)\|_1<1/2$ 对 $b\in W$ 成立。选对应的 $\tau$ 和各 $b_x$，写 $b_1$ 为 $x=1$ 的选择。因 $(b_1,\tau)\in D$，$b_1$ 正规化 $N$，所以 $Uf(x)=f(b_1x)$ 保持 $\mathcal P$。又

$$
(b_1,\tau)(xb_xx^{-1},\tau)^{-1}
=(b_1xb_x^{-1}x^{-1},1)\in D,
$$

因此对 $f\in\mathcal P$ 有 $f(b_1x)=f(xb_x)$。用 $Tf=f$，在后一个值的积分中把 $g$ 换成 $b_x^{-1}g$，得到

$$
|f(x)-Uf(x)|\le\|e-e(b_x^{-1}\cdot)\|_1\|f\|_\infty.
$$

取上确界即 $\|1-U\|\le1/2$。 [Lean 源码 · 利用 $D$ 中两元素的比将左平移换为小右平移](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source&end=135#L118)

**用高度构造相位，迫使算子幂为零。** 取整数 $m>0$，使

$$
\frac{\pi}{m|\log|\tau||}\int |e(g)|\ell(g)\,dg<1.
$$

令 $M(x)=\exp(i\pi H(x)/(m\log|\tau|))$，并令 $Sf=T(Mf)$。$H$ 左 $N$ 不变，所以这个算子保持 $\mathcal P$。由于 $H(b_1x)=H(x)-\log|\tau|$，有 $M(b_1x)=e^{-i\pi/m}M(x)$，故 $US=e^{-i\pi/m}SU$。取 $m$ 次幂得到 $US^m=-S^mU$，从而

$$
2S^m=(1-U)S^m+S^m(1-U),\qquad
2\|S^m\|\le2\|1-U\|\,\|S^m\|\le\|S^m\|.
$$

于是 $S^m=0$。 [Lean 源码 · 相位平移方程和反交换关系给出零算子](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source&end=139#L130)

**证明该算子单射。** 对 $f\in\mathcal P$，由 $Tf=f$，

$$
Sf(x)-M(x)f(x)
=\int e(g)\bigl(M(xg)-M(x)\bigr)f(xg)\,dg .
$$

单位圆指数的 Lipschitz 界与高度差的假设给出 $\|Sf-Mf\|_\infty\le c_0\|f\|_\infty$，其中 $c_0$ 是选择 $m$ 时要求小于一的系数。若 $Sf=0$，由 $|M|=1$ 得 $\|f\|_\infty\le c_0\|f\|_\infty$，所以 $f=0$。于是 $S$ 单射。结合 $S^m=0$ 得 $\mathcal P=\{0\}$，故原来的 $Tf$ 为零。 [Lean 源码 · 以 Lipschitz 界证明单射，并结合零算子幂](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source&end=148#L140)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source&end=148#L104)

### L153 integral_eq_of_circle_mean

设底空间的测度为 s-有限。设每个 $T_\theta$ 保持 $\mu$，$(\theta,x)\mapsto T_\theta x$ 联合可测，$f$ 可积，且 $g(x)=\int f(T_\theta x)\,d\theta$，其中圆周 Haar 测度总质量为一。由 L63 的保测积分公式，

$$
\int g(x)\,d\mu(x)
=\int\!\left(\int f(T_\theta x)\,d\mu(x)\right)d\theta
=\int f(x)\,d\mu(x).
$$

[Lean 源码 · 对保测圆周作用应用斜乘积 Fubini 公式](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source&end=156#L150)

### L161 integral_toCircle

若 $f$ 在闭单位圆盘上复可微，则在内部全纯，在闭圆盘上连续。由 Cauchy 公式，对每个 $0<r<1$，$f(0)$ 是 $f(re^{2\pi it})$ 在 $0\le t\le1$ 上的平均。令 $r$ 增到一，连续性给出边界上的一致收敛，平均仍为 $f(0)$。把归一化区间参数写成 $\mathbb R/\mathbb Z$ 上的 Haar 测度即得结论。 [Lean 源码 · 引用全纯函数的圆周平均公式并改写参数](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source&end=165#L158)

### L169 le_of_halving

设 $f$ 有上界，$c\ge0$。若结论失败，则 $M=\sup f>c$，因此 $M$ 是一个正上界。按假设每个值至多为 $M/2$ 或至多为 $c$，故 $\max(M/2,c)$ 也是上界。它严格小于 $M$，与上确界的定义矛盾。 [Lean 源码 · 用上确界和二分界排除大于 $c$ 的点](/?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean&view=source&end=171#L167)
