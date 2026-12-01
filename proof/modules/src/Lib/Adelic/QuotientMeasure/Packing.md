# 轨道积分、分层估计与分离点计数

前半部分将轨道测度写成沿群作用的变换公式。后半部分先用互不相交的球控制分离点，再由次水平集的体积增长估计倒数幂的积分和求和。 [数学说明 · 轨道截断的归一条件](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FSubgroupIntegral.lean#l28-iscutoff)

### L21 identDistrib_orbitMeasure_of_unfold

设 $\beta$ 是选定的轨道截断，故 $\int_H\beta(hx)\,d\nu(h)=1$。设 $m,\rho$ 为 s-有限测度，$T$ 可测，$\sigma_\ast\rho=\nu$，且 $(z,l)\mapsto\sigma(l)T(z)$ 将 $m\times\rho$ 推为 $\mu$。若 $F$ 可测且沿 $H$ 轨道不变，对任意非负可测测试函数 $\varphi$ 有

$$
\begin{aligned}
\int_X \varphi(F(x))\beta(x)\,d\mu(x)
&=\int\!\int \varphi(F(\sigma(l)T(z)))\beta(\sigma(l)T(z))\,d\rho(l)\,dm(z)\\
&=\int \varphi(F(T(z)))\,dm(z).
\end{aligned}
$$

末步用 $F$ 的不变性和截断的积分归一。取测试函数为指示函数，就得到两个可测函数的推前测度相等。 [Lean 源码 · 展开两路推前并用截断条件消去轨道变量](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean&view=source&end=29#L18)

### L34 子群作用的联合可测性

将 $H\times X$ 上联合可测的群作用沿 $S\times X\to H\times X$ 的包含映射限制，得到子群 $S$ 的联合可测作用。 [Lean 源码 · 复合子群包含与原群作用](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean&view=source#L34)

### L39 measurePreserving_smul_prod

设群作用及取逆可测，$\mu,\nu$ 为 s-有限测度，$\mu$ 在 $H$ 作用下不变，且 $\beta$ 非负可测。对非负可测 $a$，映射 $(x,h)\mapsto hx$ 将 $(\beta\mu)\times\nu$ 推前后的积分为

$$
\int_H\int_X a(hx)\beta(x)\,d\mu(x)\,d\nu(h)
=\int_X a(y)\left(\int_H\beta(h^{-1}y)\,d\nu(h)\right)d\mu(y).
$$

先对固定 $h$ 换元 $y=hx$，再用 Tonelli。因而推前测度相对于 $\mu$ 的密度是括号中的函数。 [Lean 源码 · 沿每个群元换元，再交换非负积分的顺序](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean&view=source&end=46#L36)

### L48 IsCutoff.measurePreserving

若 $\nu$ 在反演下不变且 $\beta$ 是截断，上一条的密度变成 $\int_H\beta(hy)\,d\nu(h)=1$。因此轨道映射将 $(\beta\mu)\times\nu$ 推为 $\mu$。 [Lean 源码 · 用截断积分等于一消去密度](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean&view=source&end=50#L48)

### L55 identDistrib_orbitMeasure

将 L21 用于 $T=\operatorname{id}_X$、$\sigma=\operatorname{id}_H$，并用任意一个截断 $\beta$ 形成输入测度 $\beta\mu$。L48 给出所需的轨道展开，因此沿轨道不变的 $F$ 在 $\beta\mu$ 下的分布等于它在选定轨道测度下的分布。 [Lean 源码 · 对任意截断的加权测度用轨道展开](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean&view=source&end=57#L52)

### L59 IsCutoff.ae_lt_top

对每个 $x$，截断条件令 $\int_H\beta(hx)\,d\nu(h)=1$，所以 $\beta(hx)<\infty$ 对 $\nu$ 几乎每个 $h$ 成立。按乘积测度的几乎处处结论，这对 $(\beta\mu)\times\nu$ 几乎每个 $(x,h)$ 成立。通过 L48 的推前得到 $\beta(y)<\infty$ 对 $\mu$ 几乎每个 $y$ 成立。 [Lean 源码 · 将轨道上几乎处处有限推到环境测度](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean&view=source&end=60#L59)

### L62 IsCutoff.integral_orbitMeasure

沿 $H$ 不变的可测函数 $f$ 在轨道测度下和 $\beta\mu$ 下同分布，故积分相等。又因 $\beta$ 几乎处处有限，加权测度积分可写成 $\int_X\beta(x)f(x)\,d\mu(x)$，其中权取有限实数值。 [Lean 源码 · 先用分布相等，再展开加权测度的积分](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean&view=source&end=65#L62)

### L75 measurePreserving_orbitMeasure

轨道测度按某个满足归一条件的截断取为 $\beta\mu$。对这一截断应用 L48，得到映射 $(x,h)\mapsto hx$ 将 $\operatorname{orbitMeasure}(\nu,\mu)\times\nu$ 推为 $\mu$。 [Lean 源码 · 将任意截断的推前公式用于选定截断](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean&view=source&end=77#L70)

### L82 dense_of_ae_orbitMeasure

设性质 $P$ 沿群作用保持，并在轨道测度下几乎处处成立。对几乎每个轨道起点 $x$，每个 $hx$ 都满足 $P$，所以其像落在满足 $P$ 的点的闭包。用 L75 推前，得到此闭包的补集是 $\mu$ 零测集。如果补集非空，它是非空开集，按假设有正测度，矛盾。于是满足 $P$ 的点稠密。 [Lean 源码 · 先将轨道上的几乎处处性质推到闭包，再由开集正性得稠密](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean&view=source&end=86#L79)

### L91 lintegral_orbitMeasure_lintegral

对非负可测 $f$，先将两层非负积分合成乘积积分，再用 L75 的推前等式得到

$$
\int_X^-\int_H^- f(hx)\,d\nu(h)\,d\operatorname{orbitMeasure}(\nu,\mu)(x)
=\int_X^- f\,d\mu .
$$

[Lean 源码 · 将轨道积分的推前等式用于非负函数](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean&view=source&end=93#L88)

### L97 integral_rpow_neg_le_of_layers

设 $u\ge1$ 可测，$K\ge0$，且对 $t\ge1$ 有 $\nu\{u\le t\}\le K^d t^{ed}V$，其中 $V<\infty$。再设 $A>ed$ 及 $A\le c(A-ed)$，其中 $d,e$ 为自然数。整数阈值的次水平集具有有限测度，且可数并覆盖全空间。用 $u^{-A}=A\int_u^\infty t^{-A-1}\,dt$ 和 Tonelli 公式可得

$$
\begin{aligned}
\int u^{-A}\,d\nu
&=A\int_1^\infty t^{-A-1}\nu\{u\le t\}\,dt\\
&\le A K^dV\int_1^\infty t^{ed-A-1}\,dt
=K^dV\frac{A}{A-ed}
\le K^dcV.
\end{aligned}
$$

该界有限，故同时证明可积性。 [Lean 源码 · 用倒数幂的次水平集积分和幂函数上界](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean&view=source&end=113#L95)

### L118 encard_le_of_separated

在实维数 $d$ 的赋范空间中，设各点范数至多 $R\ge0$，且任意两个不同指标的点距离至少 $m>0$。以各点为中心取半径 $m/2$ 的开球。它们两两不交，都包含在零点为中心、半径 $R+m/2$ 的开球中。对任意有限子集，将小球体积之和与大球的体积比较。Haar 测度下球体积按半径的 $d$ 次幂缩放，故大小至多

$$
\left(\frac{R+m/2}{m/2}\right)^d=(1+2R/m)^d.
$$

所有有限子集都满足这一统一的有限上界，故整点集也满足。 [Lean 源码 · 用互不相交的小球和大球体积比较基数](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean&view=source&end=125#L115)

### L130 tsum_le_of_separated

设点 $f_i$ 两两相距至少 $m$，且 $\|f_i\|\le Ru_i$、$u_i\ge1$。对 $t\ge1$，满足 $u_i\le t$ 的点都在范数至多 $Rt$ 的球内，由 L118，个数至多

$$
(1+2Rt/m)^d\le \bigl((1+2R/m)t\bigr)^d .
$$

对计数测度应用 L97，取 $e=1$、$V=1$ 和 $K=1+2R/m$。当 $A>d$ 且 $A\le c(A-d)$ 时，得到 $u_i^{-A}$ 可和，且总和至多 $(1+2R/m)^dc$。 [Lean 源码 · 先计次水平集，再对计数测度作分层积分](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean&view=source&end=136#L127)

### L141 tsum_inv_pow_le_of_separated

再假设每个 $\|f_i\|\ge m$。令 $u_i=\|f_i\|/m$，用 L130 的 $R=m$。对整数 $N\ge d+2$ 可取 $c=1+N/2$，因为 $N-d\ge2$。故

$$
\sum_i \|f_i\|^{-N}
\le m^{-N}3^d(1+N/2)
\le m^{-N}3^N(1+1/2)^N
\le (5/m)^N .
$$

第二个不等式用了 Bernoulli 不等式，因此也得到倒数幂的可和性。 [Lean 源码 · 用 $m$ 归一化每个范数，并比较几何幂](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean&view=source&end=146#L138)
