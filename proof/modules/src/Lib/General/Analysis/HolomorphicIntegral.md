# 紧参数解析族与积分号下复微分

第一部分把紧参数的全纯函数族读成取值于 $C(K,\mathbb C)$ 的解析映射。第二部分在积分域可非紧时，用可积支配函数交换积分和复微分。

### L13 strongIntegral_eval

对紧空间 $K$ 上的连续函数 $f$，有界性和 $\mu(K)<\infty$ 保证 $k\mapsto f(k)$ 可积。对逐点求值算子 $\mathrm{ev}_k$ 应用强积分求值公式，得到 $(\int\mathrm{ev}_k\,d\mu(k))(f)=\int f(k)\,d\mu(k)$。 [数学证明 · 强积分按向量求值](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean#l74-strongintegral_apply) · [Lean 源码 · 求值算子族的强积分](/?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean&view=source&end=14#L13)

### L18 IsAnalyticFamily

称 $f(x,k)$ 在 $a$ 处是解析族，若有取值于 $C(K,\mathbb C)$ 的映射 $g$ 在 $a$ 解析，且对 $a$ 附近的 $x$ 有 $g(x)(k)=f(x,k)$ 对每个 $k$ 成立。这里连续函数空间带一致范数。 [Lean 源码 · 用连续函数空间定义解析族](/?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean&view=source&end=19#L16)

### L22 IsAnalyticFamily.analyticAt_integral

设 $g$ 是解析族的连续函数值实现。固定有限测度后，$v\mapsto\int v(k)\,d\mu(k)$ 是有界线性映射，范数由 $\mu(K)$ 控制。将其与解析的 $g$ 复合，并用 $g(x)=f(x,\cdot)$ 在邻域内的相等，得到 $x\mapsto\int f(x,k)\,d\mu(k)$ 在 $p$ 解析。 [Lean 源码 · 将解析族和连续积分算子复合](/?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean&view=source&end=24#L21)

### L32 isAnalyticFamily_of_differentiable

设 $E$ 复有限维，$K$ 是定理所取的紧参数空间。假设在 $p$ 的一个邻域内，$f(x,k)$ 关于 $(x,k)$ 联合连续，并且每个 $k$ 的 $x$ 截面复可微。对 $\dim_{\mathbb C}E$ 归纳。维数为零时，$x$ 只有一个值，取常值的连续函数族即可。 [Lean 源码 · 建立维数归纳和零维情形](/?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean&view=source&end=36#L29)

在正维情形把 $E$ 写成 $\mathbb C\times E'$，$p=(p_1,p')$。选 $r>0$ 使这两个分量的闭球乘积落在原邻域。把第一坐标固定在圆周 $|\zeta-p_1|=r$ 上，并将 $\zeta$ 连同 $k$ 视为紧参数。由归纳假设，$x'\mapsto[(k,\zeta)\mapsto f((\zeta,x'),k)]$ 在 $p'$ 附近对一致范数解析，乘上连续的圆周积分权重仍解析。

当 $w$ 位于圆盘内，$(k,\zeta)\mapsto\zeta-w$ 在紧参数集上处处非零，在连续函数代数中可逆。取逆对 $w$ 解析，可由一致收敛的局部几何级数看出。乘上该逆，再以圆周参数积分，给出取值于 $C(K,\mathbb C)$ 的解析族。逐个 $k$ 的 Cauchy 积分公式说明它的值正是 $f((w,x'),k)$。 [Lean 源码 · 将圆周纳入紧参数并用 Cauchy 积分复原第一坐标](/?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean&view=source&end=52#L37)

[Lean 源码](/?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean&view=source&end=52#L32)

### L56 IsAnalyticFamily.of_analyticAt

设 $\iota:K\to F$ 连续，且 $\Theta$ 在每个 $(p,\iota(k))$ 解析。各点有一个解析邻域。由连续性和紧性，可选 $p$ 的统一邻域，使每个 $(x,\iota(k))$ 都落在这些解析邻域中。于是 $\Theta(x,\iota(k))$ 在那里联合连续且对 $x$ 可微，适用 L32。 [数学证明 · 统一紧参数邻域](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean#l50-iscompacteventually_forall_mem) · [Lean 源码 · 从逐点解析得到统一邻域上的解析族](/?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean&view=source&end=59#L54)

### L63 analyticAt_of_eventually_differentiable

对有限维复值域选一组基。每个坐标函数在 $p$ 的邻域复可微，把它看成紧参数是一个点的函数族。结合 L32 和对该点的 Dirac 积分，得到各坐标在 $p$ 解析。由有限坐标的解析性与逆坐标变换的线性重组得原映射解析。 [Lean 源码 · 对有限维值域逐坐标应用解析族定理](/?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean&view=source&end=67#L61)

### L71 hasFDerivAt_mvPolynomial_eval

对多项式 $P$ 的生成运算归纳。常数的导数为零，和的导数逐项相加，乘以变量 $X_j$ 时用乘积法则。形式偏导满足相同的规则，故评价映射的 Fréchet 导数为

$$
dP_x(v)=\sum_i(\partial_iP)(x)v_i.
$$

[Lean 源码 · 对多项式归纳并验证形式偏导公式](/?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean&view=source&end=73#L69)

### L80 eq_fderiv_of_double

$P(2w)=2P(w)$ 先给出 $P(0)=0$，再迭代得 $P(2^{-n}w)=2^{-n}P(w)$。因此沿 $w$ 的差商在步长 $2^{-n}$ 时恒为 $P(w)$。由于 $P$ 在零处复可微，差商极限为 $dP_0(w)$，故 $P(w)=dP_0(w)$ 对每个 $w$ 成立。 [Lean 源码 · 取二进缩放的差商极限](/?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean&view=source&end=83#L78)

### L87 norm_sub_le_of_holomorphic_bdd

设 $f$ 在 $B(c,r)$ 复可微且 $\|f(w)\|\le B$。若 $z=c$，所求两侧为零。否则在单位方向 $v=(z-c)/\|z-c\|$ 所张的复直线上考虑 $g(\zeta)=f(c+\zeta v)-f(c)$。当 $|\zeta|<r$，有 $g(0)=0$、$\|g(\zeta)\|\le2B$。对连续线性泛函复合后用圆盘 Schwarz 引理，并取范数，得到

$$
\|f(z)-f(c)\|\le \frac{2B}{r}\|z-c\|.
$$

[Lean 源码 · 有界全纯映射的 Schwarz 距离界](/?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean&view=source&end=90#L85)

### L95 eventually_differentiableAt_integral

设每个切片 $x\mapsto f(w,x)$ 几乎处处强可测。假设在 $z$ 的某个邻域，每个 $x$ 的 $w$ 截面复可微，且 $\|f(w,x)\|\le g(x)$，其中 $g$ 可积。对更小邻域内的任一点 $w_0$，可取以 $w_0$ 为中心、半径 $r>0$ 的球仍落在假设中。L87 对每个 $x$ 给出

$$
\|f(w,x)-f(w_0,x)\|\le \frac{2g(x)}{r}\|w-w_0\|.
$$

参数导数的可测性可在有限维参数空间的基上检验。每个基方向的导数都是可测差商的逐点极限。于是满足局部 Lipschitz 支配的积分求导定理，可在 $w_0$ 交换积分和 Fréchet 微分。任意这样的 $w_0$ 都成立，故参数积分在 $z$ 的一个邻域复可微。 [Lean 源码 · 构造可积 Lipschitz 界，验证导数可测性并交换求导](/?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean&view=source&end=107#L92)

### L111 mellin_analytic_on_strip

设 $N(x)>0$ 可测，$T N^t$ 可积且 $\int|T|N^s$ 有限。复参数被积函数写成 $F(z,x)=T(x)\exp(z\log N(x))$。端点 $t$ 的可测性传给每个 $z$，因为可再乘 $\exp((z-t)\log N(x))$。若 $s\le\Re z\le t$，根据 $N(x)\ge1$ 或 $N(x)\le1$，有

$$
|F(z,x)|=|T(x)|N(x)^{\Re z}\le |T(x)|N(x)^s+|T(x)|N(x)^t.
$$

两端点之和可积，故参数为实且在 $[s,t]$ 内时，积分可积并由支配收敛连续。对于 $s<z<t$，可取围绕 $z$ 的复邻域留在开带内，使用同一支配函数和 $F$ 的逐点复可微性，L95 给出积分在此邻域复可微。由 L63 得复解析，再限制到实轴得到实解析。 [Lean 源码 · 用端点共同支配，建立连续性和带内解析性](/?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean&view=source&end=123#L109)
