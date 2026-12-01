# 定号酉群的类和与无穷处右卷积

### L20 有限阿代尔酉群的右 Haar 不变性

取标准定号空间。其有理子群在有限部分的像离散，并有紧集覆盖有理商，所以商测度有限。对有限阿代尔群应用有限共体积推出幺模性的引理，得到给定左 Haar 测度也右不变。 [数学证明 · 定号空间有限部分的紧覆盖](/proof/notes?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean#l159-spaceexists_iscompact_finitepart) · [数学证明 · 有限共体积推出幺模性](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean#l179-ismulrightinvariant_of_finite_covolume) · [Lean 源码 · 在有限部分应用幺模性引理](/?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean&view=source&end=21#L20)

### L23 全阿代尔酉群的右 Haar 不变性

每个实酉群的测度右不变，有限个无穷位的乘积亦右不变。再与有限部分的右不变测度相乘，得到全阿代尔群的右不变性。 [Lean 源码 · 逐位和有限部分的乘积右不变性](/?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean&view=source&end=24#L23)

### L29 Space.integral_quotMeasure_eq_classSum

设 $V$ 定号，$F$ 是连续、左 $\Gamma$ 不变的函数，并记 $f(h)=\int_{G_\infty}F(x,h)\,dx$。有限开水平 $K\subseteq K_0$ 固定 $f$。对每个双陪集 $c\in\Gamma_f\backslash G_f/K$ 取代表 $h_c$，记 $m_c=|\Gamma_f\cap h_cKh_c^{-1}|$。要证

$$
\int_{\Gamma\backslash G}F=\frac1{[K_0:K]}\sum_c\frac{f(h_c)}{m_c}.
$$

[Lean 源码 · 类和公式的假设与结论](/?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean&view=source&end=31#L26)

令 $B_c=G_\infty\times h_cK$，它是紧集，因为定号时 $G_\infty$ 紧。对有限部分为 $h$ 的点，算有多少 $\gamma\in\Gamma$ 将其送进 $B_c$。若 $h$ 不在类 $c$，计数为零。若有一个这样的输运元，所有输运元由它与类稳定子一一对应，且 $\Gamma$ 到 $\Gamma_f$ 单射，所以计数为 $m_c$。因而 $F$ 可写成所有 $c$ 的轨道和 $m_c^{-1}\sum_{\gamma\in\Gamma}(1_{B_c}F)(\gamma\,\cdot)$ 之和。各 $1_{B_c}F$ 可积，轨道积分展开后，第 $c$ 项的商积分为 $m_c^{-1}\int_{B_c}F$。 [引用引理 · 输运元的基数](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean#l64-exists_transporter) · [数学证明 · 支持轨道展开的推前恒等式](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l75-measurepreserving_orbitmeasure) · [Lean 源码 · 按有限个双陪集展开商积分](/?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean&view=source&end=43#L32)

在 $B_c$ 上先积无穷部分，由定义得 $\int_{h_cK}f(h)\,dh$。左平移到 $K$ 后，右 $K$ 不变性使被积函数恒为 $f(h_c)$。所以该积分为 $\operatorname{vol}(K)f(h_c)$。因 $\operatorname{vol}(K_0)=1$，把 $K_0$ 分成 $[K_0:K]$ 个等测度左陪集便得 $\operatorname{vol}(K)=[K_0:K]^{-1}$。代回得所求公式。 [Lean 源码 · 积分无穷部分并代入水平子群的体积](/?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean&view=source&end=49#L44)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean&view=source&end=49#L29)

### L51 一维有限酉群的交换性

一维矩阵乘法就是有限阿代尔标量乘法。标量环交换，所以一维有限酉群的乘法交换。 [Lean 源码 · 在唯一矩阵项上应用交换律](/?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean&view=source#L51)

### L53 measureReal_pos_of_isLevel

水平子群 $K$ 非空且开，所以 Haar 测度为正。它又紧，故测度有限。将扩展非负实数测度转成实数后仍严格为正。 [Lean 源码 · 用开集正性和紧集有限性](/?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean&view=source&end=54#L53)

### L65 bumpProduct

给定各无穷位的紧支撑函数 $\alpha_v$，取 $x\mapsto\prod_v\alpha_v(x_v^{-1})$。每个因子连续，有限乘积连续。若乘积非零，各 $x_v$ 均在相应支撑的逆中，这些紧集的积仍紧，因此乘积具有紧支撑。 [Lean 源码 · 取逆后的支撑紧集及其积](/?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean&view=source&end=67#L63)

### L69 le_prod_opNorm

正维酉群中，每个矩阵 $g_v$ 的算子范数至少为 $1$。由 $g_v^{-1}=Jg_v^*J$ 且符号矩阵 $J$ 等距，有 $\|g_v^{-1}\|=\|g_v\|$，所以 $1\le\|g_v\|^2$。所有因子都至少为 $1$，故它们的乘积至少为 $1$，也至少为任一个因子。 [Lean 源码 · 用各算子范数的下界比较乘积和单项](/?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean&view=source&end=70#L69)

### L74 IsCuspKernel

记 $\|x\|_*=\prod_v\|x_v\|_{\mathrm{op}}$。阶数为 $B$ 的尖点核首先是连续可积的最小幂等核。另要求 $|e(x)|\|x\|_*^{B+1}$ 可积、$|e(x)|\|x\|_*^B$ 有界，并存在紧支撑连续函数 $\alpha$ 使 $\alpha*e=e$。 [Lean 源码 · 尖点核的矩、衰减和紧支撑卷积条件](/?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean&view=source&end=77#L72)

### L84 isCuspKernel_typeKernel

设秩为正。每个无穷位的 Harish-Chandra 参数各分量互异，属于$(|n|-1)/2+\mathbb Z$，且不同符号的分量相差至少 $500|n|^3+B$。单群引理给出 $e_v$ 的最小幂等性、$B+1$ 阶可积矩、$B$ 阶点态衰减，以及以 $x_v$ 的逆为参数的紧支撑左卷积函数。令 $e=\prod_v e_v$。连续性、取逆共轭和单位元处非零均逐位成立。用乘积测度将最小幂等卷积式分解为各位的卷积，即得全群的等式。带矩的绝对积分同样分解，为有限个有限积分的乘积。将各位的点态界相乘，得到全群的 $B$ 阶有界性。最后用上一条构造紧支撑的乘积函数，并分解其卷积积分，得到 $\alpha*e=e$。 [引用引理 · 单个实酉群的幂等核和紧支撑卷积](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean#l64-hcparamhaslargegapisidempotentkernel_dskernel "从这组定义或引理的第一条中文小节开始") · [引用引理 · 带幂可积矩](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FSchurOrthogonality.lean#l110-hcparamhaslargegapintegrable_norm_pow_smul_dskernel) · [引用引理 · 系数的点态衰减](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiDecay.lean#l52-norm_dscoeff_le_pow) · [Lean 源码 · 将单群的各条件组成乘积核](/?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean&view=source&end=92#L81)

### L94 Space.formRep_apply

形式表示由有限阿代尔群的右平移给出，所以在点 $g$ 的值就是原形式在 $g(1,k)$ 的值。 [Lean 源码 · 展开形式表示的求值](/?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean&view=source#L94)

### L96 Space.mem_levelSpace_formRep_iff

在形式空间中相等，等价于它们的底层函数逐点相等。用上一条的求值式，$y$ 被 $J$ 的每个元素固定，等价于 $y(g(1,k))=y(g)$ 对所有 $g$ 和 $k\in J$ 成立。后者就是具有水平 $J$。 [Lean 源码 · 将表示的固定性展开成逐点等式](/?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean&view=source&end=97#L96)

### L103 eventually_norm_realConv_sub_le

固定可积核 $\alpha$、开水平 $K$ 和 $\varepsilon>0$。由 $L^1$ 平移连续性，当 $u$ 充分接近单位元时，有 $\|\alpha(u^{-1}\cdot)-\alpha\|_1<\varepsilon$。有限分量 $a$ 则可限制在 $K$ 内。写 $z=(u,a)$，对保持水平 $K$ 的有界可测 $F$，作左 Haar 换元并移去右侧有限分量，得到

$$
(R(\alpha)F)(gz)-(R(\alpha)F)(g)
=\int\bigl[\alpha(u^{-1}x)-\alpha(x)\bigr]F(g(x,1))\,dx .
$$

如果只在方括号非零的点已知 $\|F(g(x,1))\|\le C$，零点处仍可用同一个乘积界。积分后的模长至多 $\varepsilon |C|$。该邻域由 $\alpha,K,\varepsilon$ 决定，所以对满足所给点态界的 $F,g$ 通用。 [Lean 源码 · 用 $L^1$ 平移邻域控制卷积差](/?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean&view=source&end=113#L103)

### L119 integral_mul_realConv

展开 $R(\alpha)F(j(z))$。由于 $j$ 可测，乘积被积函数 $c(z)\alpha(x)F(j(z)(x,1))$ 可测，其模长被 $\sup\|F\|\,|c(z)||\alpha(x)|$ 控制。由 $c,\alpha$ 可积和乘积积分定理，该上界可积。Fubini 交换两积分并提出 $\alpha(x)$，得到

$$
\int c(z)(R(\alpha)F)(j(z))\,d\nu(z)
=\int\alpha(x)\left[\int c(z)F(j(z)(x,1))\,d\nu(z)\right]dx .
$$

[Lean 源码 · 用有界因子保证 Fubini 可用](/?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean&view=source&end=122#L117)

### L124 realConv_realConv

先把两次卷积写成对 $x,z$ 的积分，其中 $F$ 的自变量为 $g(xaz,1)$。被积函数由 $F$ 的上界乘 $|\alpha(x)p(z)|$ 控制。固定 $x$ 作左 Haar 换元 $y=xaz$，然后交换次序，得到一次右卷积，核为 $y\mapsto\int\alpha(x)p((xa)^{-1}y)\,dx$。 [数学证明 · 卷积的换元和 Fubini](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean#l73-integral_conv) · [Lean 源码 · 对映射 $x\mapsto xa$ 应用卷积公式](/?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean&view=source&end=126#L124)

### L128 Space.petersson_realConv_right

在右卷积的 Fubini 等式中，令 $\nu$ 为商测度、$c=\overline{F'}$、$j$ 为恒等映射。$F'$ 有界而商测度有限，故 $c$ 可积。内层积分成为 $F'$ 和 $F(\cdot(x,1))$ 的 Petersson 配对，给出所需等式。 [Lean 源码 · 对 Petersson 积分使用 Fubini](/?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean&view=source&end=130#L128)

### L137 Space.isAutomorphic_realConv

设 $F$ 有界可测、左 $\Gamma$ 不变且具有开水平 $K$，$\alpha$ 可积。对卷积差应用上面的 $L^1$ 平移估计，令 $C=\sup\|F\|$，得到 $z\to1$ 时卷积在 $gz$ 处趋于 $g$ 处的值。左 $\Gamma$ 不变性逐点进入积分。由于 $K$ 与无穷群交换，右侧水平 $K$ 也保留。卷积的范数至多 $C\|\alpha\|_1$，所以它是有界可测的自守函数。 [Lean 源码 · 将卷积差估计用于连续性，再验证水平和有界性](/?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean&view=source&end=142#L134)

### L148 Space.exists_form_eq_realConv

取可积幂等核 $e$。由上一条，$R(e)F$ 自守且有界，保持水平 $K$。卷积复合公式和 $e*e=e$ 给出 $R(e)R(e)F=R(e)F$，故它是型为 $e$ 的形式。水平条件等价于在形式表示中被 $K$ 固定，于是以该函数构造所求水平空间元素。 [Lean 源码 · 用核的幂等性及水平等价构造形式](/?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean&view=source&end=151#L146)
