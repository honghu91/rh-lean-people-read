# 从最高权系数到全纯延拓与圆周平均

记 $J=\operatorname{diag}(\varepsilon)$，$o$ 为坐标次序，$u_\tau$ 为各位权重。这里的权重全纯性由矩阵域中的解析延拓给出。在可逆上三角矩阵 $b_\tau$ 右乘后，延拓在 $(h_\tau b_\tau)_\tau$ 的值是原系数 $F(h)$ 乘 $\prod_{\tau,i}(b_{\tau,ii})^{u_{\tau,i}}$。 [权重全纯性的定义](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean#l171-isholofweight)

上三角变换可逐个阈值主子式验证。 [数学证明 · 权重主子式的上三角乘法](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FMinorEquivariance.lean#l26-iskdominantweightminors_mul_borel)

### L23 lowerMask

对矩阵 $X$，只保留满足 $o_j<o_i$ 且两个坐标签名相同的项 $X_{ij}$，其余项取零。逐项操作给出连续复线性映射。 [Lean 源码 · 定义签名块内的严格下三角投影](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=23#L21)

### L27 lowerLiePart

令 $N$ 为 $X$ 的签名块内严格下三角部分加 $c$ 倍对角部分，定义 $L(X)=N-JN^*J$。共轭转置是实线性的，因此 $L$ 是连续实线性映射。 [Lean 源码 · 以三角投影和共轭转置构造 Lie 分量](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=28#L25)

### L30 lowerLiePart_mem_unitaryLie

代入 $L=N-JN^*J$ 并用 $J^*=J$、$J^2=I$。有 $L^*J=N^*J-JN$，$JL=JN-N^*J$，两者之和为零。因此 $L$ 在 $U(J)$ 的 Lie 代数中。 [Lean 源码 · 将 Lie 代数条件展开并消去两项](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=31#L30)

### L33 exists_borel_chart

设实线性 $L$ 与映射 $E$ 满足 $E(0)=I$、$dE_0=I$ 且在 $0$ 严格可微。假设 $E(LZ)$ 始终按指定签名分块，并且 $LZ$ 与 $Z$ 有相同的块内严格下三角部分。定义

$$
G(Z)=E(LZ)\big(I+(I-L)Z\big).
$$

乘积法则给出 $G(0)=I$ 与 $dG_0=L+(I-L)=I$，并保持严格可微性。由实逆函数定理，在单位矩阵附近有局部逆 $\psi$，满足 $\psi(I)=0$、$d\psi_I=I$。

若 $y$ 在此邻域且按指定签名分块，取 $Z=\psi(y)$，于是 $y=a b$，其中 $a=E(LZ)$、$b=I+(I-L)Z$。两因子在单位元附近可逆。由 $b=a^{-1}y$ 知 $b$ 也分块，而 $L$ 的下三角条件使 $b$ 的块内下三角项全为零，所以 $b$ 是可逆上三角矩阵。 [Lean 源码 · 对乘积参数化使用局部逆，再核对两因子的矩阵形状](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=44#L33)

### L52 hasFDerivAt_of_rays

设 $D(Z)$ 是连续变化的复线性算子，且对每个方向 $Z$，实曲线 $t\mapsto f(tZ)$ 的导数等于 $D(tZ)Z$。Banach 值微积分基本定理给出

$$
f(Z)-f(0)-D(0)Z=\int_0^1(D(tZ)-D(0))Z\,dt.
$$

右侧范数至多为 $\|Z\|\sup_{0\le t\le1}\|D(tZ)-D(0)\|$。因 $tZ$ 一致趋于零，后一个因子趋于零。于是 $D(0)$ 是 $f$ 在零点的复 Fréchet 导数。 [Lean 源码 · 沿线段积分并由导数连续性控制余项](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=56#L49)

### L58 continuous_weightMinors

权重主子式在行列式非零处解析，因此在这些点连续。若 $f$ 连续且处处可逆，逐点复合可知 $x\mapsto m_w(f(x))$ 连续。 [数学证明 · 权重主子式在可逆矩阵上的解析性](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean#l42-analyticat_weightminors) · [Lean 源码 · 在每点复合权重主子式和连续矩阵映射](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=60#L58)

### L62 kTypeNormSq_pos

紧群上的 $|m_w(k)|^2$ 连续非负，故对 Haar 概率测度可积。它在单位元等于 $1$，所以在一个非空开邻域内有严格正的下界。Haar 测度给这样的邻域正质量，平方积分因此严格正。 [Lean 源码 · 用单位值和连续性证明紧群平方范数正](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=64#L62)

### L66 isBorelMatrix_diagonal

对角矩阵 $\operatorname{diag}(s^{o_i})$ 对任意次序都上三角。因 $s$ 为单位圆值，每个对角项非零，故行列式非零。 [Lean 源码 · 验证对角环面落在可逆上三角矩阵中](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=66#L66)

### L68 exists_analytic_path

若分块标签全相同，任意符号酉元 $g$ 可写为 $\exp_U X\,\exp_U Y$，故取 $c(t)=\exp_U(tX)\exp_U(tY)$。若分块标签等于 $\varepsilon$，则已分块的 $g$ 属于最大紧群，有分块 Lie 代数对数 $X$，取 $c(t)=\exp_U(tX)$。后一路径一直与相同的签名矩阵交换。两种曲线都实解析，从 $I$ 到 $g$，并始终保持所需分块。 [数学证明 · 紧群对数与两个指数的分解](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean#l230-exists_expu_eq_maxcompactu) · [Lean 源码 · 在两种分块条件下构造解析曲线](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=74#L68)

### L76 IsHolOfWeight.continuous

在全纯权重延拓的定义里取上三角因子为 $I$。延拓在每个酉点解析，且在那里等于 $F$。将延拓的连续性限制到酉群，得到 $F$ 连续。 [Lean 源码 · 将局部解析延拓限制回群上](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=78#L76)

### L80 IsHolOfWeight.apply_mul_diagTorus

令 $d=\operatorname{diag}(t_i)$，各 $t_i$ 位于单位圆。$d$ 既是酉元又是可逆上三角矩阵。在 $hd$ 处用延拓的两个分解 $h\cdot d$ 与 $(hd)\cdot I$，得

$$
F(hd)=\left(\prod_{\tau,i} t_i^{u_{\tau,i}}\right)F(h).
$$

[Lean 源码 · 用同一矩阵点的两种分解得到右环面变换](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=82#L80)

### L86 isHolOfWeight_weightMinors

设 $a$ 可逆，每个位的权重在给定的签名块内按 $o$ 非增。取矩阵延拓 $z\mapsto\prod_\tau m_{u_\tau}(a z_\tau)$。因为 $a,h_\tau,b_\tau$ 都可逆，该延拓在 $z_\tau=h_\tau b_\tau$ 处解析。对分块的可逆上三角 $b_\tau$，权重主子式的三角乘法给出 $m_{u_\tau}(a h_\tau b_\tau)=m_{u_\tau}(a h_\tau)\prod_i b_{\tau,ii}^{u_{\tau,i}}$。乘过各位即是所需变换式。 [引用引理 · 权重主子式的上三角乘法](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FMinorEquivariance.lean#l26-iskdominantweightminors_mul_borel) · [Lean 源码 · 直接以矩阵主子式乘积构造解析延拓](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=89#L86)

### L91 IsBorelMatrix.exists_eq_diagonal_exp

设 $t\in U(J)$ 且 $t$ 按单射次序 $o$ 为上三角。它的逆还上三角，而 $t^{-1}=Jt^*J$ 是下三角，故逆与 $t$ 都为对角。酉条件说明各对角项模为 $1$，取其实辐角 $\theta_i$，即有 $t_{ii}=e^{i\theta_i}$。 [Lean 源码 · 由逆矩阵两种三角性得到对角指数](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=94#L91)

### L99 HCParam.IsKHighest.isHolOfWeight_coeffMap

设各位有连续系数映射 $C_\tau(h)$，沿实指数曲线 $h\exp_U(tY)$ 的导数由 Lie 代数作用 $\rho_\tau(Y)$ 给出。令 $v_\tau$ 为相对于 $-o$ 的块内最高权向量，权重为 $u_\tau$。于是同一块内的严格上三角矩阵单位在 $v_\tau$ 上作用为零，对角单位按 $u_{\tau,i}$ 作用。因而对块内上三角 $Z$，$\rho_\tau(Z)v_\tau=(\sum_i u_{\tau,i}Z_{ii})v_\tau$。 [Lean 源码 · 从最高权条件读取任意上三角方向的作用](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=105#L96)

对单个位，将矩阵的指定块对角部分写成 $h b$，其中 $h\in U(J)$、$b$ 可逆上三角，且两者都按指定签名分块。试定义延拓为 $G(hb)=\chi_u(b)C(h)v$，其中 $\chi_u(b)=\prod_i b_{ii}^{u_i}$。如果 $h b=h'b'$，则 $h^{-1}h'=b(b')^{-1}$ 同时酉且上三角，由 L91 是对角指数 $\exp_U Y$。沿此对角指数，系数的导数是系数乘 $i\sum_i\theta_i u_i$。解这条标量常系数微分方程，得 $C(h\exp_U Y)v=\chi_u(\exp_U Y)C(h)v$。结合上三角对角角色的乘法性，两种分解定义同一值。 [Lean 源码 · 两个分解相差对角环面，沿其指数解出权重因子](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=118#L106)

在已有分解 $h b$ 的点附近，先左乘 $h^{-1}$、右乘 $b^{-1}$ 并取指定块部分，将该点送到 $I$。用 L33 的局部逆 $\psi$，此处取 $E=\exp$ 和 $L(Z)=N-JN^*J$，$N$ 是块内严格下三角部分。$L$ 的对角为零。于是局部表达由上三角的对角角色和 $Z\mapsto C(h\exp_U L(Z))v$ 组成，并在最后代入 $Z=\psi(\cdot)$。

沿 $tZ$ 微分该系数时，严格上三角项 $-JN^*J$ 在 $v$ 上为零。剩下作用 $\rho(N)v$ 对 $Z$ 复线性，系数算子连续变化。由 L52 得系数因子在 $Z=0$ 复可微。对角角色是非零坐标整数幂的乘积，亦复可微。实逆函数定理给出 $\psi$ 在 $I$ 的导数为恒等映射。恒等映射复线性，同一余项估计即给复可微性。故 $G$ 在所有可分解点及其邻域复可微。对各位的这些值施加连续多线性泛函，得标量映射在所需邻域复可微，因而解析。其在 $hb$ 的取值由构造给出正确权重。

[数学证明 · 有限维复可微推出解析](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean#l63-analyticat_of_eventually_differentiable) · [Lean 源码 · 在三角局部坐标证明复可微，再对各位系数取多线性组合](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=141#L119)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=141#L99)

### L146 eventually_exists_torus_entire_factor

对单位元附近的指定分块矩阵 $x$，用 L33，取 $E(Z)=I+Z$、$L$ 为严格下三角投影，得 $x=(I+N)b$，其中 $N$ 严格下三角且分块，$b$ 可逆上三角且分块。由三角权重主子式公式，$m_w(x)=\chi_w(b)$，因为 $I+N$ 的每个主子式均为 $1$。

令 $d(s)=\operatorname{diag}(s^{o_i})$。当 $s\ne0$，$A(s)=d(s)(I+N)d(s)^{-1}$。它的非对角项为 $s^{o_i-o_j}N_{ij}$，有非零 $N_{ij}$ 时指数严格正。因此 $A(s)$ 整体为多项式矩阵，延到 $s=0$ 后有 $A(0)=I$。当 $x$ 足够接近 $I$，$N$ 足够小，使 $|s|\le1$ 时整个 $A(s)$ 落入预先指定的单位元邻域。对 $|s|=1$，分解为 $d(s)x=A(s)d(s)b$。 [Lean 源码 · 从下上三角分解构造整矩阵曲线并统一控制闭圆盘](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=162#L143)

### L167 IsHolOfWeight.circle_mean_weightMinors

设坐标次序是单射，分块标签全相同或等于酉群的符号函数，各位权重对该分块占优。设 $F$ 有权重全纯延拓 $F'$，$q$ 在闭单位圆盘的邻域解析。令 $c_\tau(t)$ 是 L68 从 $I$ 到指定分块矩阵 $g_\tau$ 的实解析曲线，始终保持分块。写 $d(s)=\operatorname{diag}(s^{o_i})$、$\chi_u(d(s))=\prod_{\tau,i}s^{o_i u_{\tau,i}}$。以下 $ds$ 表示单位圆上的 Haar 概率测度。要证明

$$
\int_{|s|=1} F(d(s)g)\chi_u(d(s))^{-1}q(s)\,ds
=q(0)F(1)\prod_\tau m_{u_\tau}(g_\tau).
$$

先把 $g$ 换成 $c(t)$。对 $t$ 近零，用 L146 写 $d(s)c_\tau(t)=A_\tau(s)d(s)b_\tau$，可要求闭圆盘上的各 $A_\tau(s)$ 落在 $F'$ 的解析邻域内。于圆周上，从酉点 $d(s)c_\tau(t)$ 右乘上三角逆 $(d(s)b_\tau)^{-1}$ 得 $A_\tau(s)$。权重延拓的变换式遂给出

$$
F(d(s)c(t))\chi_u(d(s))^{-1}
=F'\big((A_\tau(s))_\tau\big)\prod_\tau\chi_{u_\tau}(b_\tau).
$$

右侧乘 $q(s)$，再取圆周平均。解析函数的平均等于零点值，$A_\tau(0)=I$，且 $\chi_{u_\tau}(b_\tau)=m_{u_\tau}(c_\tau(t))$，故在 $t=0$ 附近得到目标等式。 [数学证明 · 对解析函数取单位圆周平均](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean#l161-integral_tocircle) · [Lean 源码 · 在单位元附近经整因子分解使用圆周平均](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=189#L181)

最后，两侧作为 $t$ 的函数在实线上都实解析。右侧由权重主子式的解析性和 $c(t)$ 的实解析性得到。左侧在每个 $t$ 附近以 $F'(d(s)c(t))$ 表示，圆周是紧参数集，延拓对每个圆周点的局部解析性可通过解析族积分传给圆周平均。实解析函数在连通实线上由任一开区间确定，故等式延伸到 $t=1$，即所需的 $g$。 [数学证明 · 紧参数解析族的积分仍解析](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean#l22-isanalyticfamilyanalyticat_integral) · [Lean 源码 · 用沿实解析曲线的恒等定理延拓到任意点](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=183#L172)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=189#L167)

### L191 IsHolOfWeight.integral_mul_conj_weightMinors

在最大紧群 $K$ 上，以归一化 Haar 测度积分连续函数 $F(k)\overline{m_w(k)}$。插入保持测度的左环面作用并先取圆周平均。$m_w(d(s)k)=\chi_w(d(s))m_w(k)$，其共轭因子提供 $\chi_w(d(s))^{-1}$。用 L167 在单个位取 $q=1$，得到圆周平均为 $F(1)|m_w(k)|^2$。全群积分遂等于 $F(1)\|m_w\|_{L^2(K)}^2$。 [数学证明 · 先取保测圆周平均再作全群积分](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean#l153-integral_eq_of_circle_mean) · [Lean 源码 · 将紧群积分化成平方范数乘单位值](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean&view=source&end=197#L191)
