# Hermitian 二次曲面上的测度分解

设 $A$ 是带对合与 Haar 测度的局部环，$\bar x$ 表示对合。记 $\nu$ 为斜元群上的 Haar 测度，$\delta$ 为斜单位，$\tau+\bar\tau=1$。下文给出双曲平面上的平直坐标，并证明其曲面测度在目标水平上连续且恰好分解环境体积。 [数学证明 · 分解公式如何用于有限位零曲面的体积估计](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean#l234-integralplacequadricmeasure_cone_le)

## 归一化与基本换元

### L11 TraceOne

在带对合的环中选一个元素 $\tau$，使 $\tau+\bar\tau=1$。后面的坐标公式用它为自伴元素选定一个迹原像。 [Lean 源码 · 迹一元与它满足的等式](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=11#L10)

### L13 特征零域的迹一元

在特征零域中，取 $\tau=1/2$。对合固定有理数，所以 $\tau+\bar\tau=1$。 [Lean 源码 · 取固定的有理数 $1/2$](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source#L13)

### L21 Place

这里的局部数据要求 $A$ 是局部紧 Polish 拓扑环，带连续对合和 Borel 加法 Haar 测度。除迹一元 $\tau$ 外，选斜单位 $\delta$、斜元群测度 $\nu$、连续的单位模加性特征 $\psi$ 和可测乘法模数 $\operatorname{md}$。要求斜坐标分解

$$
(b,a)\longmapsto \tau\delta^{-1}b+a
$$

将 $\nu\times\nu$ 推为 $A$ 的体积。矩阵 $M$ 的行列式为单位时，乘向量的 Haar 推前因子为 $\operatorname{md}(\det M)^{-1}$，且模数在取负和取共轭下保持。还要求几乎每个标量为单位，并存在局部可积 $g$，使对单位 $t$ 有 $\operatorname{md}(t)^{-1}\le|g(t)|^2$。最后的 Plancherel 条件要求一个连续可积的非负权，在零点取一，其 Fourier 变换的绝对积分由常数 $c$ 控制。 [Lean 源码 · 局部拓扑、测度、模数和特征的完整条件](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=36#L18)

### L43 skewPart

取 $\operatorname{skewPart}(x)=x-\bar x$。应用对合后得到 $\bar x-x$，正是原值的负元，故它属于斜元群。 [Lean 源码 · 用 $x-\bar x$ 构造斜元](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=43#L42)

### L45 isClosed_skewAdjoint

斜元群由连续映射 $x\mapsto\bar x$ 与 $x\mapsto-x$ 的等值条件刻画。环境为 Hausdorff 空间，因此该等值集闭。 [Lean 源码 · 连续映射的等值集为闭集](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=46#L45)

### L48 斜元群的 Polish 结构

斜元群是 Polish 空间的闭子空间，因而继承可分且可完全度量的拓扑。 [Lean 源码 · 从闭子空间继承 Polish 结构](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source#L48)

### L50 斜元群的局部紧性

在局部紧环境中，把一点的紧邻域与闭的斜元群相交，得到斜元群中该点的紧邻域。因此斜元群局部紧。 [Lean 源码 · 闭子空间继承局部紧性](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=51#L50)

### L58 measurableEmbedding_units_val

单位带有由元素与逆组成的拓扑，可实现为 $A\times A$ 中乘积等于一的闭子空间。其底层元素映射到 $A$ 连续且单射。两个空间都是标准 Borel 空间，所以该映射是可测嵌入。 [Lean 源码 · 从连续单射得到单位的可测嵌入](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=59#L58)

### L61 measurable_inverse

单位集是上述可测嵌入的像。在这部分，取逆为连续的单位群运算。其余部分的全定义逆取常值零，所以整个映射可测。 [Lean 源码 · 将单位上的连续取逆作可测延拓](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=62#L61)

### L64 lintegral_eq_mul_lintegral_map

若 $f_*\zeta=c^{-1}\zeta$ 且 $c$ 有限正，则对任意非负 $g$，$\int g\,d(f_*\zeta)=c^{-1}\int g\,d\zeta$。乘回 $c$，便得到所述换元式。 [Lean 源码 · 乘回有限正的测度比例](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=65#L64)

### L67 lintegral_congr_of_ae_imp

若性质 $P$ 几乎处处成立，且 $P$ 蕴含 $f=g$，则两个函数几乎处处相等。非负积分只依赖几乎处处等价类，故积分相等。 [Lean 源码 · 将几乎处处成立的前提转成积分合同](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=68#L67)

### L70 lintegral_le_of_ae_imp

若 $P$ 几乎处处成立且蕴含 $f\le g$，应用非负积分的几乎处处单调性，即得 $\int^- f\le\int^-g$。 [Lean 源码 · 将逐点蕴含送入非负积分单调性](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=71#L70)

### L77 continuous_lintegral_and_lt_top

设 $F(x,y)$ 联合连续、取非负有限值，且在 $y$ 离开固定紧集 $K$ 时为零。对固定 $x$，$F(x,\cdot)$ 在 $K$ 上有界，而 $K$ 测度有限，所以积分有限。对任意基点 $x_0$，联合连续与 $K$ 紧保证 $F(x,y)$ 在 $x$ 到 $x_0$ 时关于 $y\in K$ 一致趋于 $F(x_0,y)$。乘以有限的 $\zeta(K)$ 即可控制积分差，故积分连续。 [Lean 源码 · 应用固定紧支撑的积分连续性](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=82#L74)

### L86 measurePreserving_sumElim

将两个有限指标向量接到不交并指标上，只是重排独立坐标。按有限积 Haar 测度，每个坐标仍取同一份测度，因此这种拼接保测。 [Lean 源码 · 用不交并指标的乘积测度同构](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=87#L84)

### L89 measurable_sumElim_pair

上一步的拼接是保测映射，因而也可测。 [Lean 源码 · 从保测性取出可测性](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=90#L89)

### L92 measurePreserving_pair_sumElim

先把两个标量看成双坐标向量，再在前面添到另一个向量。这是乘积重结合、双坐标识别与上一拼接的复合，各步均保持乘积测度。 [Lean 源码 · 复合三次保测的坐标变换](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=94#L92)

### L98 planeSumGram

在给定形式 $T$ 前增添一个双曲平面。新 Gram 矩阵为 $\operatorname{diag}(\begin{pmatrix}0&1\\1&0\end{pmatrix},T)$。 [Lean 源码 · 将双曲平面作为一块加到给定形式前](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=98#L96)

### L100 酉群的 Borel 空间结构

酉群沿矩阵条件嵌入矩阵单位群，采用相应子空间拓扑及 Borel 可测结构，因此得到相容的 Borel 实例。 [Lean 源码 · 推得酉群的 Borel 结构](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source#L100)

### L106 斜元 Haar 测度的 σ 有限性

斜元群局部紧且第二可数，故为可数个紧集的并。Haar 测度在紧集上有限，因而 $\sigma$ 有限。 [Lean 源码 · 推得斜元群 Haar 测度 σ 有限](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source#L106)

## 平直坐标和斜元 Haar 缩放

### L118 Place.flatChart

给定斜元 $b$，令 $\Gamma=\delta^{-1}b$，它是自伴元素。对标量 $t$、向量 $w$ 和斜元 $a$，令 $q_T(w)=w^*Tw$。在新增双曲平面和剩余空间上取坐标

$$
\Phi_b(t,w,a)=
\bigl(\bar t^{-1}\tau(\Gamma-q_T(w))+ta,\ t,\ w\bigr).
$$

这是 $t$ 可逆时的平直坐标。源码以全定义的标量逆给出这个映射在整个参数空间上的值。 [Lean 源码 · 在一次坐标上解二次水平条件](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=119#L116)

### L123 Place.quadricMeasure

把 $(t,w)$ 的环境乘积 Haar 测度与 $a$ 的斜 Haar 测度相乘，再沿 $\Phi_b$ 推到向量空间，得到斜参数 $b$ 对应的曲面测度。 [Lean 源码 · 将自由坐标测度推到平直曲面](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=123#L121)

### L127 Place.IsDisintegration

测度族 $\lambda_b$ 是关于形式 $q(v)=v^*Jv$ 的分解，要求对每个连续紧支撑非负函数 $f$，$b\mapsto\int f\,d\lambda_b$ 有限且连续。此外，对任意非负可测 $F$，

$$
\int F(q(v),v)\,d\mu(v)
=\int\!\int F(\delta^{-1}b,v)\,d\lambda_b(v)\,d\nu(b).
$$

[Lean 源码 · 连续测试积分和全空间的分解积分等式](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=131#L125)

### L133 Place.measurePreserving_mulVec

若 $\overline{\det T}\det T=1$，则 $\det T$ 为单位。模数乘法性及其共轭不变性给出 $\operatorname{md}(\det T)^2=1$，所以 $\operatorname{md}(\det T)=1$。由矩阵乘法的 Haar 公式，乘 $T$ 保测。 [Lean 源码 · 用行列式的单位模条件消去 Haar 缩放](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=135#L133)

### L139 Place.md_inv

对单位 $u$，乘法性给出 $\operatorname{md}(u)\operatorname{md}(u^{-1})=1$，所以两个模数互为倒数。 [Lean 源码 · 用单位的逆式计算模数](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source#L139)

### L141 Place.md_ne_zero_and_ne_top

$\operatorname{md}(u)$ 是扩展非负实数乘法群的单位。这样的元素有限且严格为正，由单位条件即得这两个界。 [Lean 源码 · 用扩展非负实数的单位条件](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source#L141)

### L143 Place.map_mul_volume

把单个标量坐标识别为一维向量。乘 $u$ 对应一阶矩阵 $[u]$，行列式为 $u$，故 Haar 推前因子为 $\operatorname{md}(u)^{-1}$。 [Lean 源码 · 将矩阵乘法的 Haar 公式用于一维](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=146#L143)

### L148 Place.star_skewUnit_inv

由 $\bar\delta=-\delta$，取逆得到 $\overline{\delta^{-1}}=(-\delta)^{-1}=-\delta^{-1}$。 [Lean 源码 · 对斜单位的共轭等式取逆](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=149#L148)

### L153 Place.map_skewMeasure_mul_unit

设 $u$ 为自伴单位。乘 $u$ 保持斜元群，其对 $\nu$ 的推前是某个正比例 $c_u\nu$。斜分解 $(b,a)\mapsto\tau\delta^{-1}b+a$ 与同时乘 $u$ 交换，又将 $\nu\times\nu$ 推成 $A$ 的 Haar 测度。因此在环境空间上，乘 $u$ 的比例既是 $c_u^2$，又是 $\operatorname{md}(u)^{-1}$。取正平方根得 $c_u=\operatorname{md}(u)^{-1/2}$。公式中的斜投影确实等于乘 $u$，因为对斜元 $b$ 有 $\tau ub-\overline{\tau ub}=(\tau+\bar\tau)ub=ub$。 [Lean 源码 · 由两个斜因子的乘积缩放求出单个因子的平方根](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=160#L151)

### L162 Place.measurable_flatChart

平直坐标由取坐标、共轭、全定义逆、加法和乘法复合而成。其中逆由 L61 可测，其余运算连续，故整个坐标图可测。 [Lean 源码 · 展开平直图并验证可测性](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=163#L162)

### L166 Place.skewUnitMul

若 $\Gamma=\bar\Gamma$，则 $\overline{\delta\Gamma}=-\delta\Gamma$，所以 $\delta\Gamma$ 给出相应斜参数。 [Lean 源码 · 用斜单位将自伴元素送入斜元群](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=168#L165)

### L170 Place.form_flatChart

设 $T=T^*$ 且 $t$ 可逆。记平直图的第一坐标为 $\xi$，则

$$
\bar t\,\xi=\tau(\Gamma-q_T(w))+\bar t t a.
$$

将它与其共轭相加，斜元 $a$ 的贡献抵消，$\tau+\bar\tau=1$ 使结果等于 $\Gamma-q_T(w)$。再加剩余形式 $q_T(w)$，得到完整向量的二次值恰为 $\Gamma=\delta^{-1}b$。 [Lean 源码 · 将平直坐标代入双曲平面的二次式](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=172#L170)

### L176 Place.skewMeasure_le_of_sub_mem

设 $S$ 是斜元的集合，对 $S\times S$ 中任意两点之差，先用斜分解再乘 $u$ 后所得元素都在 $C$ 内。若 $S$ 非空，固定 $S\times S$ 中一点作平移，得到 $S\times S$ 包含在该复合映射的 $C$ 原像的一个平移内。故

$$
\nu(S)^2\le \operatorname{md}(u)^{-1}\operatorname{vol}(C)\le x^2.
$$

第一步用了斜分解保测和乘 $u$ 的 Haar 缩放。取非负平方根得到 $\nu(S)\le x$，空集也满足。 [Lean 源码 · 用差集包含和乘积测度估计斜元集合](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=180#L174)

## 测度分解的唯一性与存在性

### L182 Place.IsDisintegration.finite_on_compacts

对任一紧集 $K$，可取连续紧支撑非负函数 $f$ 在 $K$ 上至少为一。分解的连续测试条件保证 $\int f\,d\lambda_b$ 有限，因此 $\lambda_b(K)$ 有限。 [Lean 源码 · 用连续紧支撑函数控制紧集的测度](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=185#L182)

### L189 Place.IsDisintegration.unique

设 $\lambda_b,\lambda'_b$ 都分解同一测度。固定连续紧支撑非负 $f$，记 $I(b)=\int f\,d\lambda_b$ 与 $I'(b)=\int f\,d\lambda'_b$。对任意可测参数集 $C$，将它视为斜元群在 $A$ 中的可测像。分解恒等式应用于测试函数 $F(q,v)=1_C(\delta q)f(v)$，给出 $\int_C I\,d\nu=\int_C I'\,d\nu$。因 $\nu$ 是 $\sigma$ 有限 Haar 测度，得 $I=I'$ 几乎处处。二者连续，且 $\nu$ 对非空开集为正，所以该等式处处成立。最后各 $\lambda_b,\lambda'_b$ 在紧集上有限，连续紧支撑非负函数的积分确定测度，故对每个 $b$ 有 $\lambda_b=\lambda'_b$。 [Lean 源码 · 先对参数集取积分得到几乎处处相等，再用连续性和测试函数确定测度](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=197#L187)

### L199 Place.IsDisintegration.map

设矩阵 $M$ 有左逆 $L$，且 $M^*JM=T$。于是 $v\mapsto Mv$ 是闭嵌入，逆在像上由 $L$ 给出，并满足 $(Mv)^*J(Mv)=v^*Tv$。对目标空间的连续紧支撑测试函数，拉回后仍连续紧支撑，因此推前的测度族保持参数连续性及有限性。把原分解公式中的向量换为 $Mv$，利用二次值相同，即得到推前族的分解恒等式。 [Lean 源码 · 由左逆取得闭嵌入并把两项分解条件沿矩阵推前](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=206#L199)

### L210 Place.isDisintegration_quadricMeasure

设 $T$ Hermitian。记 $q_T(w)=w^*Tw$，$\lambda_b=(\Phi_b)_*(dt\,dw\,d\nu(a))$。证明需要验证曲面测试积分的连续性及分解积分等式。 [Lean 源码 · 平直曲面测度族的待证分解条件](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=214#L208)

**对固定 $t,w$ 找到紧支撑。** 给定连续紧支撑非负 $f$，令 $K$ 为其支撑。固定单位 $t$ 与向量 $w$。当 $\Phi_b(t,w,a)=(\xi,t,w)\in K$ 时，

$$
a=\operatorname{skewPart}(\bar\tau\,t^{-1}\xi).
$$

这是因为 $t^{-1}\xi=\tau(t\bar t)^{-1}(\Gamma-q_T(w))+a$，乘 $\bar\tau$ 后第一项自伴，第二项的斜部为 $a$。所以 $a$ 落在 $K$ 第一坐标投影的固定连续像中，这个集合紧且与 $b$ 无关。逐点积分 $\int f(\Phi_b(t,w,a))\,d\nu(a)$ 因此是 $b$ 的连续函数。 [Lean 源码 · 用斜部公式从支撑中的第一坐标恢复 $a$](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=227#L222)

**给再次积分找统一可积上界。** 记 $K_0$ 为 $K$ 的第一坐标投影。若两个斜坐标都给出 $K$ 中的点，乘 $t$ 后的坐标之差属于 $K_0-K_0$。因此对此斜坐标集合使用 L176，可取紧集 $C=\tau\delta^{-1}(K_0-K_0)+(K_0-K_0)$，得到其斜测度至多 $\sqrt{\operatorname{vol}(C)/\operatorname{md}(t)}$。由局部数据，这又至多 $\sqrt{\operatorname{vol}(C)}|g(t)|$，其中 $g$ 局部可积。$t,w$ 还必须各自落在 $K$ 的紧投影中。故内层积分被一个与 $b$ 无关的可积函数控制。几乎每个 $t$ 可逆，所以支配收敛适用，得到 $\int f\,d\lambda_b$ 有限且连续。 [Lean 源码 · 用差集的紧上界和局部可积模数界建立支配](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=232#L215)

**分解全空间积分。** 对固定的 $t$ 可逆及 $w$，令 $b'=(t\bar t)^{-1}b$。平直图第一坐标为

$$
\xi=t(\tau\delta^{-1}b'+a)-\bar t^{-1}\tau q_T(w).
$$

$b\mapsto b'$ 在斜测度上的推前因子是 $\operatorname{md}(t)$。将 $(b',a)$ 作斜分解得到 $A$ 上的 Haar 测度，接着乘 $t$ 的推前因子为 $\operatorname{md}(t)^{-1}$。两个因子抵消，末尾的平移也保测。因此 $(b,a)\mapsto\xi$ 将斜测度的乘积推成 $\xi$ 的环境 Haar 测度。由 L170，二次值就是 $\delta^{-1}b$。对 $t,w$ 作乘积积分，忽略非单位 $t$ 的零测集，得到分解积分等式。 [Lean 源码 · 用斜分解换元及两个相反的 Haar 因子完成积分分解](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=242#L233)

[Lean 源码](/?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean&view=source&end=242#L210)
