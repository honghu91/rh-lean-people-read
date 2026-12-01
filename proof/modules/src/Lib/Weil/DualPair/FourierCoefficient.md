# theta 提升的 Fourier 系数与稳定子周期

把沿源空间各向同性框架取得的混合系数记作 $f[\xi]$。先在适配标架中分开无穷与有限变量，再证明这些混合项可逐项积分。中心字符平均选出具有给定 Gram 矩阵的有理框架，Witt 定理把非退化情形化成一个稳定子周期。 [数学证明 · 源混合系数与 theta 求和](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l280-spacesplittinghassum_theta_sourceterm)

### L24 scaleIdele_ne_zero

无穷坐标的归一化尺度来自阿代尔单位，其在无穷位 $w$ 的取值仍为域中的单位，因此非零。 [Lean 源码 · 逐位保留尺度的可逆性](/?file=src%2FLib%2FWeil%2FDualPair%2FFourierCoefficient.lean&view=source&end=24#L24)

### L28 vacuumFactor

设分裂 $D$ 在点 $1$ 对基变换 $t$ 适配。真空切片公式给出一个非零常数 $c$，使切片等于 $c$ 乘指定的 Gaussian 因子再乘余空间真空。把选定的 $c$ 及其非零性合成 $\mathbb C^\times$ 的元素。 [适配真空的切片公式](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l615-spacesplittingisadaptedmixedterm_omega_vacelem) · [Lean 源码 · 取非零真空因子](/?file=src%2FLib%2FWeil%2FDualPair%2FFourierCoefficient.lean&view=source&end=28#L26)

### L32 eq_of_integrated_zeroTerm_eq

写 $I_0$ 为余空间的无穷积分作用，$Z$ 为零项，$P^\infty$ 为实真空投影。假设 $I_0(v,ZP^\infty f)=I_0(u,ZP^\infty f)$ 对全部 $f$ 成立。取 $f$ 为原真空，$ZP^\infty f$ 是余空间真空 $e_0$ 的非零倍数。线性消去该倍数，得 $I_0(v-u,e_0)=0$。取其自内积，实积分内积公式给出 $\langle v-u,v-u\rangle\langle e_0,e_0\rangle=0$。真空归一化与模型内积的正定性给出 $v=u$。 [Lean 源码 · 在真空处比较并取自内积](/?file=src%2FLib%2FWeil%2FDualPair%2FFourierCoefficient.lean&view=source&end=37#L32)

### L44 Space.Splitting.IsAdapted.mixedModel

适配标架的三个实列块是 $L=\operatorname{real}(l_Dt^{-*})$、$K=\operatorname{real}(k_Dt)$、$I=\operatorname{real}(\iota_D)$。对应坐标为 $\operatorname{real}(t^*l_D^\flat)$、$\operatorname{real}(t^{-1}k_D^\flat)$ 与余空间坐标。标架与坐标互逆的阿代尔恒等式取无穷分量，得到三块的实分解。

适配零项引理给出实 Fock 线性算子 $T$，使原空间先作无穷积分再取零项等于余空间以 $Tv$ 作无穷积分。于是把参数 $x$ 的实切片定义为 $T\varrho_\infty(Lx)$。通过余空间积分作用来检查切片的 Heisenberg 变换律，阿代尔混合公式在纯实参数上直接给出所需字符及位移。适配真空投影公式也给出真空切片的 Gaussian 规律。上一条允许在这些等式中约去余空间积分，故得到实混合模型的全部条件。 [数学证明 · 实零项算子的存在性](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l395-spacesplittingisadaptedexists_real_zeroterm) · [Lean 源码 · 构造实标架并验证切片公理](/?file=src%2FLib%2FWeil%2FDualPair%2FFourierCoefficient.lean&view=source&end=56#L42)

### L60 zeroTerm_integrated

实混合模型在零参数的切片就是所选算子 $T$，因为零位移为恒等。由其选取性质，

$$
Z(I(v,f))=I_0\bigl(\operatorname{slice}(0,v),Z(P^\infty f)\bigr).
$$

[数学证明 · 适配实混合模型的构造](#l44-spacesplittingisadaptedmixedmodel) · [Lean 源码 · 读取所选零项算子的性质](/?file=src%2FLib%2FWeil%2FDualPair%2FFourierCoefficient.lean&view=source&end=62#L58)

### L64 mixedTerm_integrated

写阿代尔参数 $x$ 为实归一化参数 $\operatorname{realCoord}(x)$ 合成的纯无穷向量，加上纯有限向量 $(0,x_f)$。沿 $l_Dt^{-*}$ 的两次 Heisenberg 位移的交叉配对为零。把纯实位移移到无穷积分的 $v$ 因子，把纯有限位移留在 $f$ 因子。再用零项公式，纯实位移变成参数 $\operatorname{realCoord}(x)$ 的实切片，纯有限位移和 $P^\infty$ 随余下数据进入相应的阿代尔混合项。 [数学证明 · 零项与实积分分解](#l60-zeroterm_integrated) · [Lean 源码 · 将位移按无穷和有限分量拆开](/?file=src%2FLib%2FWeil%2FDualPair%2FFourierCoefficient.lean&view=source&end=67#L64)

### L80 Space.Splitting.thetaTerm

固定源点 $g$ 和有理矩阵 $\xi$。用目标标架 $x_T$ 把 $\xi$ 化为标准坐标 $x_T^{-1}\xi$。把 Weil 作用后的数据 $\omega_{a,b}(g,h)f$ 在这一参数读出的源混合系数送入余空间 theta 泛函。记该函数为 $T_\xi(h)$。 [Lean 源码 · 定义有理框架对应的 theta 项](/?file=src%2FLib%2FWeil%2FDualPair%2FFourierCoefficient.lean&view=source&end=81#L78)

### L85 Space.Splitting.HasIntegrableTerms

对复值权重 $y$，要求非负函数 $h\mapsto\sum_{\xi\in M_{n',p}(E)}|T_\xi(h)y(h)|$ 在目标有理商上的积分有限。默认取 $y=1$。这正是对加权混合项先求和再积分所需的绝对可积条件。 [Lean 源码 · 对非负绝对值级数要求有限积分](/?file=src%2FLib%2FWeil%2FDualPair%2FFourierCoefficient.lean&view=source&end=86#L83)

### L91 Space.Splitting.thetaTerm_ratEmbed_mul

对目标有理酉元 $\gamma$，先作用于数据的群元可写成 $(1,\gamma)(g,h)$。源混合项的 Levi 公式取源 Levi 元为恒等，故只把参数左乘目标坐标下的 $\gamma^{-1}$，并在余空间数据留下 $\gamma$ 的 Weil 作用。初始参数来自 $\gamma\xi$，因此该逆作用把参数变回 $x_T^{-1}\xi$。余空间 theta 泛函在有理群作用下不变，得到 $T_{\gamma\xi}(\gamma h)=T_\xi(h)$。 [数学证明 · 源混合项的 Levi 公式](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l325-spacesplittingsourceterm_levi) · [Lean 源码 · 变换框架并消去有理群作用](/?file=src%2FLib%2FWeil%2FDualPair%2FFourierCoefficient.lean&view=source&end=94#L88)

### L98 Space.Splitting.exists_tsum_thetaTerm_le

固定 $g$。有理平移算子界给出 $\gamma$，使 $\|\omega_{a,b}(g,\gamma h)\|\le C_0\operatorname{ht}_T(h)^B$。用 L91 将 $T_\xi(h)$ 换成在 $\gamma h$ 处用 $\gamma\xi$ 取系数。$\xi\mapsto\gamma\xi$ 单射，随后向量化将每个矩阵变为 Hom 混合模型的有理索引。因此用余空间 theta 泛函的算子范数及混合项范数和的估计，得

$$
\sum_\xi|T_\xi(h)|
\le \|\Theta\|\,M\,\|\omega_{a,b}(g,\gamma h)f\|
\le C\|f\|\operatorname{ht}_T(h)^B .
$$

[数学证明 · 有理平移后的算子范数界](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean#l61-thetakernelexists_rat_norm_le_height) · [数学证明 · 混合项的范数和](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l592-spacesplittingtsum_enorm_mixedterm_le) · [Lean 源码 · 用单射重索引并代入估计](/?file=src%2FLib%2FWeil%2FDualPair%2FFourierCoefficient.lean&view=source&end=106#L96)

### L111 Space.Splitting.hasIntegrableTerms_integrated_name

设 $f=I(v,\operatorname{name}_P(\Psi)e)$，$P$ 与其共轭不交，$\Psi$ 在 $P$ 上为 Schwartz–Bruhat 函数，$v$ 的各阶矩有限。写 $C_0=(k_D,\iota_D)$，$C_g=g^{-1}x_S^{-1}C_0$。假设在 $\Psi(y)\ne0$ 处，$\operatorname{mat}(y)(C_g)_f$ 经到非零环的环同态后有右逆。要在 $[U(T)]$ 上积分所有混合项的绝对值，先固定任意有限索引集 $F$。给每个 $\xi\in F$ 选单位模 $u_\xi$ 使 $u_\xi T_\xi(h)=|T_\xi(h)|$。于是有限绝对值和可写为一个复线性泛函在 $\omega_{a,b}(g,h)f$ 上的值，其中

$$
\ell_F=\sum_{\xi\in F}u_\xi\,\Theta\circ
 \operatorname{sourceTerm}_{x_T^{-1}\xi}.
$$

L98 对任意数据成立，故 $\ell_F\circ\omega_{a,b}(g,h)$ 的范数至多 $C\operatorname{ht}_T(h)^B$，常数与 $F$ 和相位无关。 [Lean 源码 · 用单位模相位将有限绝对值和变成泛函值](/?file=src%2FLib%2FWeil%2FDualPair%2FFourierCoefficient.lean&view=source&end=124#L115)

对每个这样的泛函应用短向量衰减估计，取衰减阶 $N=0$、$\rho=1$。当目标高度大于 $2$ 时，取目标短非零各向同性列 $d$。源矩阵取 $C_0$ 的非零整数倍 $c$，预先清除 $(C_g)_f$ 的分母；其无穷坐标范数在固定源点统一有界。于是短列乘积满足所需的 $O(1/\operatorname{ht}_T(h))$ 界。

有理平移方向为 $z c^*J_S$。因 $c^*J_Sk_D=0$，源混合参数不变。源混合项位移公式中的余空间位移与字符参数均为有理量，故 theta 值不变。写 $d',c'$ 为移动坐标。对支撑点 $y$，$\operatorname{mat}(y)c'_f$ 的像有右逆，因为 $c$ 的非零整数倍因子在有限阿代尔中为单位。有理短列非零，故由矩阵非零引理得 $(d'_f)^*\operatorname{mat}(y)c'_f\ne0$。因此短向量衰减引理适用，给出有限绝对和的统一常数界。对 $F$ 取上确界，整个非负级数也有同一界。目标商测度有限，故其积分有限。 [右可逆时矩阵乘积非零](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean#l34-spacecoordmatrix_mul_ne_zero) · [数学证明 · 短向量衰减估计](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean#l80-exists_norm_name_le) · [数学证明 · 源混合项的位移公式](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l284-spacesplittingsourceterm_varrho) · [Lean 源码 · 核对短列、有理位移及支撑上的非消失](/?file=src%2FLib%2FWeil%2FDualPair%2FFourierCoefficient.lean&view=source&end=132#L125)

[Lean 源码](/?file=src%2FLib%2FWeil%2FDualPair%2FFourierCoefficient.lean&view=source&end=132#L111)

### L139 矩阵各列的作用

将 $m\times p$ 的矩阵读作由 $p$ 个 $m$ 维列组成的族，对每列分别施加给定的幺半群作用。把列族重新读成矩阵。单位元条件和结合律都逐列成立。 [Lean 源码 · 沿坐标换序等价搬运幺半群作用](/?file=src%2FLib%2FWeil%2FDualPair%2FFourierCoefficient.lean&view=source&end=140#L138)

### L147 Space.Splitting.centreCoeff_integral_eq_tsum

设 $y$ 连续，且混合项与 $y$ 的乘积满足 L85 的绝对可积条件。沿中心元 $z(M)$ 作用时，源侧混合公式给有理框架 $\xi$ 的 theta 项乘上

$$
\psi\!\left(\operatorname{tr}\bigl((-j\,\xi^*J_V\xi)M\bigr)\right).
$$

中心 Fourier 系数采用乘上 $\psi(\operatorname{tr}(j\beta M))$ 后取商平均的约定。展开 theta 的混合项级数，因中心作用只增加单位模因子，L85 的条件仍控制在 $V$ 有理商上的求和积分。这允许先逐项积分得到系数，然后对 $M$ 平均。对有理矩阵对偶族应用字符正交性，只有 $-j\,\xi^*J_V\xi+j\beta=0$ 的项保留。$j\ne0$，故完整系数等于

$$
\sum_{\xi:\,\xi^*J_V\xi=\beta}\int_{[U(V)]}T_\xi(h)y(h)\,dh .
$$

[中心 Fourier 系数的符号约定](/proof/notes?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean#l48-spacesplittingcentrecoeff) · [Lean 源码 · 对有理 Gram 矩阵应用字符正交性](/?file=src%2FLib%2FWeil%2FDualPair%2FFourierCoefficient.lean&view=source&end=158#L144)

### L166 Space.Splitting.centreCoeff_eq_integral_stabilizer

设 $\beta=\xi_0^*J_V\xi_0$ 可逆，$S$ 是固定 $\xi_0$ 的有理酉群在阿代尔群中的像，$y$ 连续且左有理不变。由 L91，$T_{\xi_0}(h)y(h)$ 左 $S$ 不变。若 $\xi^*J_V\xi=\beta$，则两框架都因 $\beta$ 可逆而左可逆。把 $\xi_0$ 的列线性送到 $\xi$ 的列，是其像之间的等距同构。Witt 延拓将其扩成一个有理酉元。反过来酉元保持 Gram，所以 L147 的索引集恰是 $\xi_0$ 的轨道。

对绝对可积的轨道级数应用商测度展开引理。它把所有框架项在整个有理群商上的积分之和合并成单项在稳定子商上的积分，并同时保证单项在该商上可积。于是该 Fourier 系数等于 $\int_{S\backslash U(V)(\mathbb A)}T_{\xi_0}(h)y(h)\,dh$。 [数学证明 · Fourier 系数选出同 Gram 轨道](#l147-spacesplittingcentrecoeff_integral_eq_tsum) · [按离散群轨道展开积分](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean#l132-integral_tsum_orbit) · [Lean 源码 · 用 Witt 延拓识别轨道与稳定子](/?file=src%2FLib%2FWeil%2FDualPair%2FFourierCoefficient.lean&view=source&end=175#L160)
