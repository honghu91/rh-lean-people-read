# 沿各向同性直线的常数项与轨道展开

设 $A:W'\leadsto W$ 是源空间的一条各向同性直线分裂，$X:V'\leadsto V$ 是目标侧的一条各向同性直线分裂。用 $n_A(y,z)$ 表示 $\operatorname{lineRadical}$ 给出的源幺幂元。中心平均选出各向同性向量。去掉零向量后，非零向量按生成的直线分组，所有各向同性直线构成一个有理酉群轨道。 [数学证明 · 双线混合系数](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean#l165-lineterm)

### L20 radicalMeasure

在列参数 $y$ 上取 $\mathbb A_E^{\dim W}/E^{\dim W}$ 的不变概率测度，在中心参数 $z$ 上取 $\mathbb A_E/E$ 的不变概率测度。$\operatorname{radicalMeasure}$ 是这两个商测度的乘积，用来沿 $n_A(y,z)$ 取常数项。 [Lean 源码 · 定义两个有理格商测度的乘积](/?file=src%2FLib%2FSiegelWeil%2FTower%2FConstantTerm.lean&view=source&end=20#L18)

### L24 constTermAt

给定目标端有理列 $x$ 与原数据 $f$。若 $x^*J_Vx=0$，在 $n_A(y,0)$ 处取由 $x$ 标记的 theta 混合项，再对 $y$ 在列参数的有理商上取平均。若 $x^*J_Vx\ne0$，定义该项为零。下面说明这恰是两参数常数项中 $x$ 所贡献的部分。 [数学证明 · 有理列标记的 theta 混合项](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FFourierCoefficient.lean#l80-spacesplittingthetaterm) · [Lean 源码 · 各向同性列与其他列的定义](/?file=src%2FLib%2FSiegelWeil%2FTower%2FConstantTerm.lean&view=source&end=25#L22)

### L31 constTermAt_eq_integral

把目标有理列 $x$ 写成标准坐标 $\tilde x=x_V^{-1}x$。源分裂的幺幂作用公式告诉我们，$n_A(y,z)$ 下的混合项等于 $z=0$ 处的混合项乘中心字符。由于直线坐标把中心参数送到 $2z$，原公式中的 $1/2$ 消去。又有 $\tilde x^*\varepsilon_V\tilde x=x^*J_Vx$，故该字符为 $\psi(\operatorname{tr}(z\,x^*J_Vx))$。它在中心参数商上的平均等于 $1$ 当 $x^*J_Vx=0$，其余情形为 $0$。先取中心平均，再取 $y$ 的平均，所得就是 $\operatorname{constTermAt}(x,f)$，对任意配对角色 $a,b$ 都成立。 [数学证明 · 源分裂下的幺幂作用](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l332-spacesplittingsourceterm_radicalelt) · [Lean 源码 · 对中心参数用字符正交性](/?file=src%2FLib%2FSiegelWeil%2FTower%2FConstantTerm.lean&view=source&end=36#L31)

### L38 hasSum_constTermAt

在固定幺幂元处，theta 核是所有有理列混合项之和。幺幂公式将每个混合项写成模为 $1$ 的字符乘一个 Heisenberg 平移。因为平移等距，取 theta 值后可用原混合项的范数乘 $\|\Theta\|$ 控制，且该上界独立于幺幂参数。源混合项的范数和有限，因而可在概率测度下把求和移过积分。逐项使用 L31，得到 $\sum_x\operatorname{constTermAt}(x,f)$ 的和就是核的常数项。 [数学证明 · 混合项的范数和界](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l592-spacesplittingtsum_enorm_mixedterm_le) · [Lean 源码 · 对混合项采用可求和控制并逐项平均](/?file=src%2FLib%2FSiegelWeil%2FTower%2FConstantTerm.lean&view=source&end=45#L38)

### L47 constTermAt_zero

取 $x=0$，中心字符为 $1$，沿 $y$ 的余空间 Heisenberg 位移也为零。整个被平均函数恒为 $\Theta(A.\operatorname{sourceTerm}(0)f)$。概率平均保持常数，故这就是零向量项。 [Lean 源码 · 在零参数处化简源混合项](/?file=src%2FLib%2FSiegelWeil%2FTower%2FConstantTerm.lean&view=source&end=47#L47)

### L51 constTermAt_smul_k

设 $\xi\in E^\times$，目标列取 $x=\xi k_X$。它各向同性，故只需计算 $y$ 的平均。先在源取参数 $\xi k_{X,\mathbb A}$ 的混合项。幺幂公式中的剩余平移沿目标侧诱导的各向同性框架，坐标由 $y\mapsto\operatorname{vec}(\xi y^*)$ 给出。由于 $\xi\ne0$，这个映射是阿代尔加法群的同构，也把有理格映到有理格，其逆由共轭转置和乘 $\xi^{-1}$ 给出。

将 $y$ 换为这个坐标，商平均就成为目标 Hom 分裂的零项，概率 Haar 平均在这个商群同构下保持。对缩小后的数据取 theta 值，结果为 $\Theta(\operatorname{lineTerm}_{\rm true}(\xi)f)$。 [数学证明 · 零项是沿各向同性框架的商平均](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l560-spacesplittingzeroterm_apply) · [Lean 源码 · 用非零比例与共轭转置换元](/?file=src%2FLib%2FSiegelWeil%2FTower%2FConstantTerm.lean&view=source&end=59#L51)

### L64 integral_thetaIntegral_lineRadical

假设核满足 $\operatorname{IsTargetBounded}$，即有关于源高度的多项式界，且该界对目标点一致。固定源点 $g$。由源幺幂根基在有理商中有紧代表元，每个 $n_A(q)g$ 都可左乘有理幺幂元移入同一紧集。核在此有理元下不变，紧集上的高度统一有界，因此在两份商测度的乘积上有常数控制。两个商测度有限，故可用 Fubini 将目标积分与常数项平均交换。

配对表示的乘法性将源点 $n_A(q)g$ 写成在 $n_A(q)$ 处用数据 $\omega_{a,b}(g,h)f$ 读核。再用 L38 把常数项写为逐列贡献的和，得到

$$
\int \operatorname{ThetaInt}(n_A(q)g)\,dq
=\int_{[U(V)]}\sum_x
 \operatorname{constTermAt}\bigl(x,\omega_{a,b}(g,h)f\bigr)\,dh .
$$

[数学证明 · 幺幂根基有紧的有理代表集](/proof/notes?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean#l145-exists_iscompact_rat_mul_radicalelt_mem) · [Lean 源码 · 验证 Fubini 并把群作用移入数据](/?file=src%2FLib%2FSiegelWeil%2FTower%2FConstantTerm.lean&view=source&end=70#L61)

### L77 exists_unfold_constant_term

固定 $F(h)=\omega_{a,b}(g,h)f$。假设 $\operatorname{constTermAt}(0,F(h))$ 对每个 $h$ 为零。记 $H=U(V')$，$\ell_0=Ek_X$，$N$ 是目标侧这条直线的幺幂根基，$K$ 是目标的极大紧子群。目标是把 $[H]$ 上的常数项积分化成关于 $E^\times\backslash\mathbb A_E^\times$、$[U(V)]$、$K$ 的积分。

**把非零列按直线分组。** 对有理直线 $\ell$，令 $k_\ell(h)$ 为生成 $\ell$ 的非零 $x$ 的贡献和。绝对值的混合项控制允许按这些纤维重排，其中非各向同性直线的贡献为零。目标有理不变性给 $k_{\gamma\ell}(\gamma h)=k_\ell(h)$。Witt 延拓把每条各向同性直线送到 $\ell_0$，因为它们的零 Gram 标架同型。因此只有一个有贡献的轨道。令 $\Gamma_{\ell_0}$ 为有理酉群中的直线稳定子，轨道积分展开把全轨道之和的积分化为 $k_{\ell_0}$ 在 $\Gamma_{\ell_0}\backslash H(\mathbb A)$ 上的积分。L51 证明

$$
k_{\ell_0}(h)=\sum_{\xi\in E^\times}
 \Theta\bigl(\operatorname{lineTerm}_{\rm true}(\xi)F(h)\bigr).
$$

[数学证明 · 有理换框架时各 theta 项协变](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FFourierCoefficient.lean#l91-spacesplittingthetaterm_ratembed_mul) · [Lean 源码 · 将列按直线重排并以 Witt 延拓识别轨道](/?file=src%2FLib%2FSiegelWeil%2FTower%2FConstantTerm.lean&view=source&end=158#L135)

**去掉目标幺幂坐标。** 每个 $n\in N$ 固定 $k_X$，所以在源混合公式中，用 $nh$ 替换 $h$ 不改变参数 $\xi k_X$。剩下的 $n$ 作用随目标零项公式移到余空间。它在目标各向同性框架和余空间商上都作用平凡，故行列式因子为 $1$，余空间作用也为恒等。这证明 $k_{\ell_0}$ 左 $N$ 不变。$\Gamma_{\ell_0}$ 是有理抛物群，任一元素可分为有理幺幂元和 Levi 元。Levi 的有理部分是 $E^\times\times U(V)(E)$。有理幺幂根基在 $N$ 中余紧，供商积分公式使用。 [Lean 源码 · 直线稳定子和有理 Levi 部分](/?file=src%2FLib%2FSiegelWeil%2FTower%2FConstantTerm.lean&view=source&end=128#L117) · [Lean 源码 · 用两次零项核对目标幺幂不变性](/?file=src%2FLib%2FSiegelWeil%2FTower%2FConstantTerm.lean&view=source&end=155#L148)

**算出 Iwasawa 分解的测度因子。** 目标 Levi 写作 $m(\alpha,h_0)=\operatorname{lineLevi}_X(\alpha,h_0)$，在 $k_X$ 上乘 $\alpha^{-1}$。在 $N$ 的坐标 $(c,b)$ 中，$b$ 可取自伴矩阵。群左乘在 $c$ 中是平移，在 $b$ 中是依赖 $c$ 的平移，所以坐标积测度是 $N$ 的 Haar 测度。Levi 共轭为

$$
(c,b)\longmapsto
 \bigl(h_0c\,\bar\alpha^{-1},\ \alpha^{-1}b\bar\alpha^{-1}\bigr).
$$

在列坐标上，$h_0$ 的行列式范数为 $1$，右乘 $\bar\alpha^{-1}$ 推前测度的因子为 $|\alpha|_{\mathbb A}^{\dim V}$。在一维自伴中心上，推前测度的因子为 $|\alpha|_{\mathbb A}$。乘上得到 $|\alpha|_{\mathbb A}^{\dim V+1}$。 [数学证明 · 阿代尔矩阵列的测度变换](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean#l90-volume_map_mul_mul_adele) · [数学证明 · 自伴中心的测度变换](/proof/notes?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean#l132-map_conjugate_selfadjoint) · [Lean 源码 · 在幺幂坐标上验证 Haar 性与 Levi 共轭因子](/?file=src%2FLib%2FSiegelWeil%2FTower%2FConstantTerm.lean&view=source&end=116#L89)

Iwasawa 分解给 $H(\mathbb A)=N\,m(\mathbb A_E^\times,U(V)(\mathbb A))\,K$。两份 Levi 商测度分别沿主 idèle 与有理酉群展开原 Haar 测度。若

$$
(\alpha,h_0,k)\longmapsto
|\alpha|_{\mathbb A}^{\dim V+1}
\sum_{\xi\in E^\times}\Theta\left(\operatorname{lineTerm}_{\rm true}(\xi)
 F\bigl(m(\alpha,h_0)k\bigr)\right)
$$

在此乘积测度下可积，Iwasawa 商积分公式先给 $k_{\ell_0}$ 在稳定子商上的可积性，再将其积分化为上式的积分乘一个非零实常数。把这个可积性代回轨道展开，就得到原常数项的等式。常数只由分裂和测度归一化给定，独立于角色、数据与源点。 [数学证明 · Iwasawa 坐标下的商积分](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FIwasawaIntegration.lean#l53-integral_orbitmeasure_iwasawa) · [Lean 源码 · 在 Levi 上用两份商测度并完成轨道积分等式](/?file=src%2FLib%2FSiegelWeil%2FTower%2FConstantTerm.lean&view=source&end=151#L128)

[Lean 源码](/?file=src%2FLib%2FSiegelWeil%2FTower%2FConstantTerm.lean&view=source&end=158#L77)
