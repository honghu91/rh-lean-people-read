# 有限位 Bessel 向量、相位积分与顶层核

设 $C=K(g)$ 为主同余子群，$K$ 为整酉群，$C\le Z\le K$。写 $M$ 为标准格层的 Haar 测度，$\theta$ 为上方各层测度的卷积，$\eta$ 为全幺幂卷积。已知 $M=\eta*\theta$，$v=\eta(C)$ 为各幺幂层模数的乘积。 [逐层体积与 Haar 测度](/proof/notes?file=src%2FNew%2FFilling%2FStandardLevel.lean) · [整个层测度的卷积分解](/proof/notes?file=src%2FNew%2FRealPlace%2FLevelGauge.lean#l193-levelstackmeasure_zero_eq)

这些局部形式合在一起构成有限位筛系统。顶层核还通过单侧 Siegel 公式控制有理振幅块。 [有限位筛系统的构造](/proof/notes?file=src%2FNew%2FFilling%2FFiniteSystem.lean#l235-fillingisfillinglevelexists_finite_sievesystem)

## 相位函数与中间层

### L23 IntegralPlace.phase

定义 $\chi_g(y)$。若能写 $y=uc$，其中 $u\in\mathcal U$、$c\in C$，就取 $\psi(\sigma(u)/g)$，$\sigma$ 是框架上的简单根和。不存在这样的分解时取零。下一步说明该定义与所选分解无关。 [Lean 源码 · 支撑与字符值](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=24#L21)

### L30 IntegralPlace.exists_besselU_of_phase_ne_zero

若 $\chi_g(y)\ne0$，定义的零值分支被排除，故有 $u\in\mathcal U$ 使 $u^{-1}y\in C$。 [Lean 源码 · 从非零相位取出幺幂分解](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=31#L30)

### L33 IntegralPlace.norm_phase_le_one

相位在支撑内是取值于单位圆的加法特征，在其余点为零，因此 $|\chi_g(y)|\le1$。 [Lean 源码 · 相位的绝对值界](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=33#L33)

### L35 IntegralPlace.phase_eq

若 $y=uc=u'c'$，则 $u^{-1}u'=cc'^{-1}\in C$。它的简单根和被 $g$ 整除，所以 $(\sigma(u')-\sigma(u))/g$ 整。自对偶加法特征在整环上取一，故两种分解得到同一 $\chi_g(y)$。 [Lean 源码 · 用同余差和自对偶性证明定义无关选择](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=39#L35)

### L41 IntegralPlace.phase_besselS_mul

设 $s\in\mathcal S$ 且 $s=uc$，$u\in\mathcal U$、$c\in C$。对 $y=u'c'$，有 $sy=(su's^{-1})u\,cc'$。$\mathcal S$ 正规化 $\mathcal U$，且这个共轭保持简单根和。于是 $\chi_g(sy)=\psi(\sigma(u)/g)\chi_g(y)$。反过来，若 $sy$ 有这样的分解，把它左乘 $s^{-1}$，用同一正规化性质也得到 $y\in\mathcal U C$。所以公式在支撑之外也成立。 [Lean 源码 · 在支撑内外分别验证 Bessel 变换律](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=50#L41)

### L52 IntegralPlace.phase_mul_of_mem_unitaryLevel

若 $c\in C$，则对每个 $u\in\mathcal U$，$u^{-1}y\in C$ 等价于 $u^{-1}yc\in C$。因此 $\chi_g(yc)=\chi_g(y)$。 [Lean 源码 · 主同余子群的右不变性](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=53#L52)

### L55 IntegralPlace.phase_besselU_mul

对 $u\in\mathcal U$，在 $\mathcal S$ 的公式中取 $s=u$，其主同余因子为一，得 $\chi_g(uy)=\psi(\sigma(u)/g)\chi_g(y)$。 [Lean 源码 · 将变换律限制到幺幂子群](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=56#L55)

### L58 IntegralPlace.continuous_phase

$C$ 是开子群，相位在每个右平移 $yC$ 上恒定。因此相位局部常值，尤其连续。 [Lean 源码 · 用右不变性得到局部常值](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=60#L58)

### L62 IntegralPlace.unitaryLevel_le_unitaryLevel_one

主层的定义首先要求矩阵与逆矩阵整。因此 $K(g)\subseteq K(1)=K$。 [Lean 源码 · 从主层条件投影到整性](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=63#L62)

### L69 Level.IntermediateGroup

中间子群 $Z$ 取在闭区间 $C\le Z\le K$ 内。 [Lean 源码 · 中间子群类型](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=69#L67)

### L73 Level.unipotentMass

$v$ 定义为第 $0$ 至第 $o-1$ 层的幺幂模数的乘积。逐层积分给出它就是 $\eta(C)$。 [数学证明 · 逐层幺幂卷积的主层质量](/proof/notes?file=src%2FNew%2FFilling%2FStandardLevel.lean#l218-integralplaceisstdlevelascconv_unitarylevel) · [Lean 源码 · 幺幂质量的定义](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=73#L71)

### L78 Level.floorZeroForm

底层相位积分定义为

$$
Q(Z)=\int \left|\int_Z\chi_g(yxy^{-1})\,dM(y)\right|^2dM(x).
$$

它是扩展非负实数值。 [Lean 源码 · 内层复积分与外层非负积分](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=79#L75)

### L82 Level.IntermediateGroup.Cosets

用 $C a$ 表示 $C$ 在 $Z$ 中的右陪集，取其陪集集作为 Bessel 向量的坐标集。 [Lean 源码 · 右陪集商](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=83#L81)

### L85 陪集坐标集有限

$K$ 紧，$C$ 开，所以 $K$ 到 $C$ 陪集集的像是紧的离散空间，因而有限。$Z$ 位于 $C$ 与 $K$ 之间，其陪集坐标是其中的子集，因此可取有限枚举。 [Lean 源码 · 用紧性与开性取得有限相对指数](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=87#L85)

### L91 Level.IntermediateGroup.massRatio

定义质量比 $\rho(Z)=M(Z)M(C)/v^2$。 [Lean 源码 · 两群体积与幺幂质量平方](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=92#L89)

### L96 Level.IntermediateGroup.besselVector

对 $C a$ 选代表 $a$，定义坐标 $W_{Ca}(y)=\chi_g(ya^{-1})$。换代表只会在 $ya^{-1}$ 右乘 $C$ 的元素，因此坐标不变。把所有坐标放在有限维 Euclidean 空间中，得到 $W_Z(y)$。 [Lean 源码 · 陪集坐标上的有限 Bessel 向量](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=97#L94)

### L99 Level.unipotentMass_ne_zero_and_ne_top

各层质量是有限位单位模数的正实数幂，严格为正且有限。有限乘积 $v$ 也严格为正且有限。 [Lean 源码 · 对逐层乘积检查非零与有限](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=100#L99)

### L102 Level.exists_of_inner_besselVector_ne_zero

若 $\langle W_Z(x),W_Z(y)\rangle\ne0$，至少有一个坐标 $Ca$ 上两项均非零。取 $u,u'\in\mathcal U$ 使 $uxa^{-1},u'ya^{-1}\in C$。于是 $ux\in Ca\subset K$，且差元 $(ux)^{-1}(u'y)$ 在 $a^{-1}Ca=C$ 中，因为 $C$ 在 $K$ 中正规。 [Lean 源码 · 从一项非零坐标取得两幺幂移动与主同余](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=109#L102)

### L111 Level.IntermediateGroup.isOpen

$Z$ 包含开子群 $C$，所以 $Z$ 是其开陪集的并，因而开。 [Lean 源码 · 包含开子群](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=112#L111)

### L117 Level.IntermediateGroup.exists_coset

若 $y\in Z$，取唯一的陪集 $d=Cy$。对任一坐标 $Ca$，$ya^{-1}\in C$ 当且仅当 $Ca=Cy$，即该坐标等于 $d$。 [Lean 源码 · 右陪集相等判据](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=119#L117)

### L121 IntegralPlace.inv_md_eq_sqrt_genIndex_sq

对伊代尔 $u$，模数倒数等于广义指数 $[u]$。因 $[u]\ge0$，又等于 $(\sqrt{[u]})^2$。 [Lean 源码 · 在扩展非负实数中改写模数倒数](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=122#L121)

## 配对的积分与范数

### L126 IntegralPlace.IsStdLevel.groupMeasure_ne_top

$K$ 紧，Haar 测度在紧集上有限。因此其任一子群的测度至多 $M(K)<\infty$。 [Lean 源码 · 用紧整酉群上界](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=127#L126)

### L129 IntegralPlace.IsStdLevel.massRatio_ne_zero_and_ne_top

$C$ 和 $Z$ 都开且包含于 $K$，所以两个 Haar 体积严格为正且有限。分母 $v^2$ 也如此，得 $0<\rho(Z)<\infty$。 [Lean 源码 · 质量比的分子与分母检查](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=131#L129)

### L133 IntegralPlace.IsStdLevel.floorZeroForm_on_congGroup

若 $x\in C$ 且 $y\in Z\subset K$，正规性给出 $yxy^{-1}\in C$，所以相位为一。内层积分为 $M(Z)$。在 $x\in C$ 上积分其模平方，得到 $M(Z)^2M(C)$。 [Lean 源码 · 主层内的相位完全等于一](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=138#L133)

### L140 IntegralPlace.IsStdLevel.isCut_besselVector

$W_Z$ 的每个坐标连续且模至多一，故有限维向量函数可测且有界。相位的幺幂变换律逐坐标传递给 $W_Z$，频率为 $1/g$。若 $W_Z(x)\ne0$，自内积非零。用非零配对给出的幺幂分解可将 $x$ 左移到 $K$，这正是截断的支撑条件。 [Lean 源码 · 检查有界性、变换律和支撑](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=144#L140)

### L148 IntegralPlace.IsStdLevel.unipotentMass_mul_inner_besselVector

对 $u\in\mathcal U$，若 $uy\in Z$，取唯一陪集 $Ca$ 使 $uy=ca$。则 $W_{Ca}(y)=\psi(-\sigma(u)/g)$，而 $yx a^{-1}=u^{-1}((uy)x(uy)^{-1})c$。所以

$$
W_{Ca}(yx)\overline{W_{Ca}(y)}=\chi_g((uy)x(uy)^{-1}).
$$

其他陪集的指标全为零。如果 $uy\notin Z$，所有指标全为零。故被积函数可写成对 $Ca$ 的有限和，其指标条件为 $uy a^{-1}\in C$。 [Lean 源码 · 对唯一陪集计算相位及两个字符的抵消](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=170#L162)

对每个 $Ca$，满足指标的幺幂元若存在，组成 $\mathcal U\cap C$ 的一个右陪集，质量是 $v$。当 $W_{Ca}(y)\ne0$ 时它确实非空，当 $W_{Ca}(y)=0$ 时对应的乘积为零。逐项积分得到

$$
v\langle W_Z(y),W_Z(yx)\rangle
=\int_{\mathcal U}\mathbf1_Z(uy)\chi_g((uy)x(uy)^{-1})\,d\eta(u).
$$

[Lean 源码 · 对每个有限陪集积分并代入幺幂质量](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=161#L148)

[Lean 源码](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=170#L148)

### L175 IntegralPlace.IsStdLevel.pairingNorm_mul_le_massRatio

令 $A(x)=\eta\{u:ux\in Z\}$。由上一个积分式及 $|\chi_g|\le1$，有 $v|\langle W_Z(x),W_Z(y)\rangle|\le A(x)$。又因 $Z\subset K$，接收 $x$ 的幺幂元包含于 $\mathcal U\cap K$ 的一份右陪集，若无解质量为零。单位模数的幺幂质量为一，故 $A(x)\le1$。这给出 $v^2|\langle W_Z(x),W_Z(y)\rangle|^2\le A(x)$。 [Lean 源码 · 从相位的模界得到配对平方上界](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=194#L175)

若 $W_Z(x)\ne0$，取 $u_0\in\mathcal U$ 使 $k_x=u_0x\in K$。对任一非零配对，另有 $ux\in K$、$u'y=ux c$，$c\in C$。于是 $(u_0u^{-1}u')y k_x^{-1}=k_x c k_x^{-1}\in C$，所以 $y$ 必在满足 $y k_x^{-1}\in\mathcal U C$ 的集合中。这个集合的 $\theta$ 质量为 $M(C)/v$，由幺幂展开和 $M$ 的右不变性得到。 [Lean 源码 · 对每个 $x$ 用一个主层位置集控制配对支撑](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=197#L186)

在配对支撑上对 $y$ 积分，再对 $x$ 积分。由 $M=\eta*\theta$，$\int A(x)d\theta(x)=M(Z)$。故配对平方的双重积分至多 $M(Z)M(C)/v^3$。乘以 $v$ 得 $\rho(Z)$。 [Lean 源码 · 卷积给出剩下的外层积分](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=185#L181)

[Lean 源码](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=197#L175)

### L199 IntegralPlace.IsStdLevel.enorm_integral_phase_eq_upperPairing

被积函数在 $Z$ 上有界，且 $M(Z)<\infty$，故可积。把 $M$ 展开为 $\eta*\theta$，先对幺幂元积分，上一配对公式将内层化为 $v\langle W_Z(y),W_Z(yx)\rangle$。再对上方测度 $\theta$ 积分，正是零层上方配对。取绝对值，得到相位积分的模等于该配对的模乘 $v$。 [Lean 源码 · 交换积分次序并代入幺幂配对公式](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=205#L199)

### L210 IntegralPlace.IsStdLevel.inv_two_pow_le_groupMeasure

若非单位体积至多 $B^{-1}$ 且 $B\ge2$，则单位体积至少 $1-B^{-1}\ge1/2$。逐层卷积的整群体积下界给出 $M(K)\ge\operatorname{vol}(R^\times)^n\ge2^{-n}$。 [数学证明 · 逐层卷积的整群体积下界](/proof/notes?file=src%2FNew%2FFilling%2FStandardLevel.lean#l240-integralplaceisstdlevelle_stackmeasure_boxset) · [Lean 源码 · 从非单位的上界推出整酉群的下界](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=213#L207)

### L218 IntegralPlace.IsStdLevel.exists_unit_mem_floorValues

设某个 $\langle W_Z(x),W_Z(z)\rangle$ 非零。给定 $y$，令 $X$ 为 $x^{-1}$ 和 $g^{-1}(x^{-1}-(xy)^{-1})$ 上下叠成的矩阵。则允许向量 $w$ 满足 $Xw$ 整，且此前各对偶坐标 $e_c^*$（$c<a$）为零。$\mathrm{floorValues}$ 取这些向量的第 $i=e_a^*$ 个坐标。$X$ 有左逆，选按旗层分块上三角的可逆矩阵 $B$，使 $XB$ 是本原整矩阵。 [引用引理 · 按旗层选择本原化矩阵](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean#l74-isvaluationpairexists_isprimitivematrix_mul) · [Lean 源码 · 将近对的整性写成一个叠矩阵](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=223#L218)

由三角性，$B$ 的第 $i$ 列在此前各对偶坐标处为零。对任一满足同样零项条件的 $w$，$B^{-1}$ 第 $i$ 行中可贡献的只有 $i$ 项，所以 $(B^{-1}w)_i=(B^{-1})_{ii}w_i$。取 $w=Be_i$ 可知 $c=B_{ii}$ 是 $A$ 的单位，且 $c$ 在所求坐标集合中。若 $Xw$ 整，则本原性给出 $B^{-1}w$ 整，因此 $w_i\in cR$。所以该坐标集合的体积至多 $\mathrm{md}(c)$。 [Lean 源码 · 在旗条件下用单一坐标读出整性](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=234#L223)

还需要 $c\in R$。从配对非零取 $u\in\mathcal U$ 使 $ux\in K$。因 $x^{-1}Be_i$ 整，$u Be_i=(ux)x^{-1}Be_i$ 整。幺幂矩阵保持第 $i$ 个坐标，当此前各对偶坐标为零时这一点由旗三角性给出。因此 $c=(u Be_i)_i\in R$。 [Lean 源码 · 用相配的整框架证明所选单位整](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=231#L229)

[Lean 源码](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=234#L218)

### L238 IntegralPlace.IsStdLevel.exists_close_of_inner_ne_zero

配对非零给出 $ux\in K$ 和 $vy=ux c$，其中 $u,v\in\mathcal U$、$c\in C$。故两点都在盒中，且 $g^{-1}(vy-ux)=ux\cdot g^{-1}(c-I)$ 整。大小函数将整向量包含在大小一的集合中，利用单调性，差矩阵的每项都具有大小二。 [Lean 源码 · 把差矩阵写成整矩阵乘主层差](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=243#L236)

### L248 IntegralPlace.IsStdLevel.exists_gauge_depth_of_ne_zero

若某个 $\mathrm{formMajorant}$ 非零，两边的枢轴积分各可取到非零项。截断支撑条件将这些项所涉及的 Weyl 变换前后的点移到整盒中，故领先乘积的整性引理给出

$$
P_l=\prod_{i<l}p_i\in R,\qquad Q_l=\prod_{i<l}q_i\in R\qquad(0\le l\le j).
$$

此处用深度 $\alpha=1$ 的大小函数，所有大小集合都是 $R$。 [引用引理 · 非零枢轴给出同行的一对非零值](/proof/notes?file=src%2FNew%2FRealPlace%2FFloorKernels.lean#l18-levelexists_ne_zero_of_pivotmodulus) · [引用引理 · 从整盒得到领先乘积的整性](/proof/notes?file=src%2FNew%2FRealPlace%2FSize.lean#l150-sizeminors_mem_ofsize) · [Lean 源码 · 对两个 Weyl 参数分别取乘积](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=262#L248)

设 $\beta=\prod_{l=0}^j P_l$、$\gamma=\prod_{l=0}^j Q_l$。则 $\beta/P_l,\gamma/Q_l$ 整，且 $\beta/p_i=(\beta/P_{i+1})P_i$ 整，$\gamma/q_i$ 同理。取 $\alpha=g\overline{\beta\gamma}\,\beta\gamma$，它整且自伴。在该大小函数中，乘以 $\alpha$ 后，$P_l^{-1},Q_l^{-1},g^{-1},p_i^{-1}-q_i^{-1}$ 都整，故得到所需大小一条件。 [Lean 源码 · 选一个同时清除两边分母的自伴深度](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=269#L263)

每个领先积整，故两个头权分别为 $[\beta]^{K/2}$ 与 $[\gamma]^{K/2}$。深度常数为 $\Lambda=(2/\mathrm{md}(g))[\beta]^2[\gamma]^2$。因为各底数都至少一，而 $4E\le K$ 给出 $2E\le K/2$，所以 $\Lambda^E\le(2/\mathrm{md}(g))^K[\beta]^{K/2}[\gamma]^{K/2}$。 [头权的定义](/proof/notes?file=src%2FNew%2FFilling%2FEichlerFlag.lean#l145-finheadweight) · [Lean 源码 · 比较深度与头权的幂次](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=269#L255)

[Lean 源码](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=269#L248)

## 整分母壳层与频率上界

### L275 IntegralPlace.IsStdLevel.lintegral_shells_le

令 $s$ 为层的体积指数，$n=o+1$，$\Gamma$ 为整自伴深度 $\alpha$ 的大小函数，$\Lambda=2/\mathrm{md}(\alpha)$。设 $j\le o$，$p,q$ 在此大小函数下都满足长为 $j$ 的头条件，且当 $j\ne0$ 时 $g^{-1}$ 有大小一。设非负函数 $f$ 受逐层积分的绝对值主界 $\mathrm{formMajorant}$ 控制。另给定 $e$，若 $e<1$，假设在位置集上 $f^2\le e^{2s}\mathcal D_j$，其中 $\mathcal D_j$ 是本层两配对核的加权自范数乘积。目标为

$$
\kappa_j(p,q)\int f\,dM
\le \min(1,e)^t\,\rho(Z)\,\Lambda^{10^9 n^4},
\qquad t+10^8n^4\le k .
$$

[Lean 源码 · 两个主界与目标幂次](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=280#L271) · [自范数乘积的定义](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l80-gaugeselfnormproduct)

若 $f(x)\ne0$，对应的枢轴积分非零，从而在某个 $y$ 得到 $\langle W_Z(y),W_Z(yx)\rangle\ne0$。非零配对给出 $u,v\in\mathcal U$ 使 $(uy)^{-1}(vyx)\in C$，所以 $x$ 是 $\mathcal U$ 元的共轭乘上 $C$ 中元素，属于位置集。对这种 $x$，取向量 $D(x)$，其第一项为一，其余项为 $g^{-1}(x-I)$ 的矩阵项。使 $aD(x)$ 整的标量形成有限指数的整理想 $I=cR$，其中 $c\in R\cap A^\times$。按这个理想把位置集分成壳层。 [Lean 源码 · 用非零配对取得位置条件](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=332#L329) · [Lean 源码 · 用矩阵项的内容理想定义壳层](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=295#L281)

在壳层 $cR$ 上令 $D_0=(10n+1)99n$，取 $\sigma>0$ 使 $\sigma^{400n^2}=\mathrm{md}(c)\Lambda^{D_0}$。若 $\sigma<1$，考察逐层主界中的一个非零配对，连同两边 Weyl 移动后仍近的条件。假如后续每层的值集体积都大于 $\sigma^2$，就由值集引理取整 $A$ 单位 $d_a$，使其模数也大于 $\sigma^2$。令 $C_*=\prod_{a\ge j}d_a$，取新深度 $\alpha^{10n+1}\overline{C_*}C_*$。在此深度各 $d_a^{-1}$ 都有大小一，因为 $C_*/d_a$ 整。头部条件和非零配对给出的近对条件也满足逐层重建引理。于是 $g^{-1}(x-I)$ 在新深度下有大小 $99n$，从而

$$
c^{-1}(\overline{C_*}C_*)^{99n}
\in B_{D_0}(\Gamma).
$$

取原深度的模数界，得到 $\mathrm{md}(C_*)^{198n}\le\mathrm{md}(c)\Lambda^{D_0}=\sigma^{400n^2}$。这与每个 $\mathrm{md}(d_a)>\sigma^2$ 矛盾，因为至多有 $n$ 个因子。无后续层时 $C_*=1$，也与 $\sigma<1$ 矛盾。因此确有一层的值集体积至多 $\sigma^2$。 [引用引理 · 从各层值集重建矩阵的整深度](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l215-gaugehasmatsize_sub_one_of_floorvalues) · [Lean 源码 · 从模数的乘积推出必有小体积层](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=328#L307)

将这个结论送入逐层主界的不等式，再与给定的 $e$ 界合并。设 $\delta=\min(1,\sigma,e)$，可取 $f^2\le\delta^{2s}\Lambda^{19998n}\mathcal D_j$。其中 $\Lambda^{19998n}$ 足以吸收单层质量的平方上界。因为 $cD(x)$ 整，各壳层在深度 $\bar c c$ 下的矩阵差有大小一。应用位置积分引理，其深度常数为 $\Lambda'=2/\mathrm{md}(c)^2$。由 $v\,\mathrm{pairingNorm}(W_Z,W_Z)\le\rho(Z)$，得到壳层积分的上界，因子包括 $\delta^s$、$\rho(Z)$、$\Lambda^{1500000n^3+9999n+1}$ 与 $(\Lambda')^{50000n^2}$。 [引用引理 · 小体积层的逐层主界](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l368-gaugeformmajorant_sq_le) · [引用引理 · 给定深度的位置积分上界](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l326-gaugelintegral_positions_le) · [Lean 源码 · 将深度与配对范数代入](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=310#L295)

最后的求和按理想 zeta 进行。乘壳层权 $[R:I]^m$ 后，涉及 $\Lambda'$ 和 $\mathrm{md}(c)^{-m}$ 的因子至多 $2^{100000n^2}\mathrm{md}(c)^{-200000n^2}$，因为 $m\le50000n^2$。由秩的关系和 $t+10^8 n^4\le k$，体积指数满足 $s\ge t+400n^2\cdot200000n^2$。因此

$$
\delta^s
\le\min(1,e)^t\,\sigma^{400n^2\cdot200000n^2}
=\min(1,e)^t\,\mathrm{md}(c)^{200000n^2}\Lambda^{D_0\cdot200000n^2}.
$$

这消去壳层权的负模数幂。再乘 $\zeta_R(m)\le2$，利用 $\Lambda\ge2$，剩下的 $\Lambda$ 总指数至多 $10^9 n^4$，即得结论。 [数学证明 · 用理想 zeta 对壳层求和](/proof/notes?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean#l55-lintegral_le_idealzeta_mul) · [Lean 源码 · 数值幂次与模数抵消](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=333#L285)

[Lean 源码](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=333#L275)

### L336 IntegralPlace.IsStdLevel.lintegral_formMajorant_ne_top

若逐层主界处处为零，积分为零。否则先取得同时适合 $p,q$ 的深度，然后在壳层估计中取 $\min(1,e)=1$，并令 $f$ 为整个主界。此时右边有限。左边的头密度 $\kappa_j(p,q)$ 是有限个正有限模数的幂的乘积，故积分也有限。 [Lean 源码 · 取无额外衰减的壳层估计](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=340#L336)

### L349 IntegralPlace.IsStdLevel.enorm_floorForm_le

令 $f=\mathrm{formModulus}$，用积分的三角不等式将所求形式的绝对值界为 $\kappa_j\int f$，并有 $f\le\mathrm{formMajorant}$。主界处处为零即可结束。否则取同时适合两个头参数的深度 $\alpha$，令 $\beta=\alpha^{200n^2}$。要将频率 $\xi$ 的界送入壳层估计，需要控制局部频率和分母。 [引用引理 · 形式的绝对值由模积分控制](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l178-levelenorm_floorform_le) · [Lean 源码 · 选适合头参数的深度](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=359#L349)

设频率 $\xi\in A^\times$。若权重恒为一、$j=i+1$ 且末头参数给出$\xi=g^{-1}(p_i^{-1}-q_i^{-1})$，取 $\eta=\xi$、$w=\beta$。深度的定义给出 $\xi w\in R$，而不等头参数的局部引理给出 $f^2\le[\eta]^{|\iota|}\mathcal D_j$。在字符权重的情形，用赋值对引理取 $x,e_0\in R$，使 $\eta=\xi+(1-x)e_0\beta$ 与 $\xi^{-1}x$ 互逆，且 $w=\xi^{-1}x\beta\in R$。于是 $\eta-\xi\in\beta R$、$\xi/\eta=x\in R$、$\xi w\in R$。在大小 $200n^2$ 的参数上，$\eta-\xi$ 乘该参数整，故两者给出相同的加法特征。用局部字符估计仍得 $f^2\le[\eta]^{|\iota|}\mathcal D_j$。两种取法都满足

$$
\bigl(\min(1,\sqrt{[\eta]})\bigr)^2
\le\mathrm{md}(w)\mathrm{md}(\beta^{-1}).
$$

对于字符情形右边等于 $[\eta]$，对于不等头情形等于一。 [引用引理 · 局部字符估计](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l389-gaugeformmodulus_sq_le_of_char) · [引用引理 · 局部不等头参数估计](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l421-gaugeformmodulus_sq_le_of_heads) · [Lean 源码 · 分两种权重构造频率与分母见证](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=373#L360)

置 $a=\min(1,\sqrt{[\eta]})$。若 $a<1$，因为 $s\le|\iota|$，局部形式满足 $f^2\le a^{2s}\mathcal D_j$。用壳层估计，指数取 $t+12$。由 $\xi/\eta$ 整，$[\xi]\ge[\eta]$。又 $wR\subseteq R\cap \xi^{-1}R$，故

$$
a^{t+12}
\le [\xi]^{t/2}\bigl(\mathrm{md}(w)\mathrm{md}(\beta^{-1})\bigr)^6
\le [\xi]^{t/2}\operatorname{denomIndex}(\xi)^{-6}\Lambda^{1200n^2}.
$$

壳层的 $\Lambda^{10^9n^4}$ 乘这个深度幂，仍至多 $\Lambda^{2\cdot10^9n^4}$。由于 $K\ge10^{10}n^4$，前面的头权估计可控制这个幂。与 $\rho(Z)$ 及频率因子合并，得到所述上界。 [分母指数的定义](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean#l94-denomindex) · [Lean 源码 · 在壳层估计中保留六次分母因子](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=382#L374)

[Lean 源码](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=382#L349)

### L387 IntegralPlace.IsStdLevel.floorZeroForm_le_main_term

把 $Q(Z)$ 的积分拆成 $x\in C$ 与 $x\notin C$ 两部分。前者恰为 $M(Z)^2M(C)$。后者以零层上方配对的模平方乘 $v^2$ 表示。令 $f$ 为这个模平方在 $C$ 外的截断，取 $j=0$、$p=q=1$ 和 $\alpha=1$，因此 $\kappa_0=1$、$\Lambda=2$，并且 $f\le\mathrm{formMajorant}$。 [Lean 源码 · 主层内的精确贡献及主层外的配对表达](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=395#L389)

设 $e=\min(\operatorname{vol}(R\setminus R^\times),1/2)$。对 $x\notin C$ 的非零配对，若每层值集的体积都大于 $e$，可在各层取一个整 $A$ 单位 $d_a$，其模数不小于相应体积。如果 $d_a$ 在整环中没有逆，$d_aR$ 就包含于整非单位集，且是指数至少二的整加法子群，故 $\mathrm{md}(d_a)\le e$，矛盾。因此各 $d_a^{-1}$ 都整。把这些单位和配对给出的近对代入矩阵差重建引理，在深度一的大小下推出 $g^{-1}(x-I)$ 整。因 Gram 矩阵幺模，$x$ 随即属于 $C$，再次矛盾。所以在 $C$ 外确有一层的值集体积至多 $e$。 [Lean 源码 · 非单位体积与指数给出同一上界](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=413#L403)

用小体积层的枢轴平方界，两次平方并取零层自范数，得 $f^2\le e^{2s}\mathcal D_0$。在壳层估计中取指数 $t+1+n+10^9n^4$，它满足秩条件，因为假设 $t+10^{10}n^4\le k$。用 $e\le1/2$ 消去 $2^{10^9n^4}$，主层外部分至多 $v^2\rho(Z)\,e^{t+1}2^{-n}=M(Z)M(C)e^{t+1}2^{-n}$。最后上界 $e$ 为非单位体积，并加上主层内贡献，得到

$$
Q(Z)\le M(Z)M(C)\left(M(Z)+\operatorname{vol}(R\setminus R^\times)^{t+1}2^{-n}\right).
$$

[Lean 源码 · 对主层之外应用壳层界并加回主项](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=415#L396)

[Lean 源码](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=415#L387)

## 顶层相关张量、能量及正性

### L425 Level.correlation

对 Weyl 参数 $p$ 和顶层元 $\ell$，取

$$
\mathcal J(p,\ell)=\kappa_o(p,1)
\int W_Z(y)\otimes W_Z(\ell w_p^{-1}y)^*\,dM(y).
$$

这里 $w_p$ 为长度 $o$ 的 Weyl 元，$\kappa_o$ 是头密度。 [Lean 源码 · 顶层相关张量](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=426#L423)

### L430 Level.topKernel

给定集合 $L\subset A$，顶层核是 $\langle\mathcal J(p,\ell),\mathcal J(q,\ell)\rangle$ 在 $h(z,\ell^{-1}z)-p_o\in L$ 的顶层元上的积分。测度为顶层堆叠测度 $M_{\mathrm{top}}$。 [Lean 源码 · 在指定末配对范围内积分](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=431#L428)

### L436 Level.energy

给定向量 $e$，对每个满足 $\ell^{-1}z=e$ 的顶层元 $\ell$，积分

$$
\int_{\mathcal H}\sum_a\bigl(\Re(v_a(h)^*R\,v_a(h))\bigr)^+\,d\mu_{\mathcal H}(h),
\qquad v_a(h)_p=\mathcal J(\omega_p,h\ell)_a .
$$

能量是这些值的下确界，若没有符合条件的 $\ell$ 则为无穷。 [Lean 源码 · 轨道点上各代表的下确界](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=437#L433)

### L447 IntegralPlace.IsStdLevel.exists_gauge_isHead

对 $r$ 在 $p$ 或 $q$ 附近、$l\le o$，考虑连续函数 $(a,r)\mapsto\bar a a(\prod_{i<l}r_i)^{-1}$。当 $a=0$，函数值为零，落在开整环中。有限多个 $l$ 与两组参数可取共同邻域。取该零邻域中的一个 $A$ 单位 $a$，可以做到是因为单位集稠密。由 $l=0$ 的条件，$\alpha=\bar a a$ 整且自伴。用深度 $\alpha$ 定义大小，邻域中的所有 $r$ 的领先逆积都有大小一。 [Lean 源码 · 在共同零邻域中取单位](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=451#L445)

### L455 IntegralPlace.IsStdLevel.eventually_correlation_eq

取上述大小函数，使 $p'$ 在 $p$ 附近时也有头条件。再缩小邻域使每个 $p_i^{-1}p_i'$ 都是整单位，因而头密度不变。设 $\ell'\in G_o$ 向单位元靠近。比较 $\mathcal J(p',\ell\ell')$ 与 $\mathcal J(p,\ell)$ 的被积函数。若 $W_Z(y)=0$，两边都为零。若第一因子非零且任一变换后的第二因子非零，从头条件和截断支撑推出 $y$ 落于同一个紧的矩阵大小集合，这个集合与 $\ell$ 无关。 [引用引理 · 非零的两个截断向量给出紧的大小界](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l209-gaugehasmatsize_of_ne_zero) · [Lean 源码 · 取共同头邻域并固定模数](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=464#L453)

在该紧集上，当 $(p',\ell')$ 足够靠近 $(p,1)$，由 $C$ 开可统一保证

$$
y^{-1}w_p\ell'w_{p'}^{-1}y\in C .
$$

所以 $\ell\ell'w_{p'}^{-1}y$ 是 $\ell w_p^{-1}y$ 右乘一个 $C$ 元。乘上坐标代表 $a^{-1}$ 后，这个差元被 $a\in Z\subseteq K$ 共轭，仍在 $C$，故每个相位坐标不变。积分后得到对所有 $\ell\in G_o$ 一致成立的 $\mathcal J(p',\ell\ell')=\mathcal J(p,\ell)$。 [Lean 源码 · 在紧集上一致使用开主层得到相位相等](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=469#L456)

[Lean 源码](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=469#L455)

### L474 IntegralPlace.IsStdLevel.eventually_sum_packets_le_energy

假设 $A$ 的单位集开，且求逆在单位元处连续。设有限个 $\ell_\theta$ 都送 $e$ 到 $z$，且若 $\ell_\theta\ell_{\theta'}^{-1}\in C$ 并且坐标 $n_\theta=n_{\theta'}$，则 $\theta=\theta'$。记 $v_\theta(p)=\mathcal J(\omega_p,\ell_\theta)_{n_\theta}$。对于靠近 $e$ 的轨道点 $x=k y$，其中 $k\in\mathcal H\cap C$，先选一个参考 $\ell_0$。因 $\ell_0 x$ 接近 $z$，其 $z$ 坐标是 $A$ 的单位。Eichler 轨道公式给出接近恒等的变换 $a$，把 $\ell_0 x$ 送回 $z$。置 $r=\ell_0^{-1}a\ell_0$，于是 $r x=e$，且 $r$ 在顶层群内，趋于一。可取邻域使所有有限个 $\omega_p$ 的相关张量都满足上条的局部常值结论。 [引用引理 · Eichler 轨道公式](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean#l263-integralplaceexists_eichler_orbitpoint_eq) · [Lean 源码 · 构造接近单位元的统一轨道移动](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=499#L483)

对任一满足 $\ell y=z$ 的代表 $\ell$，令 $m_\theta=\ell_\theta r k$。它也把 $y$ 送到 $z$，因此 $h_\theta=m_\theta\ell^{-1}\in\mathcal H$。当 $h\in(\mathcal H\cap C)h_\theta$ 时，$h\ell=c\ell_\theta r k$，$c\in\mathcal H\cap C$。$W_Z$ 在 $\mathcal H\cap C$ 左乘下不变。利用这一点、$k$ 和 Weyl 元可交换、以及 Haar 积分可作左换元，可去掉 $c,k$ 对相关张量的影响。再由局部常值去掉 $r$，得到第 $n_\theta$ 个能量坐标正为 $v_\theta$ 所给的值。 [Lean 源码 · 相关张量在这些整陪集上恒定](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=508#L500)

每个陪集的 $\mu_{\mathcal H}$ 质量为 $\mu_{\mathcal H}(C)$。若同一 $h$ 落在两个陪集且两个选定坐标相同，则 $\ell_\theta\ell_{\theta'}^{-1}=m_\theta m_{\theta'}^{-1}\in C$，由假设两指标相同。故对每个 $h$ 所计入的贡献来自互异坐标。将这些非负贡献积分，得到对任一代表 $\ell$ 的共同下界 $\mu_{\mathcal H}(C)\sum_\theta(\Re(v_\theta^*Rv_\theta))^+$。取下确界即得能量的下界。若没有代表，能量为无穷，同一不等式仍成立。 [Lean 源码 · 用陪集与坐标的联合单射求和](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=505#L500)

[Lean 源码](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=508#L474)

### L513 IntegralPlace.IsStdLevel.floorForm_top_eq_integral

令 $\phi(a)=\psi(\xi h(z,az))$。先展开 $\langle\mathcal J(p,\ell),\mathcal J(q,\ell)\rangle$，将两个张量积分的内积写成 $x,y$ 上的双重积分，其被积函数除头密度外为

$$
\langle W_Z(x),W_Z(y)\rangle
\langle W_Z(\ell w_q^{-1}y),W_Z(\ell w_p^{-1}x)\rangle .
$$

这两个头密度之积为 $\kappa_o(p,q)$，因为模数可乘。选共同大小函数使 $p,q$ 都是头。若被积函数非零，$x,y$ 都落在同一个紧的大小集合。固定 $x,y$ 时，第二个配对在 $\ell$ 上的绝对积分被配对核的上方积分引理一致控制。第一个配对在紧集上有界，而 $\phi$ 模为一。因此这个三重积分绝对可积。 [引用引理 · 张量内积展开为双重积分](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l218-gaugeinner_besselcorrelation) · [Lean 源码 · 共同紧支撑与上方配对的可积性](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=548#L516)

写 $M_{\mathrm{top}}=\mu_{\mathcal H}*\theta_o$，并把群测度 $M$ 展开为 $M_{\mathrm{top}}$ 与下方 $o$ 层测度的卷积。先以 $y=x a$ 替换第二变量，用群 Haar 不变性。再写 $x=h\sigma b$，其中 $h,\sigma,b$ 分别按 $\mu_{\mathcal H},\theta_o$ 和下方层测度积分。固定 $h,\sigma$ 时，在顶层 Haar 测度下取 $\ell=k\tau(h\sigma)^{-1}$，其中 $k,\tau$ 分别按 $\mu_{\mathcal H},\theta_o$ 积分。由于顶层元与 $w_p,w_q$ 可交换，若置 $z_0=k\tau w_p^{-1}b$，第二个配对变为 $\langle W_Z(w_q^{-1}w_p z_0 a),W_Z(z_0)\rangle$。又 $h,k$ 固定 $z$，故 $\phi(\ell^{-1})=\phi(\sigma\tau^{-1})$。 [Lean 源码 · 按层拆测度并逐项换元](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=540#L522)

绝对可积允许交换积分。先对 $h,k$ 积分，识别两项上方配对，再对 $\sigma,\tau$ 积分得到定义中的加权顶层被积函数。最后对 $a,b$ 积分并乘头密度，正是 $\mathrm{floorForm}(o,p,q;\phi)$。因此顶层相关张量的加权内积可积，其积分等于该形式。 [Lean 源码 · 用绝对可积性重排积分并识别形式](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=556#L549)

[Lean 源码](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=556#L513)

### L561 IntegralPlace.IsStdLevel.lintegral_energy_le_topKernel

设 $L$ 开、$R$ 半正定，且所有 $\omega_p$ 的末参数相同，记为 $t$。因此顶层核矩阵的各项是在同一积分区域内积分。对每个 $\ell$ 把有限求和移入积分。令 $v_a(p)=\mathcal J(\omega_p,\ell)_a$，则被积函数为

$$
\sum_{p,q} R_{pq}\langle\mathcal J(\omega_p,\ell),\mathcal J(\omega_q,\ell)\rangle
=\sum_a v_a^*R\,v_a\ge0 .
$$

上条保证这些被积函数可积。故顶层核的这个线性组合是非负实数。 [Lean 源码 · 展开坐标并应用半正定性](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=574#L558)

用 $M_{\mathrm{top}}=\mu_{\mathcal H}*\theta_o$ 展开。对 $\theta_o$ 的点 $\sigma$，令 $e=\sigma^{-1}z$。左乘 $h\in\mathcal H$ 不改 $e$，所以积分区域的条件只取决于 $h(z,e)-t\in L$。能量是对 $e$ 的全部代表所取下确界，至多取代表 $\sigma$ 时的 $\mu_{\mathcal H}$ 积分。将这个不等式对 $\theta_o$ 积分，再沿轨道点映射推出到二次曲面测度，得到能量积分至多该非负核组合的实部。 [Lean 源码 · 用一个代表上界下确界并推出到曲面测度](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=582#L573)

[Lean 源码](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=582#L561)

### L586 IntegralPlace.IsStdLevel.continuous_topKernel

设 $L$ 是开加法子群。参数 $p'$ 足够靠近 $p$ 时，$p_o'-p_o\in L$，故积分区域保持。两个相关张量对参数的局部常值结论在顶层 $\ell$ 上一致，所以整个核也在 $(p,q)$ 的某邻域内恒定。因此该核联合连续。 [Lean 源码 · 保持积分区域并逐项使用一致局部常值](/?file=src%2FNew%2FFilling%2FTopFloor.lean&view=source&end=592#L584)
