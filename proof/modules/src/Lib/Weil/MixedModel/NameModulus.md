# 有限模层的阿代尔约化、真空数据与字符

设 $E$ 为 CM 数域，$\widehat{\mathcal O}_E$ 为整有限阿代尔环。记 $e_S$ 为有限位置集合 $S$ 的坐标幂等元。模层函数经整性检查和剩余类求值变为有限阿代尔函数，再通过 Schrödinger 模型作用于 Weil 数据。 [数学证明 · 有限函数在全数据上的作用](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean)

### L19 Modulus

一个模 $\mathfrak m$ 是 $\mathcal O_E$ 的非零理想，且其素因子支撑与共轭支撑不交。等价地，若素理想 $w$ 包含 $\mathfrak m$，则 $\bar w$ 不包含 $\mathfrak m$。 [Lean 源码 · 定义模的非零性与共轭互素条件](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=22#L17)

### L33 Modulus.ResRing

模的剩余环为 $R_{\mathfrak m}=\mathcal O_E/\mathfrak m$，运算由整数环传到商环。 [Lean 源码 · 定义模层剩余环](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=33#L32)

### L35 剩余环的有限性

$\mathcal O_E$ 是有限秩自由 $\mathbb Z$ 模。非零理想含有某个非零 $a$，而乘以 $a$ 在 $\mathcal O_E$ 上给出满秩子格 $a\mathcal O_E$。故模 $a\mathcal O_E$ 的商有限，从它满射到 $R_{\mathfrak m}$，后者也有限。 [Lean 源码 · 由非零理想给出有限剩余环](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=36#L35)

### L39 Modulus.places

模支撑 $S$ 由所有满足 $\mathfrak m\subseteq w$ 的有限素理想组成，即 $\mathfrak m$ 的有限位因子。 [Lean 源码 · 定义整除模的有限位置](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=39#L38)

### L50 模支撑的有限性

非零理想在 Dedekind 环中只含有限个素理想因子，因此 $S$ 是有限集。单位理想给出空支撑。 [Lean 源码 · 由非零理想的素因子有限性得到有限支撑](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=51#L50)

### L55 Modulus.reduction

取整有限阿代尔到剩余环的约化 $\operatorname{red}_{\mathfrak m}:\widehat{\mathcal O}_E\to R_{\mathfrak m}$。可在各整除 $\mathfrak m$ 的位置按该处的理想幂约化，再用中国剩余同构合并。它扩张整数环的通常约化，核为 $\mathfrak m\widehat{\mathcal O}_E$。 [引用引理 · 整阿代尔约化和生成 idèle 的存在性](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean#l67-exists_reduction_and_idele_generator) · [Lean 源码 · 选取模层约化环同态](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=55#L53)

### L59 Modulus.liftFn

对剩余向量函数 $\Psi$，在有限阿代尔向量 $x$ 上先检查 $e_Sx$ 逐项整。若成立，取 $\Psi(\operatorname{red}_{\mathfrak m}(e_Sx))$，约化逐坐标进行。其余情形取零。每个 $x$ 的这项操作对 $\Psi$ 线性。 [Lean 源码 · 通过投影到模支撑后约化来提升函数](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=60#L57)

### L66 modDatum

给定实 Fock 向量 $v$ 和模 $\mathfrak m$ 的矩阵函数 $\Psi$。在 Hom 空间中，先把 $\Psi$ 读成剩余向量函数，再提升到有限阿代尔。在模支撑上将该函数作用于阿代尔真空，最后以 $v$ 施加无穷积分作用，得到 $\operatorname{modDatum}(\Psi,v)$。 [数学证明 · 实积分作用的定义](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l136-spaceintegrated) · [Lean 源码 · 合成有限真空替换与无穷积分](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=67#L64)

### L71 modKernel

先把多项式 $P$ 化成 Fock 向量 $v_P$，与有限函数 $\Psi$ 一起形成 L66 的数据。再以该数据读取角色 $a,b$ 的双群 theta 核，得到 $\theta_{a,b}[\Psi,P](g,h)$。 [Lean 源码 · 模层核是指定模层数据的 theta 核](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=71#L69)

### L80 Modulus.generator

选取有限 idèle $t$，使其在支撑外等于 $1$，在每个 $w\in S$ 的分量生成局部理想 $\mathfrak m\mathcal O_{E,w}$。因此 $t$ 整，且约化的核由 $t$ 在 $\widehat{\mathcal O}_E$ 中生成。 [Lean 源码 · 取约化核的整 idèle 生成元](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=80#L78)

### L84 Modulus.disjoint_places_star

若 $w$ 和 $\bar w$ 都在支撑上，两个素理想都包含 $\mathfrak m$，与定义中的共轭互素条件矛盾。因此 $S\cap\bar S=\varnothing$。 [Lean 源码 · 将模的互素条件读成位置集不交](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=84#L84)

### L88 Modulus.reduction_algebraMap

整数 $a\in\mathcal O_E$ 先对角嵌入整阿代尔，再约化，所得就是 $a$ 在 $\mathcal O_E/\mathfrak m$ 中的类。这是选取整阿代尔约化时要求的相容性。 [Lean 源码 · 约化在全局整数上恢复普通商映射](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=88#L86)

### L90 Modulus.reduction_surjective

剩余环中每个类都有全局整数代表 $a$。取 $a$ 的整阿代尔像，再用 L88 即得到该类，故约化满射。 [Lean 源码 · 对每个剩余类选整数代表](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=90#L90)

### L94 Modulus.isValuationPair_resRing

先在整有限阿代尔环处理任意 $a,b$。每个位置的整数环是赋值环，两个元素中至少有一个生成包含另一个的主理想。逐位选择这个元素，以整阿代尔的幂等元 $e$ 记录选择 $b$ 的位置。于是 $(1-e)a+eb$ 整体生成同时包含 $a,b$ 的主理想。对剩余环中的两元素取整阿代尔提升，应用这一性质，再沿满射约化。幂等性、整除关系与线性组合都保持，得到剩余环中的结论。 [Lean 源码 · 沿满射传递整阿代尔的赋值对性质](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=95#L92)

### L99 Modulus.generator_spec

$t$ 是整 idèle，在模支撑外等于 $1$。对整有限阿代尔 $x$，$\operatorname{red}_{\mathfrak m}(x)=0$ 当且仅当 $x\in t\widehat{\mathcal O}_E$，即 $t^{-1}x$ 整。这些是核生成元的选取性质。 [Lean 源码 · 读取生成元的整性、支撑和约化核](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=100#L97)

### L102 Modulus.valued_generator

若 $\mathfrak m$ 在 $w$ 的重数为 $a_w$，则局部生成元是均匀化元的 $a_w$ 次幂乘单位。故其乘法估值为均匀化元估值的 $a_w$ 次幂，按该文件归一化写成 $\operatorname{exp}(-a_w)$。 [Lean 源码 · 读取局部生成元的估值](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=102#L102)

### L109 Modulus.reduction_eq_zero_iff

整有限阿代尔 $x$ 约化为零，等价于在每个模支撑位置落在该理想的局部延伸中。支撑外没有附加条件。因此这些 $x$ 正是 $\mathfrak m$ 在整有限阿代尔环生成的理想。 [Lean 源码 · 读取模层约化的理想核](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=109#L107)

### L111 Modulus.reduction_congr

若两个整有限阿代尔 $x,y$ 在 $S$ 上相等，差在 $S$ 上为零，在外部除以 $t$ 保持整，因为那里 $t=1$。所以 $t^{-1}(x-y)$ 整，由 L99 得差约化为零，两个约化相等。 [Lean 源码 · 用 $t$ 的支撑说明模层约化只看 $S$](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=113#L111)

### L115 Modulus.reduction_idem_mul

$e_S x$ 在 $S$ 上等于 $x$，且仍整，故 L111 给出 $\operatorname{red}_{\mathfrak m}(e_Sx)=\operatorname{red}_{\mathfrak m}(x)$。 [Lean 源码 · 截去支撑外分量不改变约化](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=116#L115)

### L119 Modulus.liftFn_one

常值函数 $1$ 的提升在模支撑处全整时取 $1$，条件不成立时取零。这就是支撑 $S$ 的整盒指标。 [Lean 源码 · 把常函数提升识别为局部整盒](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=119#L118)

### L121 Modulus.liftFn_single

设整中心 $x_0$ 的剩余类为 $r$。单点指标 $1_r$ 的提升为 $1$ 当且仅当 $x$ 在 $S$ 上整，并且 $e_Sx$ 与 $x_0$ 有相同模层类。由 L99、L115，这等价于 $x-x_0$ 在 $S$ 上属于 $t\widehat{\mathcal O}_E$ 的对应整格。该条件自动保证 $x$ 在 $S$ 上整。因此提升恰为以 $x_0$ 为中心、尺度 $t$ 的陪集指标。 [Lean 源码 · 用核生成元把同一余类改写成整格陪集](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=125#L121)

### L127 Modulus.apply_reduction_eq_of_algebraMap

设 $f\circ\operatorname{red}_{\mathfrak m}$ 与环同态 $g$ 在全局整数上相等。取 $\mathfrak m$ 中的非零元素 $a$。给定整有限阿代尔 $x$，按整格中的模数逼近取全局整数 $b$，使 $x-b\in a\widehat{\mathcal O}_E$。两个整阿代尔上的同态在 $a$ 的全局嵌入处都取零，故均在 $x$ 和 $b$ 上取同一值。它们在 $b$ 上相等，因而在 $x$ 上也相等。 [用全局整数模整格逼近有限阿代尔](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l118-exists_dvd_sub_algebramap) · [Lean 源码 · 用模非零整数的全局近似扩张两个同态的相等](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=131#L127)

### L133 Modulus.factor_reduction

若 $\mathfrak n\subseteq\mathfrak m$，先模 $\mathfrak n$ 约化再取到模 $\mathfrak m$ 的商，在全局整数上等于直接模 $\mathfrak m$ 约化。L127 将相等传到整有限阿代尔。 [Lean 源码 · 验证不同模层的约化相容性](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=134#L133)

### L146 模层提升的 Schwartz–Bruhat 性质

提升只看 $e_Sx$，且其非零点在 $S$ 上整，所以支撑投影包含在紧整盒中。对 $\Psi$ 按有限剩余空间的单点指标展开，L121 将每项提升变成开整格陪集的指标，因此逐项局部常值，有限和也局部常值。 [数学证明 · 局部 Schwartz–Bruhat 的三个条件](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean#l38-isschwartzbruhat) · [Lean 源码 · 将有限函数写成局部常值陪集指标的和](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=150#L146)

### L154 Modulus.localInner_liftFn

局部配对的积分域要求 $S$ 外整。两个提升的乘积在 $S$ 上也有整性要求，故积分可限到全整格 $K=\widehat{\mathcal O}_E^n$，其 Haar 体积为 $1$。从 $K$ 到 $R_{\mathfrak m}^n$ 的约化满射。各纤维是同一个核的平移，Haar 质量相等，总和为 $1$。因此

$$
\big\langle\operatorname{lift}\Psi,\operatorname{lift}\Psi'\big\rangle_S
=\frac{1}{|R_{\mathfrak m}|^n}\sum_{r\in R_{\mathfrak m}^n}\overline{\Psi(r)}\Psi'(r).
$$

[数学证明 · 有限局部配对的积分域](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean#l99-localinner) · [Lean 源码 · 用全整格上的平移对称得到剩余类平均](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=163#L152)

### L167 Modulus.primAddChar

对 $r\in R_{\mathfrak m}$ 取整提升 $\tilde r$，置 $\psi_{\mathfrak m}(r)=\psi_0(t^{-1}\tilde r)$。若换提升，两者差除以 $t$ 后整，而 $\psi_0$ 在整阿代尔上平凡。故所得与提升无关。有限加性配对的自对偶性保证它是本原字符。 [数学证明 · 整有限阿代尔的字符自对偶](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean#l43-forall_psi₀_mul_eq_one_iff) · [Lean 源码 · 用自对偶性选取本原剩余字符](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=168#L165)

### L172 Modulus.primAddChar_reduction

在输入为整阿代尔 $x$ 的约化时，可直接选 $x$ 作提升。所以 $\psi_{\mathfrak m}(\operatorname{red}_{\mathfrak m}x)=\psi_0(t^{-1}x)$。 [Lean 源码 · 以整阿代尔本身作字符的提升](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=173#L170)

### L177 Modulus.isPrimitive_primAddChar

若 $r\ne0$，它的整提升 $x$ 不在约化核中，所以 $t^{-1}x$ 不整。由字符自对偶性，存在整 $u$ 使 $\psi_0(t^{-1}xu)\ne1$。这等于 $\psi_{\mathfrak m}(r\operatorname{red}(u))$，说明由任一非零 $r$ 诱导的乘积配对字符都非平凡。 [Lean 源码 · 以约化核与有限自对偶性验证本原性](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=177#L175)

### L182 Modulus.name_char_eq_translate_projOn

给整有限向量 $u$，模层函数取 $\Psi(r)=\psi_{\mathfrak m}(r\cdot\operatorname{red}u)$。L172 说明它提升为整盒指标乘 $x\mapsto\psi_0(b\cdot x)$，其中 $b=e_St^{-1}u$。由 $S$ 与 $\bar S$ 不交，有限 Schrödinger 在 $\bar b$ 的作用只调制整盒函数，乘上的正是该字符。

用整盒单次 Schrödinger 位移对应的全数据作用，得到

$$
\operatorname{name}_S(\operatorname{lift}\Psi)f
=\varrho(\operatorname{finVec}\bar b)P^S f.
$$

[数学证明 · 共轭支撑上的位移只产生字符](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean#l207-isschwartzbruhatschrodingeract_star) · [数学证明 · 单次 Schrödinger 位移对应投影后的 Heisenberg 算子](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean#l85-spacename_schrodingeract_boxindicator) · [Lean 源码 · 展开本原字符并识别调制位移](/?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean&view=source&end=187#L179)
