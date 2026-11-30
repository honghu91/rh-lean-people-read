# 有限位 Weil 作用、直和与共轭

记 $\Theta_V$ 为 $V$ 上按标准符号空间归一化的 theta 泛函，$\omega_{a,b}(g,h)$ 为 $\operatorname{Hom}(S,T)$ 上的配对 Weil 作用。$g,h$ 分别作用于源和目标，矩阵上的作用为 $x\mapsto hxg^{-1}$。其标量角色为 $a(\det h)b(\det g)^{-1}$。 [数学证明 · 配对 Weil 作用](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l162-pairweil_apply)

### L28 detOn_star

记 $\det_A(g)$ 是在 $A$ 上取 $g$ 的局部行列式、其余各位取 $1$ 的幺元。有限标准型是单位型，故 $g^{-1}=g^*$。在 $w$ 位把这个等式取行列式，得到 $\det g_w=\overline{(\det g_{\bar w})^{-1}}$。当 $w$ 在共轭的位集 $\bar A$ 时使用此式，其余位等式两边都是 $1$。这给出 $\det_{\bar A}(g)=\overline{\det_A(g)}^{-1}$。 [Lean 源码 · 有限位逐处分量与行列式](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=29#L28)

### L31 onHom_snd_inv_mulVec

逆配对作用的 Kronecker 矩阵是 $h_f^{-1}\otimes g_f^{\mathsf T}$。由矩阵向量化公式，它把 $x=\operatorname{vec}(X)$ 变成 $\operatorname{vec}(h_f^{-1}Xg_f)$。 [引用引理 · Kronecker 矩阵的向量化公式](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l91-kronecker_mulvec_eq_mattovec) · [Lean 源码 · 有限逆作用](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=32#L31)

### L34 G.onHom_atPlace

局部取值映射保持乘积和矩阵逆，并与转置及 Kronecker 乘积交换。故配对作用在 $w$ 位的矩阵为 $h_w\otimes(g_w^{-1})^{\mathsf T}$。 [Lean 源码 · 展开局部配对矩阵](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=35#L34)

### L37 G.onHom_mem_supportedOn

若 $g_f,h_f$ 在 $A\cup\bar A$ 外都等于单位矩阵，则在这些位，上一式的两个 Kronecker 因子均为单位矩阵。因此 Hom 作用也支撑在同一位集上。 [数学证明 · 局部配对矩阵](#l34-gonhom_atplace) · [Lean 源码 · 逐位检查支撑](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=38#L37)

### L40 G.onHom_atPlace_mem

若 $g_w,h_w$ 各自保持标准整数格，则它们和各自逆矩阵的系数都整。Kronecker 矩阵 $h_w\otimes(g_w^{-1})^{\mathsf T}$ 以及其逆也具有整数系数，因而保持 Hom 上的标准整数格。 [Lean 源码 · Kronecker 矩阵与其逆的局部整性](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=41#L40)

### L45 scalarFin

对范数一的有限阿代尔标量 $\nu$，$\nu I_n$ 的共轭转置与自身相乘为 $\bar\nu\nu I_n=I_n$。取标量矩阵是乘法同态，因此得到从有限范数一群到秩 $n$ 的有限酉群的同态。 [Lean 源码 · 定义有限标量同态](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=46#L43)

### L48 commute_scalarFin

系数环交换，故对任意有限矩阵 $g$，$(\nu I)g=\nu g=g(\nu I)$。 [Lean 源码 · 标量矩阵居中](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=49#L48)

### L51 G.det_of_supportedOn

假设 $A\cap\bar A=\varnothing$ 且 $g$ 支撑在 $A\cup\bar A$ 上。将 $\det g$ 按两部分截开，得 $\det_A(g)\det_{\bar A}(g)$，因为其余位行列式为 $1$。用共轭位的关系化为 $\det_A(g)/\overline{\det_A(g)}$，再把它视为范数一阿代尔标量。 [数学证明 · 共轭位行列式](#l28-deton_star) · [Lean 源码 · 将有限行列式分成互不相交的两部分](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=54#L51)

### L56 G.mat_scalarFin

全阿代尔群元 $(1,\operatorname{scalarFin}(\nu))$ 在无穷位是 $I$，在有限位是 $\nu I$；合并就是 $(1,\nu)\,I$。 [Lean 源码 · 合并无穷位和有限位矩阵](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=57#L56)

### L59 G.onHom_scalarFin

源和目标分别由 $\nu I$、$\nu'I$ 作用时，有限位矩阵 $X$ 变成 $(\nu'I)X(\nu I)^{-1}=(\nu'/\nu)X$。无穷位作用是恒等，所以全配对作用是有限标量 $\nu'/\nu$。 [Lean 源码 · 将两个标量代入 Hom 作用](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=60#L59)

### L72 finMultiplier_onHom_left

只让源空间作用时，有限 Hom 矩阵为 $I_{\dim T}\otimes(g_f^{-1})^{\mathsf T}$，即 $\dim T$ 个同样矩阵的块对角和。有限乘子由有限行列式的群同态给出。按乘子的转置公式，转置保持各块的乘子。乘上各块得到 $\Delta_f((g,1)_{\mathrm{Hom}})=\Delta_f(g_f^{-1})^{\dim T}$。 [有限乘子的定义](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean#l169-finmultiplier) · [Lean 源码 · 转置与块对角乘子](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=75#L70)

### L77 pairWeil_eq_smul_of_projOn_eq

设 $P^A f=f$，并且 $g,h$ 为整的有限酉元，均支撑在 $A\cup\bar A$ 上。配对矩阵满足同样的整性与支撑条件，所以原 Weil 作用在 $f$ 上为恒等。配对作用仅留下 $a(\det h)b(\det g)^{-1}$。 [引用引理 · 整群作用在投影不变截面上为恒等](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l205-space%CF%89_of_mem_kf) · [Lean 源码 · 提取配对角色](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=79#L77)

### L81 projOn_pairWeil

若配对矩阵在 $A$ 上各处保持整数格，原 Weil 算子与 $P^A$ 交换。投影是线性的，也与配对角色的标量相乘交换。因此 $P^A f=f$ 蕴含 $P^A\omega_{a,b}(g,h)f=\omega_{a,b}(g,h)f$。 [Lean 源码 · 交换投影和配对作用](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=82#L81)

### L89 pairWeil_name_on

设 $A\cap\bar A=\varnothing$，$\Psi$ 是位于 $A$ 上的 Schwartz–Bruhat 函数，$g,h$ 是支撑于 $A\cup\bar A$ 的有限酉元。设 $m=\dim S$、$r=\dim T$，$d_g=\det_A(g)$、$d_h=\det_A(h)$。Hom 矩阵在 $A$ 的行列式为 $D=d_h^m/d_g^r$。原 Weil 名称公式把 $\Psi$ 换成 $X\mapsto\Psi(h^{-1}Xg)$，并给出标量 $\overline{\chi_{\mathbb A}(D)}=\upsilon(D)^{-1}|D|_{\mathbb A}^{-1/2}$。乘上配对角色，利用 $\det h=d_h/\bar d_h$ 以及 $g$ 的相应等式，即得

$$
\omega_{a,b}(g,h)(\Psi\otimes f)=
\frac{\chi_{a,m}(d_h)}{\chi_{b,r}(d_g)}
\frac{|d_g|_{\mathbb A}^{r/2}}{|d_h|_{\mathbb A}^{m/2}}\,
\Psi(h^{-1}\,\cdot\, g)\otimes f,\qquad
\chi_{a,m}(d)=a(d/\bar d)\upsilon(d)^{-m}.
$$

[引用引理 · 原 Weil 作用于局部数据](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean#l194-spaceω_name_on) · [Lean 源码 · 代入 Hom 行列式与全局角色](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=96#L86)

### L101 pairWeil_name_of_mem

令 $g,h$ 的有限分量都属于整群。一般的名称变换公式先用 Hom 有限矩阵拉回整格指标，再用其逆拉回 $\Psi$。整群保持该指标，指标数据给投影 $P^A$。最后用 $\omega P^A=P^A\omega$ 及给数据命名后投影不再改变结果，得到

$$
\omega_{a,b}(g,h)(\Psi\otimes f)
=\Psi(h_f^{-1}\,\cdot\,g_f)\otimes\omega_{a,b}(g,h)f .
$$

[一般名称变换](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean#l180-spaceomega_name) · [Lean 源码 · 保持整格时化去投影](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=104#L98)

### L115 Std.exists_theta_omega_map

设坐标变换 $D$ 带等距的标量对合 $\sigma$。它把数据半线性地送到原 Weil 模型，Heisenberg 位移参数由 $\phi^{-1}$ 变换。再施以 $\omega(g)$，参数成为 $g\phi^{-1}x$。由假设，$x$ 为 $V_1$ 的有理向量时，这一参数是 $V$ 的有理向量。因此

$$
f\longmapsto \sigma\!\left(\Theta_V\big(\omega(g)D(f)\big)\right)
$$

是复线性的，且在 $V_1$ 的有理平移下不变。$D$ 保持真空，$\omega(g)$ 保持数据内积，因而真空的归一化也保持。拉回泛函遂满足 $V_1$ 的 theta 泛函条件。唯一性给出单位模常数 $c$，使 $\Theta_{V_1}(f)=c\,\sigma(\Theta_V(\omega(g)D(f)))$。 [拉回 theta 泛函的引理](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l83-spaceisthetafunctionalcomp) · [Lean 源码 · 检查有理位移、真空与单位模常数](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=122#L112)

### L129 Space.exists_mapsTo_ratVectors

设 $V,W$ 有相同符号数据。对 $(W,V)$ 使用 Landherr 的换标架结论，得有理可逆矩阵 $a$ 和 $g$ 使 $x_V=a^{-1}x_Wg$。于是 $g(x_V^{-1}y)=x_W^{-1}ay$ 对所有有理 $y$ 成立，右侧是 $W$ 标准坐标中的有理向量。 [Landherr 的换标架公式](/proof/notes?file=src%2FLib%2FAdelic%2FLandherr%2FLandherr.lean#l91-spaceexists_eq_move) · [Lean 源码 · 将有理向量代入换标架等式](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=131#L127)

### L136 Space.theta_vacElem_eq_prod_lineTheta

设 $g$ 把标准符号空间的有理向量送入 $V$ 的有理向量。设 $k$ 是定义 $\Theta_V$ 时选择的反向阿代尔酉元，于是 $gk$ 把 $V$ 的有理向量送回 $V$。检查各标准基的像，得 $gk$ 在有理坐标中系数为有理数；其可逆性和保型性使它属于 $V$ 的有理酉群。因此 $\Theta_V\omega(g)=\Theta_V\omega(k^{-1})$。按 $\Theta_V$ 的定义，后者正是标准符号空间已归一化的 theta 泛函。把它作用于 $\varrho(x)\mathrm{vac}$，利用标准空间的归一化得到

$$
\Theta_V\bigl(\omega(g)\varrho(x)\mathrm{vac}\bigr)
=\prod_i\theta_{s_i}(x_i).
$$

[标准空间上的真空乘积](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l66-exists_isthetafunctional_signedspace) · [Lean 源码 · 检查有理矩阵并用左不变性](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=142#L133)

### L144 Space.vacElem_apply_eq_prod_lineTheta

若 $V$ 与同符号的标准空间具有相同有理坐标映射，则它们的有理向量集相同。在上一条取 $g=1$，并用数据取值的定义 $\mathrm{vac}(x)=\Theta_V(\varrho(x)\mathrm{vac})$，即得逐坐标乘积。 [数学证明 · 真空平移的乘积](#l136-spacetheta_vacelem_eq_prod_linetheta) · [Lean 源码 · 取恒等酉元](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=146#L144)

### L151 Space.theta_boxProd

假设坐标沿双射 $e$ 分成两组，符号相符，且 $V$ 的阿代尔标架经 $e$ 写成 $x_{V_1}\oplus x_{V_2}$。结论是 $\Theta_V(f_1\boxtimes f_2)=\Theta_{V_1}(f_1)\Theta_{V_2}(f_2)$。由真空平移的连续线性映射判等引理，对每个变量只需检验形如 $\omega(g_i)\varrho(y_i)\mathrm{vac}$ 的数据，其中 $g_i$ 把标准有理向量送到 $V_i$。盒积将两组 Weil 作用、平移和真空各自合并。块对角标架保证 $g_1\oplus g_2$ 把标准有理向量送到 $V$。因此两边都等于在两组坐标上乘对应的一维 theta 值。 [真空坐标上的连续线性映射判等](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l227-spaceext_of_vacelem) · [Lean 源码 · 格和直和作用逐块对齐](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=158#L148)

### L172 Space.mem_ratVectors_hom

在 Hom 的标准坐标中，把 $x$ 整理为矩阵 $X$。从标准坐标返回有理坐标要乘标架 $x_T\otimes(x_S^{-1})^{\mathsf T}$，即把 $X$ 送到 $x_T X x_S^{-1}$。所以 $x$ 为 Hom 的有理向量当且仅当此矩阵的每项来自 $E$。 [Lean 源码 · 展开 Hom 标架与有理性](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=174#L171)

### L182 homSigns_sum_target

按 $e$ 把 Hom 的行索引分成两块。每个 $(i,j)$ 的符号是目标行符号与源列符号相乘。代入 $s(e(i))$ 与对应块符号的等式，得到两块的符号函数恰为 $\operatorname{homSigns}(s',s_1)$、$\operatorname{homSigns}(s',s_2)$。 [Lean 源码 · 比较目标行块的符号](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=184#L181)

### L187 homSigns_sum_source

源坐标作直和时，按列索引分成两块。对同一目标行，代入左列的 $s_1$ 或右列的 $s_2$，即得直和上的符号函数等于两块 Hom 符号的拼接。 [Lean 源码 · 比较源列块的符号](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=188#L186)

### L190 normNegOne_inv

有限整数阿代尔单位 $\eta$ 的定义保证 $\eta\bar\eta=-1$，所以 $\eta^{-1}=-\bar\eta$。 [Lean 源码 · 所选单位的逆](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=190#L190)

### L194 negSource

把源空间的型变号后，Hom 在无穷位的标准符号反转。定义从变号空间到原空间的坐标变换，有限位乘 $\eta^{-1}$，无穷位保持坐标。有限标准型在这次伸缩下乘以 $-1$，因为 $\eta^{-1}\overline{\eta^{-1}}=-1$，并且有限单位保持整数格。无穷位本身的符号反转使配对同样反号。因此变换把 Heisenberg 字符换成复共轭，并保持真空所需的格和高斯条件，构成标量对合为复共轭的标准坐标变换。 [Lean 源码 · 检查变号形式、整数格与 Heisenberg 字符](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=198#L192)

### L200 weilMultiplier_neg

同一阿代尔矩阵从符号 $t$ 改为 $-t$ 时，无穷位乘子中原先取共轭的行与取原值的行交换角色。按 $\upsilon$ 的无穷位乘积公式，两种取值的差给行列式的 $\upsilon$ 因子。有限矩阵保持相同，用 $\upsilon$ 与有限乘子共轭的关系配成同一个全阿代尔因子。于是若 $g$ 是 $g_1$ 对应的变号群元，

$$
\overline{\Delta(g_1)}=\upsilon_{U(1)}(\det g_1)\Delta(g).
$$

[Lean 源码 · 分别比较无穷位和有限位乘子](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=203#L200)

### L206 G.det_neg

将酉群的型取负只改保型条件所用的符号，原矩阵不变，因此行列式不变。 [Lean 源码 · 读取变号群元的行列式](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=206#L205)

### L210 pairWeil_negSource

记 $D$ 为上述共轭半线性变换。它在坐标上乘标量，故与 Hom 的矩阵运算交换。用乘子的变号式比较 $D$ 与原 Weil 作用的交换关系，额外因子是 $\upsilon_{U(1)}(\det(h\otimes(g^{-1})^{\mathsf T}))$，即 $\upsilon_{U(1)}(\det h)^m\upsilon_{U(1)}(\det g)^{-r}$，其中 $m=\dim S$、$r=\dim T$。同时，原配对角色经过 $D$ 变为其共轭，单位模角色的共轭就是其逆。合并得

$$
D\bigl(\omega_{a,b}(g,h)f\bigr)=
\omega_{a^{-1}\upsilon_{U(1)}^m,\,b^{-1}\upsilon_{U(1)}^r}(g^-,h)D(f).
$$

[数学证明 · Weil 乘子的变号式](#l200-weilmultiplier_neg) · [Lean 源码 · 代入 Hom 行列式并合并角色](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=213#L208)

### L219 exists_theta_negSource

源空间变号时，其标架也按范数为 $-1$ 的有限单位伸缩。在 $x_T X x_S^{-1}$ 中，变换 $D$ 的有限标量与源标架的改动抵消。因此 $D$ 所对应的坐标变换把变号空间的有理向量送入原空间的有理向量。对 theta 泛函拉回引理取 $g=1$、$\sigma$ 为共轭，调整单位模常数后得到 $\Theta_{S^-,T}(cD(f))=\overline{\Theta_{S,T}(f)}$，同一个 $c$ 适用于全部 $f$。 [数学证明 · 有理矩阵条件](#l172-spacemem_ratvectors_hom) · [数学证明 · 半线性拉回](#l115-stdexists_theta_omega_map) · [Lean 源码 · 代入标架和标量](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=221#L217)

### L226 theta_boxProd_target

设目标标架在 $e$ 下为 $x_{V_1}\oplus x_{V_2}$。将 $\operatorname{Hom}(T,V)$ 按行分块，其标架 $x_V\otimes(x_T^{-1})^{\mathsf T}$ 在同一分块下成为两块 Hom 标架的直和。符号也按行拆分。用 theta 盒积引理得 $\Theta_{T,V}(f\boxtimes f')=\Theta_{T,V_1}(f)\Theta_{T,V_2}(f')$。 [数学证明 · 直和上的 theta 盒积](#l151-spacetheta_boxprod) · [Lean 源码 · 目标标架的分块](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=228#L223)

### L232 theta_boxProd_source

源为 $V_1\oplus V_2$ 时，源的逆转置标架仍是两个逆转置标架的块对角和。Hom 按列分块，因而符合 theta 盒积引理的标架与符号条件。结论为 $\Theta_{V_1\oplus V_2,T}(f\boxtimes f')=\Theta_{V_1,T}(f)\Theta_{V_2,T}(f')$。 [数学证明 · 直和上的 theta 盒积](#l151-spacetheta_boxprod) · [Lean 源码 · 源标架的分块](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=233#L230)

### L238 pairWeil_boxProd_source

源作用为 $g_1\oplus g_2$ 时，原 Weil 作用由盒积公式在两组列上分别运算。又有 $\det(g_1\oplus g_2)=\det g_1\det g_2$，故整体角色为

$$
(bb')(\det h)\,a(\det(g_1\oplus g_2))^{-1}
=\bigl[b(\det h)a(\det g_1)^{-1}\bigr]
\bigl[b'(\det h)a(\det g_2)^{-1}\bigr].
$$

利用盒积的双线性将两项分别收入对应列块的配对作用中。 [Lean 源码 · 分解配对 Weil 作用的源侧角色](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=241#L235)

### L246 pairWeil_boxProd_target

假设 $g$ 在 $e$ 给出的目标分块下是 $g_1\oplus g_2$。原 Weil 作用在两组行上分别运算。对块等式取行列式得到 $\det g=\det g_1\det g_2$，所以整体角色 $a(\det g)(bb')(\det h)^{-1}$ 是两组行的角色 $a(\det g_1)b(\det h)^{-1}$ 与 $a(\det g_2)b'(\det h)^{-1}$ 的积。盒积的双线性给出所求恒等式。 [Lean 源码 · 分解配对 Weil 作用的目标侧角色](/?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean&view=source&end=250#L243)
