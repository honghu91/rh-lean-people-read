# 从有限 Weil 余循环到 theta 泛函

## 有限乘子的归一化

### L21 stdLattice.finProjAction

有限酉矩阵作用在有限向量上保持 Hermitian 配对，因此保持 Heisenberg 字符。行列式的有限 idèle 绝对值为 $1$，由矩阵换元也保持格测度。取有限乘子 $\Delta_f(g)$，它在标准紧开群的右陪集上局部常值，单位处为 $1$，逆元处为其复共轭。将相应真空积分乘上三个乘子得到余循环，便能把矩阵作用与这个乘子及余循环组成一组数据。 [数学证明 · 有限矩阵的 Haar 换元](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean#l66-map_mulvec_haar_finadele) · [Lean 源码 · 验证作用、测度和乘子公理](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=28#L18)

### L33 stdLattice.exists_gauss_sum_finProjAction

记 $K=\widehat{\mathcal O}_E^{\,n}$，$\tau$ 为有限迹一元。对有限酉元 $g,s$，余循环中的双重真空积分支撑在

$$
M=\{(x,y):sx\in K,\ (gs)y\in K,\ x+y\in K\}.
$$

这是紧的整阿代尔模。三个真空函数在支撑上都是半字符。因为 $s,gs$ 保持配对，可将前两个半字符写成 $x,y$ 的半字符。使用半字符加法公式和整格上半字符的平方为 $1$，整个被积函数在 $M$ 上变成 $\psi_0(\bar\tau\,y^*x)$。 [数学证明 · 半字符的加法式](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean#l51-stdlatticesemichar_add) · [Lean 源码 · 识别三段真空支撑及余下的字符](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=57#L37)

令 $H=M\cap(K\times K)$，$Q=M/H$。$H$ 开而 $M$ 紧，故 $Q$ 有限。字符在 $H$ 的平移下不变。对 $(a,b)\in H$，$y^*x$ 的变化量为 $y^*a+b^*x+b^*a$。第一项可写作 $(x+y)^*a-(sx)^*(sa)$，第二项可写作 $b^*(x+y)-((gs)b)^*((gs)y)$，这些项都整。故可对每个陪集取代表定义 $\gamma(q)=\bar\tau y^*x$，其字符值确定。乘整标量 $t$ 时，配对乘 $\bar t t$，从而 $\psi_0(\gamma(tq))=\psi_0(\bar t t\,\gamma(q))$。若 $ts^{-1}$ 逐项整，则 $tx=(ts^{-1})(sx)$ 整，$ty=t(x+y)-tx$ 也整，故 $tq=0$。 [Lean 源码 · 比较陪集代表并检查模的标量作用](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=64#L54)

积分因此等于 $\operatorname{vol}(H)\sum_{q\in Q}\psi_0(\gamma(q))$。又

$$
H=(K\cap s^{-1}K)\times(K\cap(gs)^{-1}K),
$$

其体积等于 $|\Delta_f(s)|^{-2}|\Delta_f(gs)|^{-2}$。代入余循环的乘子，利用 $\Delta_f(a^{-1})=\overline{\Delta_f(a)}$，得到

$$
c(g,s)\Delta_f(s^{-1})\Delta_f(gs)
=\Delta_f(g)\sum_{q\in Q}\psi_0(\gamma(q)).
$$

[数学证明 · 整格交的体积](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean#l156-latticemeasure_inter_eq_glmultiplier) · [Lean 源码 · 按有限陪集积分并消去体积因子](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=48#L41)

[Lean 源码](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=64#L33)

### L69 stdLattice.finProjAction_cocycle_eq_one_of_mem

若 $s$ 属于标准紧开群，则 $s^{-1}$ 整。在 Gauss 和公式中取 $t=1$，得到 $Q$ 只有零元。标量关系在 $t=0$ 时给出 $\psi_0(\gamma(0))=1$，故 Gauss 和为 $1$。同时 $\Delta_f(s^{-1})=1$，且乘子在这个右平移下不变，所以 $\Delta_f(gs)=\Delta_f(g)$。消去非零的 $\Delta_f(g)$，即得 $c(g,s)=1$。 [Lean 源码 · 用紧群整性使有限 Gauss 和只剩零元](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=75#L69)

### L80 stdLattice.mem_cocycleRadical

令 $R=\{s:c(g,s)=1\ \forall g\}$。这是子群，L69 表明标准紧开群包含于 $R$。有限阿代尔群元只在有限个位点不整，由局部支撑生成引理，足以处理支撑在一对 $\{w,\bar w\}$ 的 $s$。若 $w\ne\bar w$，选局部饱和基矩阵 $A$，使 $A$ 与 $s_w^{-1}A$ 都整。令 $a$ 为把 $A^{-1}$ 嵌入该分裂位得到的酉元。$a^{-1}$ 在 $w$ 的分量是 $A$，而 $(as)^{-1}$ 在 $w$ 的分量为 $s_w^{-1}A$，所以两者都在 $w$ 整。只要证明 $a$、$as$ 属于 $R$，由子群性质便有 $s\in R$。因此在分裂位可假设 $s^{-1}$ 在 $w$ 整。 [数学证明 · 余循环根基是子群](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean#l61-heisenbergisvacuumcocycleradical) · [引用引理 · 有限群由局部支撑元和紧群生成](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean#l114-gfmem_of_kf_le_of_supportedon_le) · [Lean 源码 · 归约到一个共轭位点对](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=86#L77)

对任意 $g$，因 $c(g,1)=1$，所构造的 Weil 算子都保持模型内积。把三重算子公式作用到单位范数的真空上，得到 $|c(g,s)|=1$。将 $g$ 分解成支撑在 $\{w,\bar w\}$ 的因子和在该处为单位的因子。后一个因子与 $s$ 交换。利用支撑不交时的乘子乘法公式，在 Gauss 恒等式两边消去这个因子的乘子。再取 $t=e_{\{\bar w\}^c}$。由支撑和分裂位的归约，$t s^{-1}$ 整，故 $t$ 杀掉 $Q$，对每个 $q$ 有 $q=(1-t)q$。 [三个 Weil 算子的余循环公式](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean#l33-heisenbergisvacuumweilop_triple) · [Weil 算子保持内积的条件](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean#l52-heisenbergisvacuummodelinner_weilop) · [Lean 源码 · 从三重算子取模并消去外部乘子，再用坐标投影限制 Gauss 模](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=97#L87)

若 $w\ne\bar w$，则 $\overline{1-t}(1-t)=0$。Gauss 字符的标量关系说明每个 $\psi_0(\gamma(q))$ 都为 $1$，所以 Gauss 和是正整数。分裂位乘子的相位是局部行列式角色的共轭，Gauss 和等式中的行列式角色按乘法相消，剩下正实因子。于是 $c(g,s)$ 是正实数，其模又为 $1$，故为 $1$。 [数学证明 · 分裂支集上的有限乘子](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean#l195-finmultiplier_eq_of_supportedon) · [Lean 源码 · 用互补投影的零范数消去 Gauss 字符](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=102#L98)

若 $w=\bar w$，写 $q_w=r^2$，其中 $r\equiv3\pmod4$。在这一位，分裂角色在均匀化元上等于 $-1$，故 Gauss 恒等式中的各局部乘子均为 $(-r)$ 的非负整数次幂。$Q$ 被支撑在 $w$ 以外的 $t$ 杀掉。因 $w$ 的剩余特征为奇数，在 $w$ 取 $2$、其他位取 $1$ 的整阿代尔元可逆，并且在 $Q$ 上的作用与乘 $2$ 相同。因此 $Q$ 无二阶挠元。取满足 $i^2=-1$、$\bar i i=1$ 的整元 $i$。乘 $i$ 给出 $f$，满足 $f^2(q)=-q$，并保持 Gauss 字符。字符值都是单位根，在零元处为 $1$。取整阿代尔单位 $u$，使 $\bar u u=-1$，则乘 $u$ 置换 $Q$，并把字符值取共轭，故 Gauss 和为实数。由于 $-r\equiv1\pmod4$，Gauss 恒等式满足四元轨道符号引理的条件，得到 $c(g,s)=1$。两个局部情形都已证，故有限余循环恒为 $1$。 [数学证明 · 共轭不变位点的剩余域大小](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FInertResidue.lean#l23-stablyunramexists_sq_eq_q_of_inert) · [数学证明 · 局部均匀化元的乘子幂次](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean#l146-glmultiplier_eq_pow_of_local) · [数学证明 · 四元轨道的 Gauss 和符号](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FGaussSumSign.lean#l11-eq_one_of_orbits) · [Lean 源码 · 检查四元轨道与实 Gauss 和的条件](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=116#L103)

[Lean 源码](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=116#L80)

### L120 finAction

沿用有限矩阵作用与有限乘子。把刚证明的余循环恒为 $1$ 代入结构，得到平凡余循环的有限作用，可据此构造真正的 Weil 表示。 [Lean 源码 · 用已证余循环恒等式组装有限作用](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=121#L118)

### L129 weilMultiplier

在每个无穷位取负符号主块行列式的共轭，再同有限乘子相乘。该乘积就是全阿代尔乘子 $\Delta(g)$。 [Lean 源码 · 定义实、有限乘子的乘积](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=129#L127)

### L135 vacuumMeasure

将实真空测度与有限格测度的积沿阿代尔坐标同构推进。这是加法群同构的 Haar 测度推进，故得到阿代尔真空 Haar 测度。 [数学证明 · 阿代尔 Heisenberg 坐标分解](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean#l254-adelicsum) · [Lean 源码 · 推进实、有限乘积测度](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=136#L133)

### L138 isVacuum_vacuumFn

$\mathrm{vacuumFn}$ 在阿代尔正交和下分为实真空与有限真空。因此正交和的真空构造使它成为推进测度的真空。 [数学证明 · 真空在正交和下相乘](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean#l76-heisenbergorthogonalsumisvacuum) · [Lean 源码 · 应用正交和的真空公理](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=139#L138)

### L146 阿代尔酉群的矩阵作用

将群元识别为阿代尔酉矩阵并乘向量。单位矩阵固定向量，矩阵乘积对应作用复合，且每个矩阵乘法对向量加法保持，因此这是分配的群作用。 [Lean 源码 · 沿酉矩阵同构继承矩阵作用](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source#L146)

### L148 smul_eq_mat_mulVec

上面继承的群作用对 $g,x$ 定义为 $g$ 的底层矩阵乘 $x$，所以两种记法逐点相等。 [Lean 源码 · 展开阿代尔矩阵作用](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source#L148)

### L150 阿代尔矩阵作用的连续性

从群元取底层矩阵连续。有限维矩阵作用由坐标上的有限和与乘积组成，因此群元与向量的联合作用连续。 [Lean 源码 · 通过矩阵表达式得到连续群作用](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source#L150)

### L158 adelicAction

在阿代尔正交和坐标下，群作用分成实块酉作用与有限阿代尔酉作用。两者保持相应字符和测度，故全作用保持全字符和真空测度。乘子是实与有限乘子的积，因此连续、单位处为 $1$，且逆元处取共轭。

将全阿代尔的余循环双积分换到实、有限乘积坐标。群作用、真空和字符都分解，被积函数成为两个因子，积分也成为实与有限余循环的两个积分。乘上各自的三个乘子后，实公式和有限公式均给出 $1$。因此全阿代尔作用的余循环平凡。 [数学证明 · 阿代尔矩阵作用的实有限分解](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean#l267-mat_mulvec_adelicsum) · [Lean 源码 · 分离双积分并应用实与有限余循环公式](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=168#L154)

## 有理平移、Fourier 系数与 theta 泛函

### L177 Space.ratVectors

对空间 $V=(J,X)$，将每个有理向量 $v$ 逐项嵌入阿代尔，再左乘 $X^{-1}$。这个加法映射的像就是标准坐标下的有理点群 $\Lambda_V$。 [Lean 源码 · 定义有理点群为坐标映射的像](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=177#L175)

### L180 Space.mem_ratVectors_iff

$y$ 属于 $\Lambda_V$，恰好存在有理 $v$ 使 $y=X^{-1}v$。两侧乘 $X$，等价于 $Xy$ 属于通常的对角有理点格。 [Lean 源码 · 用可逆标架转换有理成员条件](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=181#L179)

### L183 空间有理点的紧商

线性同胚 $v\mapsto X^{-1}v$ 把通常的对角有理格送到 $\Lambda_V$。故它诱导两个阿代尔加法商之间的同胚。标准有理格的加法商紧，因而 $\mathbb A_E^n/\Lambda_V$ 紧。 [Lean 源码 · 将标准有理格的紧商经标架同胚移来](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=185#L183)

### L189 Space.beta_vecAtPoint_eq_one

对两个有理向量，用 $X^{-1}$ 变换到标准坐标后，标准型配对等于原有理型配对。Heisenberg 字符的参数因此是有理元素的阿代尔像。全局加性字符在有理对角像上平凡，所以该 Heisenberg 字符值为 $1$。 [数学证明 · 全局字符在有理对角像上平凡](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean#l62-psi_toadele) · [Lean 源码 · 将标准型配对还原为有理型配对](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=190#L189)

### L194 Space.IsRatInvariant

称有界泛函 $\ell$ 有理不变，若对每个 $\gamma\in\Lambda_V$ 和任意模型数据 $v$，都有 $\ell(\varrho(\gamma)v)=\ell(v)$。 [Lean 源码 · 定义有理 Heisenberg 不变性](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=194#L192)

### L198 Space.IsThetaFunctional

一个 theta 泛函首先是有理不变泛函。另要求对真空 $e$ 的位移矩阵系数 $x\mapsto\theta(\varrho(x)e)$，其模长平方在紧商 $\mathbb A_E^n/\Lambda_V$ 上的 Haar 概率平均为 $1$。 [Lean 源码 · 有理不变性与真空系数的归一化](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=199#L196)

### L206 Space.isDualFamily_beta_sq

对有理向量 $\xi$ 定义 $\chi_\xi(x)=\beta(x,X^{-1}\xi)^2$。它是 $x$ 的连续单位模字符，也关于 $\xi$ 将加法变成乘法。由于有理点之间的字符值为 $1$，它对 $\Lambda_V$ 周期。它的全局加性参数是 $j\,\xi^*J Xx$。

若所有 $\chi_\xi(x)$ 都为 $1$，由于 $j$ 非零、$J$ 有理可逆，可让有理参数逐个测试 $Xx$ 的各坐标乘任意有理标量。对角数域在全局字符配对下的消去子是自身，所以 $Xx$ 是对角有理向量，$x\in\Lambda_V$。反向若固定 $\xi$ 对所有 $x$ 都取值 $1$，全阿代尔加性配对的非退化性给出 $j\,\xi^*J=0$，故 $\xi=0$。由此得到分离商点的对偶字符族。 [数学证明 · 有理点的消去子与全局非退化性](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean#l74-mem_ratadeles_of_psi) · [Lean 源码 · 分别沿有理及阿代尔坐标检验两侧的消去子](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=217#L206)

### L219 Space.summable_modelInner

在 Wiener 求和界中取 $W_1=W$、方向映射为恒等，令 $T(v)=\langle f',v\rangle$，并取非零零点值的真空 $e$。再生公式说明 $\big|\langle f',\varrho(z+x)e\rangle\big|=|f'(z+x)|$，而 $f'$ 可积，故满足该求和界的条件。将参数映射取为 $\xi\mapsto X^{-1}\xi$。它映入任意紧集的有理点只有有限个，所以 $\sum_{\xi\in E^n}|\langle f',\varrho(X^{-1}\xi)f\rangle|$ 有限。 [数学证明 · Wiener 型求和界](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean#l37-heisenbergisvacuumwiener_bound) · [Lean 源码 · 用真空再生与有理格的离散性取得绝对和](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=223#L219)

### L229 Space.IsRatInvariant.isContPeriodic

对有理不变泛函 $\ell,\ell'$，考虑

$$
F_{f,f'}(x)=\ell(\varrho(x)f)\overline{\ell'(\varrho(x)f')}.
$$

它连续。若把 $x$ 平移一个有理向量，可在两个泛函中分别使用 Heisenberg 乘法和有理不变性。两者产生同一个单位模相位，第二个随复共轭取逆，故乘积保持不变。于是 $F_{f,f'}$ 是商空间上的连续函数。 [Lean 源码 · 对两泛函使用有理不变性并消去相位](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=231#L227)

### L235 Space.IsRatInvariant.quotMean_eq

将 $F_{f,f'}$ 的商平均视为对 $(f',f)$ 的半双线性形式。紧商上的连续性保证各个被积函数可积。同时施加任意 $\varrho(y)$ 到 $f,f'$，被积函数只平移 $x$，因为 Heisenberg 乘法的同一相位在共轭乘积中相消。Haar 平均平移不变，故该形式在 Heisenberg 作用下不变。按不变积分形式的唯一性，它等于 $c\langle f',f\rangle$，其中 $c$ 是取两端为真空时的同一个平均。 [数学证明 · Heisenberg 不变积分形式的唯一性](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l229-heisenbergisvacuumintegral_form_eq_mul_modelinner) · [Lean 源码 · 验证商平均内积的共同平移不变性](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=238#L233)

### L240 Space.IsRatInvariant.hasSum_modelInner

以 $\chi_\xi(x)=\beta(x,X^{-1}\xi)^2$ 为对偶字符。由 $\ell$ 的有理不变性，将 $f$ 换为 $\varrho(X^{-1}\xi)f$ 时，$F_{f,f'}(x)$ 恰乘 $\chi_\xi(x)$。具体地，移动有理位移到 $\varrho(x)$ 的左侧产生交换因子 $\beta(x,X^{-1}\xi)^2$，然后可在 $\ell$ 中去掉该有理位移。因此 Fourier 系数 $\operatorname{mean}(\chi_\xi F_{f,f'})$ 由上一条等于 $c\langle f',\varrho(X^{-1}\xi)f\rangle$。

这族系数绝对可和。于 $x=0$ 用 Fourier 反演，此时每个字符为 $1$，得到

$$
\sum_{\xi\in E^n}c\langle f',\varrho(X^{-1}\xi)f\rangle
=\ell(f)\overline{\ell'(f')}.
$$

[数学证明 · 绝对可和系数的 Fourier 反演](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean#l66-isdualfamilyfourier_inversion) · [Lean 源码 · 用商平均式识别系数并在零处反演](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=244#L240)

### L253 Space.exists_isThetaFunctional

对有理不变泛函 $\ell$，取两端都为 $\ell$，其真空平方商平均 $c$ 非负。若 $c=0$，上条求和式给出对任意 $f$，$|\ell(f)|^2=0$，所以 $\ell=0$。若 $c>0$，除以 $\sqrt c$ 可归一化成 theta 泛函。因此只需产生非零有理不变泛函。 [Lean 源码 · 说明真空平均为零时泛函为零，否则可归一化](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=258#L248)

固定模型向量 $u$，取

$$
\Lambda_u(f)=\sum_{\xi\in E^n}\langle u,\varrho(X^{-1}\xi)f\rangle .
$$

对每个 $f$ 此和绝对收敛。有限部分和是有界线性泛函，由一致有界原理，其逐点极限也是有界线性泛函。对有理位移作用在 $f$ 上时，有理点之间的字符值为 $1$，故只重排 $\xi$，$\Lambda_u$ 有理不变。 [Lean 源码 · 用绝对可和的平移系数构造连续有理不变泛函](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=264#L259)

要看到某个 $\Lambda_u$ 非零，令 $u_a=\varrho(-a)e$。将同一个 $\varrho(a)$ 作用在内积两端，得到

$$
\Lambda_{u_a}(u_a)=\sum_{\xi\in E^n}
\chi_\xi(a)\langle e,\varrho(X^{-1}\xi)e\rangle .
$$

系数绝对可和，所以可逐项取商平均。非零 $\xi$ 的字符平均为零，零项为 $\langle e,e\rangle=1$。总平均是 $1$，故至少有一个 $a$ 使此值非零。选该泛函并归一化，得到 theta 泛函。 [数学证明 · 字符级数取商平均只留零项](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean#l50-isdualfamilytsum_coeff_eq_quotmean) · [Lean 源码 · 用真空平移和零频率证明存在非零泛函](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=264#L261)

[Lean 源码](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=264#L253)

### L270 Space.IsThetaFunctional.exists_eq_apply_smul

设 $\theta$ 已按真空条件归一化。它非零，故可选 $u$ 使 $\theta(u)=1$。任给有理不变泛函 $\ell$，在前面的 Fourier 求和式中取 $f'=u$，第二泛函取 $\theta$。于是 $\ell(f)$ 等于一个真空混合平均常数 $c$ 乘 $\sum_\xi\langle u,\varrho(X^{-1}\xi)f\rangle$。对两泛函都取 $\theta$，归一化使常数为 $1$，故同一个和等于 $\theta(f)$。因此 $\ell(f)=c\theta(f)$。取 $f=u$ 得 $c=\ell(u)$，从而 $\ell=\ell(u)\theta$。 [Lean 源码 · 比较两种泛函的同一有理级数，再在 $u$ 取值](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=273#L270)

### L277 Space.IsThetaFunctional.eq_smul

取上面共同选出的 $u$，令 $c=\ell(u)$。则上一条直接给出 $\ell=c\theta$，即所有有理不变泛函都属于同一直线。 [Lean 源码 · 用共同测试向量求比例系数](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=278#L275)

### L280 Space.IsThetaFunctional.injective_apply_heisOp

若两个数据在每个 Heisenberg 位移后的 theta 值相等，取差 $f$，则 $\theta(\varrho(x)f)=0$ 对所有 $x$ 成立。将两个泛函都取 $\theta$ 的商平均内积等式用于 $f,f$。真空归一化令比例因子为 $1$，故 $\langle f,f\rangle$ 等于全零函数的平均，即为零。由模型内积正定性，$f=0$，所以这些坐标求值分离原数据。 [Lean 源码 · 用归一化商平均恢复数据自内积](/?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean&view=source&end=282#L280)
