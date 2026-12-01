# 同源映射、theta 族与切空间结构

### L30 exists_factor_through_isogeny

设 $k$ 为 Artin 环，$f$ 为同源映射，$g$ 为到阿贝尔概形的群同态，并假设在每个有限 Noether 局部 $k$ 代数的取值点上，$g$ 杀掉 $f$ 的核。核的有限坐标环引理给出 $\ker f=\operatorname{Spec}S$，其中 $S$ 在 $k$ 上模有限。由零截面的闭浸入条件，$g$ 在核上为零等价于零截面的定义理想在 $S$ 中的像为零。$S$ 是 Artin 环，其各素点处的局部化是局部直积分量，仍在 $k$ 上模有限，并且 Noether。将假设用于这些局部化的取值点，便知该理想在各局部化中的像为零。局部化检测零元，故 $g|_{\ker f}=0$。 [同源核的有限坐标环](/proof/notes?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean#l155-exists_finite_kernel_ring)
 
以 $f(x)=y$ 作为提升关系。两个提升之差在核中，故它们的 $g$ 像相同。$f$ 有限、平坦、满射，因此提供 fpqc 局部提升。用 exists_hom_of_rel 沿此覆盖下降 $g$。提升关系与群运算相容，所以下降的态射 $j$ 也是群同态。对 $y=f(x)$ 得 $f\gg j=g$。 [由局部提升关系下降态射](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FConstantFunctions.lean#l36-exists_hom_of_rel) · [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=42#L30)

### L49 finite_flat_of_quasiFinite

**选取基变换。** 因源适当而目标分离，$f$ 适当，配合局部拟有限性，由 IsFinite.of_isProper_of_locallyQuasiFinite 得 $f$ 有限。取底环 $R$ 的闭点以上、$B$ 的零截面所经点的仿射开邻域 $\operatorname{Spec}L$。在其对应素理想之下，选含 $\mathfrak m_R L$ 的极小素理想 $\mathfrak q$，并置 $D=L_{\mathfrak q}$。$B/R$ 光滑，故剩余域纤维几何约化；因此 $\mathfrak m_R D$ 根式，且由极小性其根是 $\mathfrak m_D$，所以 $\mathfrak m_R D=\mathfrak m_D$。$u:\operatorname{Spec}D\to B$ 作为开嵌入与局部化的复合是平坦的。$D$ 在 $R$ 上平坦，且结构映射局部，故忠实平坦。
 
**该处平坦。** 将 $f$ 沿 $u$ 拉回为 $\operatorname{Spec}P\to\operatorname{Spec}D$。$P$ 是有限且有限呈示的 $D$ 模，来自有限态射和局部有限呈示性。另一方面，$P$ 对 $R$ 平坦，因为到 $A$ 的投影是平坦 $u$ 的基变换，而 $A/R$ 光滑。由 $R$ 平坦性，$\mathfrak m_R\otimes_R P\to P$ 单射。由 $\mathfrak m_R D=\mathfrak m_D$ 及张量右正合性，该映射分解为到 $\mathfrak m_D\otimes_D P$ 的满射，接自然乘法映射。故后一映射单射；由 free_of_maximalIdeal_rTensor_injective，$P$ 为自由 $D$ 模，因而平坦。
 
**下降。** 取 $q:A\times_S\operatorname{Spec}D\to B$，其中 $S=\operatorname{Spec}R$，$q(a,d)=f(a)+u(d)$。为证平坦，将它写成 $u$ 沿 $A$ 的基变换、在 $A\times_S B$ 上按 $f(a)$ 平移第二坐标的自同构，以及到 $B$ 的投影的复合。投影由 $A\to S$ 的平坦性为平坦。为证满射，先沿 $\operatorname{Spec}D$ 基变换 $f$，再在 $B\times_S\operatorname{Spec}D$ 上按 $u(d)$ 平移第一坐标，最后沿忠实平坦的投影到 $B$，三步均满射。把 $f$ 沿 $q$ 拉回，条件 $f(x)=f(a)+u(d)$ 等价于 $f(x-a)=u(d)$。因此拉回是已证平坦的 $\operatorname{Spec}P\to\operatorname{Spec}D$ 沿 $A$ 的基变换。由忠实平坦下降，$f$ 平坦。连同有限性和满射性，得 $f$ 为同源映射。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=90#L49)

### L100 Uniformisation.linear_ext

由指数映射可加且核为周期格，$F-G$ 的值落在 $u.L$。它仍是连续映射。源 $V'$ 连通而格全不连通，所以该映射恒等于零点处的值；线性给零点处为 $0$，故 $F=G$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=102#L100)

### L107 relIndex_comap_lattice

设 $F$ 为有限维复空间的单射线性自映射，且 $F(L)\subseteq L$。由有限维性，$F$ 可逆。把 $L$ 的整数基沿 $F^{-1}$ 传到 $F^{-1}L$。在这两套基下，$L\hookrightarrow F^{-1}L$ 的整数坐标矩阵由 $F$ 作用于原格基的坐标给出。因此相对指数等于该行列式的绝对值，而同一矩阵也是 $F$ 限制标量到实数后的矩阵，因为全秩格基给出实基。实行列式为复行列式的域范数 $\det F\,\overline{\det F}$，它非负，故这也是所求指数。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=114#L107)

### L119 Uniformisation.card_torsion

设 $m\ne0$。均匀化满射且核为 $L$，所以乘 $m$ 的核对应 $V/L$ 中的 $m^{-1}L/L$，其基数等于相对指数。对复标量算子 $m\operatorname{id}$ 用 relIndex_comap_lattice。其复行列式为 $m^{\dim_\mathbb C V}$，乘上共轭，得到 $m^{2\dim_\mathbb C V}$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=124#L119)

### L135 ThetaFamily

指定 $S$ 上的阿贝尔概形 $A$ 与 $\mathcal O_E$ 作用、给出射影嵌入的有坐标线丛 $N$，以及从水平扭群到截面的线性映射 $\eta$。要求每次在局部环上的群基变换都存在相应 theta 结构，$N$ 的 Picard 类满足 PEL 类恒等式，相对维数等于 abelianDim。还要求每个整数 $b$ 与局部环点都有指定签名的 Lie 图。最后，两个仿射点在 $\operatorname{Spec}\mathcal O_E$ 的像以及所有水平截面的拉回线丛相同时，二者相等。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=151#L135)

### L158 ThetaObject

对固定族 $X$，在测试概形 $T$ 上的对象就是一个到族底空间 $Z$ 的态射，作为后续拉回族的参数。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source#L158)

### L166 ThetaObject.groupScheme

沿对象的态射 $x$ 拉回 $X.A$，在纤维积上使用群、整数环作用和阿贝尔概形的基变换结构。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source#L166)

### L170 ThetaObject.toFamily

伴随 mapPullbackAdj 的余单位在 $X.A$ 处给出拉回概形到原群概形的投影，把它视为 $Z$ 上的态射即可。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source#L170)

### L172 ThetaObject.isGroupBaseChange

对上述余单位应用 isGroupBaseChange_counit，其笛卡儿方块是原拉回方块，点上的投影与整数环作用相容。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source#L172)

### L174 ThetaObject.smoothOfRelativeDimension

展开 groupScheme。族的相对维数由 relative_dim 给定，光滑且固定相对维数的性质在基变换下保持。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=175#L174)

### L181 ThetaObject.lineBundle

沿 $x$ 的群概形到原族群概形的投影 $x.\operatorname{toFamily}$ 拉回 $N$，并一并拉回其坐标数据。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source#L181)

### L183 ThetaObject.isProjEmbedding

用 isGroupBaseChange 的拉回方块对 $X.\mathrm{embeds}$ 基变换，得到对象的相对射影嵌入。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=184#L183)

### L188 ThetaObject.levelPoints

先用 $X.\eta$ 取族的水平截面，再用群基变换的线性拉回把它变成对象上的截面。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source#L188)

### L190 ThetaObject.levelPoints_comp_toFamily

群基变换的 pullSection_comp 表明拉回截面与原截面按底态射组成交换方块。应用于 $X.\eta(l)$ 即得。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=191#L190)

### L193 ThetaObject.hasClassLaws

用 atPoint_picClass_pull 将对象中点拉回的 Picard 类写成族中相应点的拉回。群基变换保持加法、零点与整数环标量，故平行四边形律、配对伴随关系及对角公式全部化为 $X.\mathrm{classLaws}$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=195#L193)

### L199 ThetaObject.pairing_pow_smul_adjoint

先证一次作用。对每个整数 $b$ 比较 $\langle(\beta-b)y,z\rangle$ 与 $\langle y,(\bar\beta-b)z\rangle$。$b=0$ 为 PEL 伴随律。$b=1$ 用 $\bar\beta=1-\beta$、配对对称以及取负变号；取负变号本身由配对平行四边形律在中心为零时得出。对两侧分别在 $b$ 及相邻整数用 pairing_add_add_pairing_sub，得到同一递推关系，下一项与上一项之和为当前项的两倍。故由整数的双向递推（Polynomial.Chebyshev.induct），任意 $b$ 的一次公式成立。再对 $k$ 作归纳，零次幂为单位；后继时先用归纳假设移过已有幂，再用一次公式移过剩余一因子，合并为右边的后一幂。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=208#L199)

### L212 ThetaObject.IsPullbackAlong

规定 $x'=x\circ b$ 为拉回沿 $b$ 的见证。Lean 中复合按先 $b$ 后 $x$ 书写。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source#L212)

### L220 ThetaObject.IsPullbackAlong.schemeMap

由 $b\gg x=x'$，$x'$ 的群概形到族的投影可视为一个与 $x$ 相容的点。对 $x$ 的基变换使用 pointEquiv 的逆，唯一抬升为到 $x$ 的群概形的 $S$ 态射。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=221#L220)

### L223 ThetaObject.IsPullbackAlong.comp_toFamily

schemeMap 来自拉回中的唯一提升。应用拉回泛性质的第一投影等式 lift_fst，复合到族后就是 $x'$ 的投影。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=224#L223)

### L228 ThetaObject.IsPullbackAlong.isGroupBaseChange

用 $x'$ 与 $x$ 各自到原族的拉回方块，以及 comp_toFamily。拉回方块的消去律给出 $x'$ 的群概形沿 $b$ 基变换得到的方块。其点映射等于先通过 $x'$ 的 pointEquiv 进入族，再用 $x$ 的 pointEquiv 的逆返回；用第一投影的唯一性验证此表示。这个复合线性，故给出所需的群基变换。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=232#L228)

### L234 ThetaObject.IsPullbackAlong.lineBundle_eq_pull

展开 lineBundle。由 comp_toFamily，沿合成投影拉回与先到 $x$、再沿 schemeMap 拉回相同。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=235#L234)

### L237 ThetaObject.IsPullbackAlong.lineBundle_pow_eq_pull

用 lineBundle_eq_pull，继而用 pull_pi 将拉回移过构成线丛幂的各个因子。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=238#L237)

### L240 ThetaObject.IsPullbackAlong.levelPoints_eq_pullSection

对两边用 $x'$ 的基变换方块判等。它们到族上的投影同为 $x'\gg(X.\eta(l))$，用 levelPoints_comp_toFamily 和 comp_toFamily 检验；另一投影同为相应测试点的结构映射。因此两边相等。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=242#L240)

### L246 ThetaObject.exists_isPullbackAlong

直接取 $x'=b\gg x$，其所需等式由自反性给出。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source#L246)

### L250 ThetaObject.baseHom

复合 $y$ 与 $\tau$ 得 $\operatorname{Spec}R\to\operatorname{Spec}\mathcal O_E$。用仿射谱的反变对应取其环同态 $\mathcal O_E\to R$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source#L250)

### L255 ThetaObject.FullStructure

完整结构给出从全部有限阿代尔扭群到对象截面的 $\mathcal O_E$ 线性单射，并扩张给定水平点。对每个环同态 $\iota:R\to\mathbb C$，要求有一个单位 $\varepsilon\in\widehat{\mathbb Z}^{\times}$，用于该同态下的所有配对。若 $m$ 杀掉有限阿代尔向量 $x,z$ 的扭类，则存在标量 $c$，使它们在 $N^m$ 上的任意两次平移提升，在所有坐标截面上的正反复合相差因子 $c$。$\iota(c)=\psi_f(\varepsilon m\,\xi(x,z))$，这里将 $\varepsilon$ 嵌入 $E$ 的有限阿代尔，$\xi$ 为给定配对。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=263#L255)

### L265 ThetaObject.IsPullbackAlong.baseHom_eq_comp

用 $y=\operatorname{Spec}(\phi)\gg x$ 展开 baseHom。Spec 的反变性把图式复合变成 $\phi\circ x.\mathrm{baseHom}$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=267#L265)

### L274 ThetaObject.exists_tangent_log

设局部底环中的结构映射 $\rho$ 满足 $\rho(\beta-b)=0$。从族 $X$ 的签名条件取 Lie 图、向量 $Y,\xi$ 和使 $Y_k$ 可逆的指标 $k$。在测试环上，用 pointEquiv 把点 $x$ 送到族，施加 $\bar\beta-b$ 后，取 Lie 图的第 $k$ 个切坐标定义 $\omega(x)$。若 $x$ 在方零商中化为零，则该性质在点等价和标量作用下保持。由签名公式，乘 $\bar\beta-b$ 的切坐标作用为外积 $Y\xi^{\mathsf T}$，其输出落在线 $Y$ 上。该线上 $c$ 的作用为测试环中的 $\rho(c)$，故 $\omega$ 满足半线性式。若 $\omega(x)=0$，$Y_k$ 的可逆性使投影后向量的全部切坐标为零。由 étale 图的唯一性，投影后的无穷小点为零，再用 pointEquiv 的单射性，得到 $(\bar\beta-b)x=0$。
 
同一 Lie 图的加法公式使 $\omega$ 对无穷小点可加。点在方零商中化为零截面，所以切坐标差的像为零，$\omega$ 的值落在方零理想中。最后用 tangentCoords_comp，切坐标差沿相容的测试环映射逐项取像，得到基变换公式。 [切坐标与测试环映射相容](/proof/notes?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean#l134-isetalecharttangentcoords_comp) · [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=290#L274)

### L292 ThetaObject.FullStructure.exists_isTranslationLift

由平移提升的存在准则，只需线丛幂 $N^m$ 的相关 Picard 配对为零。平行四边形律的 nsmul_class_pairing 把对线丛幂的配对改成对原线丛在乘 $m$ 后的配对。因 $m l=0$ 且 torsionPoint 线性，乘 $m$ 后的截面为零截面，其配对为零。于是存在平移提升。 [平移提升的存在判据](/proof/notes?file=src%2FLib%2FShimura%2FThetaGroup%2FThetaStructure.lean#l22-exists_istranslationlift_iff) · [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=295#L292)

### L300 ThetaObject.FullStructure.exists_pullback

设 $R$ 为局部环，$\phi:R\to\mathbb C$ 为局部同态。新扭点映射由原扭点映射再拉回截面得到。若某个扭点拉回后为零，取杀死该扭点的非零自然数 $m$。它在 $\mathbb C$ 中为单位，由局部性知它在 $R$ 中也为单位。使用单位阶扭截面的零检测引理，原截面为零，由原扭点映射单射知扭点为零。水平相容由 levelPoints_eq_pullSection。 [单位阶扭截面的零检测](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FUniformisationExists.lean#l50-section_eq_zero_of_torsion)
 
对任意 $\iota$，用原 Weil 配对条件作用于 $\iota\phi$，保留其 $\varepsilon$ 并把比较标量沿 $\phi$ 映过去。用 exists_isTranslationLift 选原环上两个平移提升；群平移与基变换相容，线丛幂及坐标截面也相容，所以经截面拉回满足相应复合交换式。新环上任取的两个提升，与拉回分别复合，仍是同一态射的截面提升。由 IsSectionLift.exists_eq_smul 和全局函数在纤维上恒定，这两套提升在拉回的截面上分别相差一个标量。将这两个标量从两种复合中提出，线性和交换律使等式保留。由坐标截面拉回公式，得到任意新提升的所需交换式。因此给出的拉回扭点映射确实定义 FullStructure。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean&view=source&end=314#L300)
