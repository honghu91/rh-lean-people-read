# 有限常数项的平移与非零支撑

设分裂 $D$ 将 $V$ 分成保留的空间 $V_0$ 和若干双曲平面。记 $I,K$ 为保留部分和用于取零项的各向同性部分的有限框架。$\operatorname{zeroTermFin}$ 先配上一个固定的无穷向量，再沿 $K$ 取常数项。有限 Heisenberg 算子 $\rho_f$ 包含源码规定的相位归一。 [有限常数项的定义](#l24-zerotermfin)

## 平移在零项下如何传递

### L24 zeroTermFin

取一个适配给定分裂 $D$ 的实等距变换，将 Fock 真空移到适配标架。把这个固定无穷向量与有限 datum $f$ 合成，再取沿 $D$ 的零项。这样得到一个线性的有限零项操作。 [Lean 源码 · 合成移动后的 Fock 真空与零项映射](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=25#L22)

[Lean 源码](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=27#L24)

### L28 zeroTermFin_spec

有限部分由有限 Heisenberg 平移的真空张成。适配的 Weil 变换在有限端保持这个空间。将 $f$ 先用适配变换的有限逆作用改写，再在这些生成元上计算零项。适配真空在混合模型的每个频率处都化为 Gaussian 标量乘保留空间的真空，而 Heisenberg 协变性把源平移变成保留空间的有限平移。因此每个生成元的像仍在有限部分，线性延拓给出 $\operatorname{zeroTermFin}(f)\in V_0^{\rm fin}$。 [引用引理 · 适配真空的混合模型](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l615-spacesplittingisadaptedmixedterm_omega_vacelem) · [Lean 源码 · 在有限生成元上验证零项仍为有限](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=35#L28)

对任意无穷向量 $v$ 和 adelic 平移 $y$，先把 Heisenberg 作用拆成无穷向量的变换与有限平移 $\rho_f(\operatorname{finCoord}y)$。再用适配标架中零项的实因子分解，将新的无穷向量线性送到 $V_0$ 的 Fock 空间。所得 $v_0$ 只依赖 $D,y,v$，故对每个 $f$ 都有
$\operatorname{zeroTerm}_D(\rho(y)(v\otimes f))=v_0\otimes\operatorname{zeroTermFin}_D(\rho_f(\operatorname{finCoord}y)f)$。 [引用引理 · Heisenberg 的实与有限分解](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l49-spacerho_integrated_realcoord "从这组定义或引理的第一条中文小节开始") · [引用引理 · 零项的 Fock 因子](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l364-spacesplittingisadaptedomega_projreal_of_ismixedlaw "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 依次应用两种分解](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=37#L36)

[Lean 源码](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=37#L28)

### L39 zeroTermFin_finHeisOp_finFrameVector

当 $z$ 在分裂框架中的坐标为 $(0,b,w)$，其平移向量即 $K b+I w$，没有与 $K$ 对偶的坐标。沿 $K b$ 平移只改动取平均的积分变量，所以零项不变。沿 $I w$ 平移在零项后成为保留空间上对应的平移。分裂框架的内积等式说明，在对偶坐标为零时，这两个分量之间没有交叉项，归一化相位恰为保留坐标 $w$ 的相位。因此

$$
\operatorname{zeroTermFin}\bigl(\rho_f(z)f\bigr)
=\rho_{0,f}(w)\operatorname{zeroTermFin}(f).
$$

[引用引理 · 分裂框架的内积](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l452-spacesplittingstar_dot_finframevector) · [引用引理 · 零项与两类框架平移的相容性](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l560-spacesplittingzeroterm_apply "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 在有限归一化下取得平移公式](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=41#L39)

### L46 zeroTermFin_support

设 $M(M')^*=1$，$f$ 由所有 $\rho_f(Mx)$ 固定，其中 $x$ 遍历标准整格 $\Lambda$。假设 $\operatorname{zeroTermFin}(\rho_f(y)f)\ne0$。框架 $K$ 有左逆，故 $(M')^*K$ 也有左逆，可将 $M$ 乘在 $K$ 的左逆右侧。由整本原矩阵定理，存在可逆矩阵 $t$，使

$$
A=(M')^*K t
$$

为整矩阵，并有整左逆 $L$。对每个整向量 $z$，$Az\in\Lambda$，且 $MAz=Kt z$。所以 $\rho_f(Kt z)$ 固定 $f$。 [引用引理 · 以右乘使有左逆的矩阵整本原](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean#l74-isvaluationpairexists_isprimitivematrix_mul) · [Lean 源码 · 构造整矩阵 $A$ 和整左逆 $L$](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=50#L43)

将 $\rho_f(Kt z)$ 与 $\rho_f(y)$ 交换。交换所得的相位是由 $Kt z$ 与 $y$ 的局部配对给出的。另一方面，沿 $K$ 的平移在零项中消失，所以对非零零项比较交换前后的结果，迫使该相位为 $1$。对所有整 $z$ 都如此。标准整格对于这个加性特征的对偶仍是自身，故 $t^*K^*y$ 是整向量。取

$$
l=L^*t^*K^*y\in\Lambda .
$$

因为 $LA=1$，有 $t^*K^*M'l=A^*l=t^*K^*y$。由 $t^*$ 可逆得到 $K^*(y-M'l)=0$，即 $y$ 在 $M'\Lambda$ 加上 $K$ 的正交空间中。 [引用引理 · Heisenberg 交换相位](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l111-spacefinheisop_comm) · [引用引理 · 标准格自对偶](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean#l62-stdlatticemem_stdlattice_iff_psi%E2%82%80) · [Lean 源码 · 用零项非零和自对偶性求得整向量 $l$](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=54#L50)

[Lean 源码](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=54#L46)

### L58 zeroTermFin_finHeisOp_vacElem

设 $B=Ig+Kc$ 整，其中 $g$ 是保留空间的有限酉矩阵。对保留空间的每个整向量 $x$，$Bx$ 整，所以源真空由 $\rho_f(Bx)$ 固定。使用平移公式，源真空的零项由保留空间上的所有 $\rho_{0,f}(g x)$ 固定。该零项属于保留空间的有限部分。施加 $\omega(g)^{-1}$ 后，它由标准格的所有平移固定，因此是真空的标量倍。于是存在固定的 $C$，使

$$
\operatorname{zeroTermFin}(\mathrm{vac})=C\omega(g)\mathrm{vac}_0 .
$$

[引用引理 · 平移不变的有限部分向量是移动真空的标量倍](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFinitePart.lean#l57-spaceexists_eq_smul_omega_vacelem) · [Lean 源码 · 由 $B$ 整得到未平移真空的零项](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=75#L73)

若 $y$ 平移后的零项为零，取系数 $\zeta=0$。否则将非零支持定理用于 $M=M'=1$，得到整向量 $l$，使 $K^*(y-l)=0$。因此 $y-l=Kb+Iw$。因为 $I^*(y-l)=w$ 且 $g^*=g^{-1}$，有 $w=g B^*(y-l)$。整平移 $l$ 固定源真空，故将 $y$ 换成 $y-l$ 只改变一个有限阶相位。先对 $y-l$ 使用平移公式，再将 $\rho_{0,f}(w)$ 与 $\omega(g)$ 交换，得到与 $\omega(g)\rho_{0,f}(B^*(y-l))\mathrm{vac}_0$ 相同的向量，乘上 $C$ 与该相位。由于 $B^*l$ 整，它在保留空间上也只产生一个有限阶相位。合并两相位即得

$$
\operatorname{zeroTermFin}\bigl(\rho_f(y)\mathrm{vac}\bigr)
=\zeta C\,\omega(g)\rho_{0,f}(B^*y)\mathrm{vac}_0 ,
$$

其中 $\zeta$ 为零或有限阶元。 [Lean 源码 · 用非零支撑去掉整平移，最后合并两个相位](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=72#L58)

[Lean 源码](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=75#L58)

## 两次提升的零次数空间

### L90 GradeZeroPart

给定原空间各坐标的整数权，要求 Gram 矩阵只配对权相反的坐标。权零部分的数据给出一个恰好枚举所有零权坐标的嵌入，以及从保留空间到原空间的有理矩阵。该矩阵的非零项只在零权行出现，且拉回原 Hermitian 型恰等于保留空间的型。 [Lean 源码 · 零权指标、包含矩阵及 Gram 相容条件](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=96#L88)

### L99 ratCoordMatrix_sum

正交直和的有理标架分别在两个分量起作用。因此分块元素在直和的有理坐标中仍为块对角矩阵，两个对角块分别是原空间的有理坐标矩阵，另外两块为零。 [Lean 源码 · 展开直和标架和分块群元素](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=100#L98)

### L107 GradeZeroPart.splitting

取所有正权坐标的包含矩阵为 $K$，取 $J^{-1}K$ 为对偶框架，保留空间的包含矩阵取 $I$。Gram 矩阵及其逆只在相反权之间配对，所以前两组列分别位于正、负权部分且各自各向同性。其交叉配对是 $K^*JJ^{-1}K=1$，并且两者与零权的 $I$ 正交。由 Gram 矩阵的非退化性，正权和负权部分的维数相等。结合 $I$ 的保型条件和零权指标覆盖，得到整个空间的双曲分裂。 [Lean 源码 · 由权相反的矩阵等式验证框架与维数](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=114#L105)

### L118 GradeZeroPart.hom

给 Hom 的 $(b,a)$ 坐标赋权 $w(b)-\operatorname{grade}_{Y'}(a)$。目标权均为偶数，而源空间的偶长弦各指标的权都是奇数，故零差只能来自源的次数零块与目标的零权部分。于是 Hom 的零权空间为 $\operatorname{Hom}(X',V'')$。用目标零权包含与源次数零块包含的张量积给出对应等距嵌入。Hom 的 Gram 矩阵由目标 Gram 和源逆 Gram 组成，两者各自只在相反权之间配对，因此该 Hom 型也只配对相反权差。 [Lean 源码 · 用奇偶性识别零权指标并验证 Hom 型](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=122#L116)

### L126 stackedT

令 $T$ 和 $T'$ 是两次相邻提升的弦频率矩阵。先用 Hermitian 型对 $T$ 取伴随 $T^*$，使其方向为 $V'\to V$。再与 $T':V'\to V''$ 纵向堆叠，得到从 $V'$ 到 $V^-\oplus V''$ 的矩阵 $(T^*,T')$。 [Lean 源码 · 将伴随频率和第二频率合成一列块](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=126#L124)

### L130 stackedTFin

先在 $\operatorname{Hom}(V',V^-\oplus V'')$ 的标架坐标中读出堆叠频率，再取有限平移坐标。这个坐标约定含标准有限 Heisenberg 平移所用的 $\alpha^{-1}$。 [Lean 源码 · 将频率换成有限平移坐标](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=130#L128)

### L133 inclX_mul_stringMap_mul_inclX_inv

次数零块中的群元素只作用于 $X$ 和 $X'$，在弦上均为恒等。而弦频率矩阵 $T$ 在源次数零块上为零，像全部落在目标弦上。因此在源端右乘逆群元素、目标端左乘群元素，都保持 $T$ 不变。 [Lean 源码 · 将包含的群元素与弦矩阵写成分块形式](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=135#L132)

### L141 ArrowPair

一对相邻提升的数据，首先在 $V^-\oplus V''$ 上选出零权部分，识别为两个次数零块加若干双曲平面。弦长由奇数 $s$ 逐次减一，两次提升使用同一个尺度，且两端总秩为偶数。还指定保行列式的末端块嵌入和零权包含的交织律。最后指定中间空间的若干次数一指标，记录堆叠频率在零权输出上的非零列，这些列对应被移除的双曲部分。 [Lean 源码 · 记录相邻弦长、群嵌入和零权频率条件](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=153#L137)

### L159 ArrowPair.homZeroPart

两端的弦权为偶数，中间弦长为偶数。将 Hom 零权构造用于 $\operatorname{Hom}(V',V^-\oplus V'')$，留下从中间次数零块 $X'$ 到两端零权和的 Hom。 [Lean 源码 · 用相邻弦长的奇偶性实例化 Hom 零权构造](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=160#L157)

### L164 ArrowPair.splitting

先按 Hom 的权分裂，取沿非零权所对应双曲框架的零项。留下的空间仍含两端零权和中的双曲平面。再对 Hom 的目标去除这些平面，最终保留 $\operatorname{Hom}(X',X^-\oplus X'')$。将两个分裂复合得到配对分裂。 [Lean 源码 · 将权分裂与目标的双曲平面分裂复合](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=164#L162)

### L168 ArrowPair.finEval

对合成的有限 datum，先作由 $\operatorname{stackedTFin}$ 指定的有限频率平移。再沿配对分裂取有限零项，最后用 $\operatorname{arrowTensor}$ 的左逆，将保留的 Hom datum 读回两份有限数据的张量。 [Lean 源码 · 平移、有限零项、张量坐标依次复合](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=169#L166)

### L171 ArrowPair.arrowTensor_finEval

组合 $\Phi,\Psi$ 的 $\operatorname{arrowProduct}$ 是有限 datum，因为它是相应纯张量在 $\operatorname{arrowTensor}$ 下的像。有限平移保持有限部分，并且有限零项也将它送到保留空间的有限部分。该部分恰是保留空间的 $\operatorname{arrowTensor}$ 的像。所以在这个值上，先作用左逆、再作用 $\operatorname{arrowTensor}$ 恢复原零项。 [引用引理 · 箭头张量的像为整个有限部分](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean#l145-range_arrowtensor) · [Lean 源码 · 验证落在像内并使用左逆](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=174#L171)

### L179 ArrowPair.zeroTerm_splitting_tripleWeil

在 Hom 的非零权框架上计算三个次数零块群元素 $(g,g',k)$ 的作用。它们在各自原弦坐标上都为恒等，保留的 Hom 上则按 $\operatorname{ArrowPair}$ 的交织律作用为 $(g,g',\mathrm{embX}(k))$ 加上双曲平面上的恒等。设中间弦长为 $2j$，两端合起来的正权坐标数为 $h$。Hom 的正权框架上，每个中间负权坐标贡献一份 $\det g\,\det k$，每个两端正权坐标贡献一份 $(\det g')^{-1}$。故框架作用的行列式为
$u=(\det g\,\det k)^j(\det g')^{-h}$。用零项的框架变换律，先取权零项会提出 $\upsilon(u)^{-1}$，其余部分是在所保留 Hom 上的 Weil 作用。 [引用引理 · 零项在指定框架作用下的行列式因子](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean#l58-zeroterm_omega_of_inclmatrix) · [Lean 源码 · 构造权分块矩阵并求框架行列式](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=193#L179)

再移除目标的 $q$ 个平面。它们由群元素恒等固定，故局部框架的行列式为一。把目标秩扭转改为保留空间的归一化时，这一步给源行列式的 $\upsilon(\det g')$ 指数增加 $q$。总变化就是在 $\det g,\det k$ 上各减去 $j$，在 $\det g'$ 上增加 $h+q$。中间秩减少 $2j$，两端总秩减少 $2(h+q)$，且两端总秩为偶数。逐个代入三重 Weil 作用的秩扭转公式，变化恰与由原秩换到保留秩所需的变化相同。再用 $\det(\mathrm{embX}(k))=\det k$，两边特征标和 Weil 作用全部相等。 [引用引理 · 去掉目标双曲平面时的归一化](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l314-spacesplittinghomtarget_zeroterm_pairweil) · [Lean 源码 · 第二次取零项并核对秩与特征标指数](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=207#L194)

[Lean 源码](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=207#L179)

### L211 ArrowPair.finEval_inclXFin

先把两份有限 Weil 作用经箭头张量改写为合成 datum 的三重 Weil 作用。三个群元素是次数零块的有限点，它们保持两次提升的弦频率，故三重作用与堆叠频率的有限 Heisenberg 平移交换。它们在无穷端为恒等，所以也可移过有限零项定义中配上的固定无穷向量。随后用上一条三重 Weil 的零项等变性，将群作用限制到保留空间。最后在那里把三重作用再写成两份有限 Weil 作用的张量积，并施加箭头张量的左逆，即得到有限求值的等变公式。 [Lean 源码 · 通过箭头张量、频率与零项逐项移动三重作用](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=225#L209)

### L237 middlePair

设两端都有奇长弦，中间弦长为偶数。记两端的零权中点为 $z,z''$。在 $V^-\oplus V''$ 中它们的平方长度为 $N,-N$，彼此正交。因此
$(z-z'')/(2N)$ 和 $z+z''$ 均各向同性且互相配对为 $1$，可以作为一个双曲平面的标架。其余零权坐标由两端次数零块给出。群元素固定该平面，在次数零块上的嵌入是恒等。中间次数一的弦向量在堆叠频率的零权部分给出 $c(z+z'')$，这由前一弦映射取伴随和后一弦映射的中点系数计算得到。故这份数据满足配对分裂的全部条件。 [Lean 源码 · 构造双曲标架，并核对 Gram、块作用与频率](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=245#L235)

### L249 lastPair

最后一对的第一根弦只有中点 $z$，其余两端没有弦。$z$ 在取负型的第一空间中平方长度为 $N$。若 $p\bar p=N$，则 $z/p$ 的平方长度为 $1$，可接到末端次数零块作为额外的末基向量。零权部分因此全由次数零块解释，不需移除双曲平面。末端群的嵌入为 $k\mapsto\operatorname{diag}(k,1)$，保持行列式。由于中间空间无弦，也没有次数一的频率列，全部配对条件随之成立。 [Lean 源码 · 将 $z/p$ 加作单位格向量及验证块嵌入](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=256#L247)
