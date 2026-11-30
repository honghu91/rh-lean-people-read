# Poincaré 级数的构造与 Petersson 配对展开

设 $V$ 与填充数据相容，$K_{\rm st}(g)$ 是标准有限坐标中的主层，$K(g)$ 是填充格坐标中的主层。用 $h_c$ 表示类 $c$ 的格坐标代表，$h_\eta$ 表示指定中心点的嵌入。每个列指标 $a=(c,i)$ 同时指定一个类和一个 Bessel 坐标。下面证明其 Poincaré 级数收敛、给出自守形式，并将内积精确写为振幅和。 [相容条件及定理所在模块](#l26-fillingfits)

这套展开所用的绝对收敛与换积分次序，来自振幅和的非负上界。 [数学证明 · 振幅和的绝对收敛与截断误差](/proof/notes?file=src%2FNew%2FFilling%2FAmplitudeSums.lean#l64-amplitudeabs_lt_top_and_cut_le)

## 两种坐标中的同余层

### L26 Filling.Fits

相容条件由五部分组成。各无穷位的 Bessel 系统具有指定形式参数与列型。分级指标按标准框架排列。无穷型的积分核幂等。有限框架可写作标量 idèle、$\eta$ 的嵌入和填充格基的乘积，再右乘一个在选定位点约化为单位的整可逆矩阵。最后 $\eta$ 在列群中居中。这些条件分别用于无穷卷积、有限同余和列嵌入的换基。 [Lean 源码 · 相容条件的五个字段](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=32#L22)

### L36 Filling.stdPrincipalLevel

在各辅助素数的选定位点约化标准格稳定子，取约化为单位的点。此核是开子群，因为约化的目标有限且离散，标准格稳定子也是开子群。 [Lean 源码 · 将平凡剩余子群拉回作为标准主层](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=37#L34)

### L45 J_eq_ratGram

分级的 Gram 公式在 $X_0$ 上给出单位块，在弦上只配对相反次数的基向量。通过规定的指标对应，弦的反序配对成为 $e_a$ 与 $e_a^*$ 的双曲配对，中心向量 $z$ 的自配对为 $-N$。因此 $V$ 的有理 Gram 矩阵正是填充数据的有理 Gram 矩阵。 [Lean 源码 · 核对次序、双曲块及中心项](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=46#L45)

### L50 ratEquiv

由 Gram 矩阵相等，两处的有理等距群相同。再用 $V$ 的有理嵌入。此嵌入单射，且 $\Gamma$ 定义为其像，故得到有理填充群到 $\Gamma$ 的群同构。 [Lean 源码 · 复合 Gram 识别和有理嵌入](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=51#L48)

### L55 adelicEquiv

设 $X$ 是 $V$ 的阿代尔框架。用 $g\mapsto XgX^{-1}$ 将标准酉群送到有理 Gram 矩阵在阿代尔上的等距群。由于该 Gram 矩阵等于填充数据的有理 Gram 矩阵，此映射就是所需阿代尔群同构。 [Lean 源码 · 由框架构造阿代尔群同构](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=56#L53)

### L58 adelicEquiv_ratEquiv

有理嵌入先取对角阿代尔分量，再用框架送到标准群。上一条换回有理坐标，恰好消去框架共轭，得到有理矩阵的对角阿代尔像。 [Lean 源码 · 消去先后两次框架交换](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=59#L58)

### L63 realHomeo

在无穷位 $v$，记填充尺度对角矩阵为 $D_v$，符号框架为 $p$。映射

$$
R_v(g)=D_v^{-1}X_v g p^{-1}
$$

可分解成以 $p$ 把标准符号群换入实位群，再左乘固定的 $D_v^{-1}X_vp^{-1}$。后者在实位群中，因为 $D_v,X_v,p$ 的 Gram 关系给出保持标准实位形式。两步均有连续逆。对所有位点取乘积即得 $R$，并且按函数的 Haar 归一化，换框架和左平移都保测。 [Lean 源码 · 构造无穷位的同胚](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=66#L61) · [计算内积时用到的保测性](#l177-petersson_poincare)

### L68 realHomeo_mul

把 $R_v(g g')$ 展开，有

$$
D_v^{-1}X_v gg'p^{-1}
=(D_v^{-1}X_vgX_v^{-1}D_v)(D_v^{-1}X_vg'p^{-1}).
$$

第一因子是 $g$ 经阿代尔同构再取填充无穷坐标的矩阵，第二因子是 $R_v(g')$。逐位相乘得到等变关系。 [Lean 源码 · 用矩阵结合律取得等变性](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=71#L68)

### L75 finiteEquiv

设填充格基为 $B$。有限端先由 $X_f$ 换到有理坐标，再由 $B$ 换到格坐标，最后以 $h_\eta^{-1}$ 共轭。这些变换都是群同构，其复合记为 $F_f$。 [Lean 源码 · 有限端同构的三次换基](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=76#L73)

### L78 finiteEquiv_eq_adelicToFin

前两次换基正是 $\mathrm{adelicEquiv}$ 的有限分量再取格坐标。因此 $F_f(g_f)=h_\eta^{-1}\,\mathrm{adelicToFin}(\mathrm{adelicEquiv}(g))\,h_\eta$。 [Lean 源码 · 比较有限同构与阿代尔同构的有限部分](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=80#L78)

### L82 reduction_finiteEquiv_iff

相容条件将 $X_f$ 写成标量乘 $H_\eta B L$，其中 $H_\eta=B h_\eta B^{-1}$，$L$ 整可逆且在选定位点约化为 $1$。代入 $F_f$，标量与 $h_\eta$ 抵消，故 $F_f(k)=LkL^{-1}$。整可逆共轭保持格稳定子。在各选定位点，$L$ 和 $L^{-1}$ 都约化为单位，故两边的约化相同。这同时给出标准格和填充格两处整性及指定约化类的等价。 [Lean 源码 · 将有限换基化为整可逆共轭并比较约化](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=89#L82)

### L91 mem_stdPrincipalLevel_iff

把上一条的指定约化类取为单位。标准主层和填充主层分别是两种坐标下的约化核，因此 $k\in K_{\rm st}(g)$ 当且仅当 $F_f(k)\in K(g)$。 [Lean 源码 · 对约化等价取单位类](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=92#L91)

## 级数的绝对收敛与自守性

### L96 cutBessel

对 $a=(c,i)$，种子函数在有限条件 $h_c^{-1}h_\eta F_f(g_f)\in K(g)$ 成立时取 $\beta_c(R(g_\infty))W_i(R(g_\infty))$，其余取零。$\beta_c$ 是给类 $c$ 选定的截断权重，$W_i$ 是完整 Bessel 向量的第 $i$ 项。有限条件用主层等价也可写成标准有限坐标中的陪集条件。 [Lean 源码 · 截断种子函数的两个因子](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=97#L94)

### L99 cutBessel_ratEquiv_mul

将种子函数应用于 $\mathrm{ratEquiv}(\gamma)g$。等变性给出无穷变量 $y=\gamma_\infty R(g_\infty)$。在有限端，$F_f((\mathrm{ratEquiv}(\gamma))_f)=h_\eta^{-1}\gamma_f h_\eta$，所以有限条件变为 $h_c^{-1}\gamma_f h_\eta F_f(g_f)\in K(g)$。该条件成立时，函数值为 $\beta_c(y)W_i(y)$。 [Lean 源码 · 展开有理左平移后的种子函数](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=103#L99)

### L107 poincare

对每个 $a$，将种子函数沿有理子群 $\Delta$ 左平移求和。列向量 $\phi$ 的 Poincaré 级数为这些和按 $\phi(a)$ 加权的有限线性组合。默认 $\Delta=\Gamma$。 [Lean 源码 · 级数的定义](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=107#L105)

### L111 measurable_cutBessel

有限支撑条件是开主层在连续映射下的原像，故可测。无穷部分是可测截断权乘连续 Bessel 函数，再在有限条件之外补零，仍可测。 [Lean 源码 · 按有限主层条件截断可测函数](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=112#L111)

### L116 tsum_cutBessel_classUnip

对 $u\in\mathcal U_c(g)$，有 $h_c^{-1}u_f h_c\in K(g)$，所以 $C_a(ug)$ 中的有限条件与 $C_a(g)$ 完全相同。$W_i$ 在 $\mathcal U_c(g)$ 的无穷像左作用下保持不变，因为有理幺幂的有限特征在该子群平凡。只有 $\beta_c$ 的自变量随 $u$ 变动。它沿此子群的和为 $1$，故种子函数的轨道和等于有限条件乘 $W_i(R(g_\infty))$。 [引用引理 · 类截断的权重和](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l507-fillingtsum_classcutoff_eq_one) · [引用引理 · Bessel 函数在类幺幂子群下不变](/proof/notes?file=src%2FNew%2FFilling%2FAmplitudeSums.lean#l41-besselfn_mul_of_mem_classunip) · [Lean 源码 · 逐项消去有限平移并求和](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=121#L114)

### L127 tsum_cutBessel_le

固定 $g$。若没有有理 $\gamma$ 满足有限条件，所有项为零。否则取一个满足条件的 $\delta$。置 $q=h_\eta F_f(g_f)$，对任一也满足条件的 $\gamma$ 令 $\lambda=\delta\gamma^{-1}$，则

$$
h_c^{-1}\lambda_f h_c
=(h_c^{-1}\delta_f q)(h_c^{-1}\gamma_f q)^{-1}\in K(g).
$$

故 $\lambda$ 属于 $(c,1,c)$ 的有理项集。令 $y=\delta_\infty R(g_\infty)$，则 $\gamma_\infty R(g_\infty)=\lambda_\infty^{-1}y$。按 $\lambda$ 重编指标，将单个坐标的模用各无穷位 Bessel 向量的范数乘积控制。于是种子函数的绝对和至多振幅估计中的

$$
\sum_{\lambda\ \mathrm{over}\ (c,1,c)}
\beta_c(\lambda_\infty^{-1}y)\prod_v\|W_v((\lambda_\infty^{-1}y)_v)\| ,
$$

该和有与 $y$ 无关的上界，因此原级数也有与 $g$ 无关的上界。 [引用引理 · 振幅估计中的一致点界](/proof/notes?file=src%2FNew%2FFilling%2FAmplitudeSums.lean#l64-amplitudeabs_lt_top_and_cut_le) · [Lean 源码 · 由一个有限允许项重编整个和](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=136#L123)

### L143 integral_poincare

种子函数绝对值的 $\Gamma$ 轨道和一致有界，且 $\Gamma$ 商体积有限。非负版轨道展开因此给出每个 $C_a$ 在整个阿代尔群上可积。对有界自守形式 $y$，乘积 $y C_a$ 也可积。若 $\Delta\subseteq\Gamma$，则 $y(\gamma g)=y(g)$ 对 $\gamma\in\Delta$，所以 $y$ 可移入 $\Delta$ 的轨道和。对 $y C_a$ 用积分版轨道展开，再对有限列指标求和，得到

$$
\int_{\Delta\backslash G}y(g)\mathcal P_\phi(g)\,d\bar g
=\sum_a \phi(a)\int_G y(g)C_a(g)\,dg .
$$

[数学证明 · 离散群的可积展开公式](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean#l92-integral_quotmeasure_tsum) · [Lean 源码 · 证明可积并交换有限求和与积分](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=152#L138)

### L156 poincareMap

对一个列指标 $a$，先把有理群的和按 $\mathcal U_c(g)\backslash\Gamma$ 分组。绝对可和性允许这种分组，各组范数之和仍有一致上界。每组的内部轨道和由上一节化为有限指示函数乘 $W_i$，再在对应陪集代表处左平移。它可测，且种子函数在右乘 $K_{\rm st}(g)$ 时不变。于是一般 Poincaré 级数定理适用，将各组作无穷卷积后的和构造为指定核类型和层上的形式。 [引用引理 · 幂等无穷核下构造 Poincaré 形式](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FReproducingKernel.lean#l83-spaceexists_form_eq_tsum) · [Lean 源码 · 按类幺幂子群分组并应用一般定理](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=165#L156)

实位 $W_v$ 由相应离散级数核固定，且完整 $W_i$ 及无穷核均按位点作乘积。右无穷卷积因此逐位保持每组不变，有限指示函数不受影响。故构造出的形式逐点等于原 Poincaré 级数。对列的标准基分别构造这些形式，再线性延拓到所有列，得到所需线性映射。 [Lean 源码 · 逐位用核固定关系及线性延拓](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=171#L166)

[Lean 源码](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=171#L156)

## Petersson 内积等于振幅和

### L177 petersson_poincare

设 $a=(c,i)$、$a'=(c',i')$，$k$ 在标准整格稳定子中、约化为 $s$。内积的被积函数为 $\overline{\mathcal P_{a'}(gk)}\,\mathcal P_a(g)$。展开第二个级数，变为在整个 $G$ 上积分 $\overline{\mathcal P_{a'}(gk)} C_a(g)$。将前者的有理和以 $\gamma^{-1}$ 为指标。$C_a(g)$ 的有限条件为 $h_\eta F_f(g_f)=h_c m$，其中 $m\in K(g)$。定义 $L_\gamma=h_c^{-1}\gamma_f h_{c'}$，则 $a'$ 项的有限条件变成

$$
L_\gamma^{-1}m F_f(k)\in K(g).
$$

由约化相容性，$F_f(k)$ 在填充格稳定子中且约化为 $s$。因此上述条件等价于 $L_\gamma$ 在格稳定子中且约化为 $s$，也就是 $\gamma$ 属于 $(c,s,c')$ 的项集。因为 $K(g)$ 是约化核，这个等价与所取的 $m\in K(g)$ 无关。 [Lean 源码 · 先展开一个 Poincaré 级数并反转另一有理指标](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=185#L173) · [Lean 源码 · 由两个有限层条件辨认振幅项](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=196#L191)

有限积分现在只取标准主层的一个左陪集，所以贡献体积 $\operatorname{vol}(K_{\rm st}(g))$。令 $y=R(g_\infty)$ 并用保测性换元，无穷因子为

$$
\beta_c(y)\beta_{c'}(\gamma_\infty^{-1}y)
W_i(y)\overline{W_{i'}(\gamma_\infty^{-1}y)} .
$$

其积分正是 $\gamma$ 的振幅的 $(i,i')$ 项。绝对振幅之和有限，乘上有限陪集的体积仍有限，因此可以把和移入积分。最后得到 $\operatorname{vol}(K_{\rm st}(g))$ 乘整个 $(c,s,c')$ 的振幅和的 $(i,i')$ 项。 [引用引理 · 绝对振幅可和](/proof/notes?file=src%2FNew%2FFilling%2FAmplitudeSums.lean#l64-amplitudeabs_lt_top_and_cut_le) · [Lean 源码 · 取出有限层体积并在无穷位换元](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=190#L182)

[Lean 源码](/?file=src%2FNew%2FFilling%2FPoincareSeries.lean&view=source&end=196#L177)
