# 短基、Mahler 紧性与范数一向量的类质量

设 $E$ 为 CM 域，$f$ 是无穷位数，$V$ 的秩为 $n$，有理 Gram 矩阵为 $J$，阿代尔框架为 $X=(X_\infty,X_f)$。基格为 $L=\{\xi\in E^n:X_f^{-1}\xi\in\widehat{\mathcal O}_E^n\}$。将 $X_\infty^{-1}\xi$ 视为实维数 $2fn$ 的欧氏向量，记作 $\operatorname{arch}(\xi)$。以 $\lambda$ 表示用 $1$ 截断的第一极小值。 [第一极小值的刻画](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean#l27-exists_smul_mem_baselattice "从这组定义或引理的第一条中文小节开始")

定号空间的截断第一极小值等于 $1$，一般情形下截断第一极小值也严格为正。 [数学证明 · 任意框架中第一极小值为正](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean#l85-firstminimum_pos) · [数学证明 · 定号空间的第一极小值](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean#l79-one_le_firstminimum)

覆盖半径的传递定理先用共体积找短向量，再投影到其正交补。 [数学证明 · 欧氏格的覆盖半径界](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean#l135-weak_transference_covering_radius)

## 用迹对偶控制覆盖半径

### L33 Space.exists_norm_sub_archCoords_le

取不同理想中的非零元 $d$，令 $\Lambda=\operatorname{arch}((2/d)L)$。要用覆盖半径的传递定理，只需证明 $\Lambda$ 的任意非零实对偶向量 $x$ 的长度至少为 $\lambda$。对每个无穷位 $v$，置 $t_v=X_v^{-*}(x_v/\overline{\Phi_v(d)})$。对 $\xi\in L$，实内积为

$$
\langle x,\operatorname{arch}(2\xi/d)\rangle_{\mathbb R}
=\sum_v 2\Re\bigl(\overline{\Phi_v(\xi)}\cdot t_v\bigr).
$$

若 $x$ 属于对偶格，右式是整数。给定 $b\in E$，将 $\bar b$ 放在一个坐标上，乘一个非零整数即可进入 $L$。去掉这个整数，得到对应坐标的实迹配对对所有 $b$ 都有理。由迹配对的非退化性，$t_v$ 是某个 $t\in E^n$ 的各嵌入值。因 $J$ 可逆，可写 $t=Ja$。 [引用引理 · 由有理迹配对识别对角的域元素](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean#l64-exists_eq_emb_of_trace_rat) · [Lean 源码 · 从实对偶向量得到有理向量](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=46#L33)

迹配对的整数条件说明 $\psi_f(\bar\xi^{\mathsf T}Ja)=1$ 对每个 $\xi\in L$ 成立。在有限标准框架中 $X_f^*JX_f=I$，于是条件为 $\psi_f((X_f^{-1}\xi)^*X_f^{-1}a)=1$。有理点在有限阿代尔中稠密，整条件为开，所以 $X_f^{-1}L$ 在标准整格中稠密。由连续性，等式对全部整向量成立。逐次只取一个坐标，由标准有限字符的对偶公式可知 $dX_f^{-1}a$ 的每项整，即 $d a\in L$。 [引用引理 · 有限整环对标准字符的对偶](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean#l25-forall_%CF%88f_mul_eq_one) · [Lean 源码 · 用稠密性传递字符等式](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=61#L52)

从 $t_v=\Phi_v(Ja)$ 还原 $x_v$。因为 $X_v^*JX_v$ 是符号对角矩阵，且 $\Phi_v(d)$ 与其共轭绝对值相同，有 $\|x\|=\|\operatorname{arch}(d a)\|$。若 $x\ne0$，该格向量非零，长度至少为 $\lambda$。应用实维数 $2fn$ 的弱传递定理，任意 $u$ 距 $\Lambda$ 至多 $(2fn)^2/\lambda$。 [Lean 源码 · 从框架等式比较两向量的欧氏长度](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=51#L47) · [引用引理 · 对偶极小值给出的覆盖半径](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean#l135-weak_transference_covering_radius)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=61#L33)

### L67 不同理想的范数非零

数域的不同理想非零，非零整数环理想的绝对范数非零。因此可取其绝对范数作为后面所需的正整数。 [Lean 源码 · 由不同理想非零取得非零范数](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=68#L67)

### L73 shortBasisConst

定义 $c_N=6N(fn)^2$。覆盖半径的常数为 $(2fn)^2$，乘回 $N$ 后再取 $3/2$ 倍，即得到取短基时所用的 $c_N$。 [Lean 源码 · 短基的显式常数](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=73#L71)

### L83 Space.exists_short_basis

设非零自然数 $N$ 属于不同理想，令 $C=c_N/\lambda$。证明长度至多 $C$ 的格向量张成 $E^n$。每个有理向量都可先乘非零整数进入 $L$，所以只需证明 $L$ 包含于短向量的 $E$-线性张成。零维情形直接成立。正维时对整数 $k\ge0$ 归纳，证明长度至多 $C+kC/6$ 的格向量属于这个张成。$k=0$ 由定义成立。 [Lean 源码 · 将取基化为短向量张成并设置归纳界](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=91#L83)

对 $y\in L$ 应用上面的覆盖半径估计，目标为 $\operatorname{arch}(y)/N$，得到 $a\in L$ 使

$$
\|\operatorname{arch}(y-2a)\|\le N(2fn)^2/\lambda=2C/3.
$$

若 $\|\operatorname{arch}(y)\|\le C+kC/6$，则 $\|\operatorname{arch}(a)\|\le5C/6+kC/12\le C+(k-1)C/6$，其中 $k\ge1$。所以 $a$ 由归纳假设属于张成，而 $y-2a$ 本身是短向量。相加得到 $y$ 也属于张成。由 Archimedean 性质，每个长度都被某个 $k$ 覆盖，于是可以从短向量中选出一个 $E$-基。 [Lean 源码 · 用逼近把格向量分成短项和较小项](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=96#L92)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=96#L83)

### L101 Space.exists_short_basis_stdSpace

对标准正定空间用有限点 $g$ 移动框架。基格变为 $\{\xi:g^{-1}\xi\in\widehat{\mathcal O}_E^n\}$，无穷框架仍是标准框架。正定性给出 $\lambda=1$，于是短基定理给出 $Y$ 的格坐标整及每列的欧氏范数至多 $c_N$。任一复嵌入下的单个矩阵项绝对值至多该列的欧氏范数；共轭嵌入的绝对值相同。 [引用引理 · 正定格的第一极小值](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean#l79-one_le_firstminimum) · [Lean 源码 · 取标准空间移动后的短基](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=107#L98)

### L116 exists_rat_near_of_mem_differentIdeal

给定无穷分量 $z$ 和有限阿代尔 $y$，先用加法强逼近取 $r\in E$，使 $y-r$ 整。在秩一的标准正定空间，把覆盖半径估计用于向量 $((z_v-\Phi_v(r))/\Phi_v(d))_v$。由 $\lambda=1$，得到 $a_0\in\mathcal O_E$，使该向量与 $(2\Phi_v(a_0)/\Phi_v(d))_v$ 的距离至多 $(2f)^2$。取 $a=r+2a_0$，则 $y-a$ 仍整。逐位乘回 $\Phi_v(d)$，得到 $|z_v-\Phi_v(a)|\le(2f)^2|\Phi_v(d)|$。 [Lean 源码 · 先处理有限分量，再对无穷分量使用覆盖半径](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=124#L113)

### L126 Space.exists_short_basis_matrix

令 $N$ 为不同理想的绝对范数。此整数非零，且属于不同理想。对每个移动空间 $Vg$ 应用短基定理，并用 $\mathrm{height}(g)=1/\lambda(Vg)$，得到同一个常数 $c_N$，使短基每列的长度至多 $c_N\,\mathrm{height}(g)$。 [Lean 源码 · 对不同理想的绝对范数使用短基定理](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=127#L126)

## 从短基到紧性

### L132 Space.exists_isCompact_of_bounded_frame

设 $H\subset\mathrm{GL}_n(E)$ 为子群，已给紧集 $C$。若 $g$ 有 $r\in H$ 使 $M=Xg^{-1}X^{-1}r$ 落在 $C$，由于 $Xg^{-1}X^{-1}$ 保持 $J$，有 $M^*JM=r^*Jr$。后者是有理矩阵，而 $M$ 遍历紧集时 $M^*JM$ 落在一个紧集。嵌入阿代尔矩阵环的有理矩阵组成闭离散子集，故只有有限个这样的 Gram 值。对每个实际出现的值 $T$，选择一个 $r_T\in H$ 使 $r_T^*Jr_T=T$。 [Lean 源码 · 用紧集与有理矩阵的离散性限制 Gram 值](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=137#L129)

于是 $\gamma=r_T r^{-1}$ 在 $H$ 中并保持 $J$。其有理嵌入给出

$$
\bigl(\mathrm{ratEmbed}(\gamma)g\bigr)^{-1}
=X^{-1}M r_T^{-1}X.
$$

右边属于紧集 $X^{-1} C\{r_T^{-1}X\}_T$。取此紧集在矩阵实现中的酉群部分，再取逆，得到所求紧集；酉群的矩阵实现是闭嵌入，取该部分保持紧性。 [Lean 源码 · 选择有理酉变换并证明移动后落在紧集](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=140#L138)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=140#L132)

### L147 Space.mahler_criterion

固定高度界 $R$。对每个 $\mathrm{height}(g)\le R$，从上一段短基引理选 $Y\in\mathrm{GL}_n(E)$。在 $Vg$ 的框架中，$g^{-1}X^{-1}Y$ 的有限各项整、无穷各项的绝对值至多 $c_NR$。无穷闭球与有限整环的乘积是紧集，再乘固定 $X$，便得到包含所有 $Xg^{-1}X^{-1}Y$ 的紧集。对它应用有界框架的紧性引理，取 $H=\mathrm{GL}_n(E)$，得每个这样的 $g$ 有一个有理酉左平移落入同一个紧集。 [Lean 源码 · 从短基界构造统一紧集](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=152#L142)

### L156 Space.exists_isCompact_of_definite

若所有符号相同，移动后的空间仍正定或负定，第一极小值等于 $1$。故所有 $g$ 的高度都至多 $1$。Mahler 判据取 $R=1$，给出有理子群的一个紧代表集。 [Lean 源码 · 用定号性将全群限制在高度一内](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=157#L154)

### L159 Space.exists_isCompact_finitePart

对于任意有限点 $g_f$，在阿代尔群中取 $(1,g_f)$。上一步给出有理左平移使其进入紧代表集。对该紧集取有限分量仍然紧，而且上述有理平移的有限分量让 $g_f$ 落入其中。因此在有限群中也有紧代表集。 [Lean 源码 · 将紧代表集投影到有限分量](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=161#L159)

### L169 Space.hasFiniteType_of_isLevel

设 $K$ 是紧开层。右商 $G_f/K$ 离散，紧代表集在这个右商中的像有限，并覆盖所有左有理、右 $K$ 的双陪集。因此双陪集数有限。类稳定子为有理离散子群与 $gKg^{-1}$ 的交，这是紧集中的闭离散子集，故有限。结合 $K$ 的紧开性即得所需的有限型条件。 [Lean 源码 · 用紧性取得有限类数与有限稳定子](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=175#L169)

## 范数一向量的计数

### L177 mem_stdRatPoints_iff

标准空间中，有理酉矩阵的有限阿代尔像逐项有理。反过来，若有限酉矩阵的每项都来自 $E$，用这些有理元素组成矩阵。对角嵌入单射并保持共轭，有限端的酉等式反推出有理矩阵满足同一个酉等式。所以该有限点来自有理酉矩阵。 [Lean 源码 · 从逐项有理性还原有理酉矩阵](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=180#L177)

### L182 classSum_stdRatPoints_eq_mass

从任意 $n$ 元指标集重新编号到 $\{0,\ldots,n-1\}$，对应的矩阵重排保持标准 Hermitian 形式、有理点和整格稳定子。因此双陪集与类稳定子对应，加权常数类和就是秩 $n$ 的质量。源码也可把这一重排作为一点轨道的稳定子同构，直接应用轨道类和公式。 [Lean 源码 · 以重排矩阵识别标准质量](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=185#L182)

### L188 mass_pos

双陪集至少包含恒等类，每个类的权是有限稳定子阶的倒数，严格为正。故常数函数 $1$ 的类和严格为正，即质量正。 [Lean 源码 · 常数类和的正性](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=188#L187)

### L192 classSum_card_norm_one_eq_mass

假设本节的 CM 域包含本原 $5040$ 次单位根，满足稳定不分歧条件。在秩 $j+1$ 的标准空间中取最后一个基向量 $e$，其 Hermitian 范数为 $1$。由有理 Witt 延拓，任一范数一的有理向量 $y$ 都属于 $e$ 的有理酉群轨道。固定有限阿代尔点 $g$ 后，若 $g^{-1}y$ 整，它也是范数一向量。稳定不分歧条件下的整格 Witt 延拓将 $e$ 送到 $g^{-1}y$，所以该向量属于整格稳定子 $K$ 的轨道。反之，若 $y$ 属于有理轨道且 $g^{-1}y\in K e$，便有范数一和整性条件。 [引用引理 · 整标准格上延拓正交框架](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean#l61-witt_ohat_of_orthonormal) · [Lean 源码 · 将范数一与整性改写为两个轨道条件](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=213#L202)

固定 $e$ 的酉矩阵在 $e^\perp$ 上是任意秩 $j$ 的酉矩阵。此嵌入下秩 $j+1$ 的有理群和整格稳定子的原像，分别是秩 $j$ 的有理群和整格稳定子。因此轨道计数的类和公式把秩 $j+1$ 的范数一向量加权总数变成秩 $j$ 的常数类和 $M_j$。 [引用引理 · 轨道计数的类和等于稳定子类和](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FOrbitClassSum.lean#l123-classsum_card_orbit) · [Lean 源码 · 选择范数一基向量的稳定子](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=201#L190)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean&view=source&end=213#L192)
