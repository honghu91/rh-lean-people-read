# 整框架、Witt 延拓与 Bessel 框架的作用

### L23 HasLeftInv

对 $n\times k$ 的矩阵 $X$，有左逆是指存在 $k\times n$ 的矩阵 $L$ 使 $LX=I_k$。这保证 $X$ 的列给出一个可由 $L$ 读取坐标的自由框架。 [Lean 源码 · 定义矩阵有左逆](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=23#L22)

### L26 colSpan

将矩阵 $X$ 看作乘列向量的线性映射。其像恰是列的所有线性组合，定义为列张成子模。 [Lean 源码 · 用矩阵线性映射的像定义列张成空间](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=26#L25)

### L29 IsPrimitiveMatrix

对整数子环 $\mathcal O$，矩阵 $X$ 原始的含义是其各项都在 $\mathcal O$，且可选 $L$ 的各项也在 $\mathcal O$。因此该框架的坐标在整数模内可以读取。 [Lean 源码 · 定义整矩阵的原始性](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=29#L28)

### L31 剩余域上的共轭

局部环的共轭是环自同构，保持单位，也保持唯一极大理想。因此它下降为剩余域自同构。共轭的乘加规律和二次对合规律随满射约化下降，给剩余域的共轭实例。 [Lean 源码 · 将环对合下降到剩余域](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=32#L31)

### L34 star_form

记 $h(u,v)=u^*Jv$。将标量取共轭等于将这个 $1\times1$ 乘积取共轭转置，得 $v^*J^*u$。因 $J^*=J$，结果就是 $h(v,u)$。 [Lean 源码 · 将共轭移过点积和矩阵乘法](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=35#L34)

### L39 quasiReflection

设 $\sigma$ 为单位且 $\sigma+\bar\sigma=h(v,v)$。定义 $q(x)=x-v\sigma^{-1}h(v,x)$。展开 $h(q(x),q(y))$，相对于 $h(x,y)$ 的差是 $\overline{h(v,x)}h(v,y)$ 乘

$$
-\sigma^{-1}-\bar\sigma^{-1}
+(\sigma\bar\sigma)^{-1}h(v,v)=0 .
$$

所以 $q$ 保型。$J$ 可逆时，保型方阵有左逆，因系数环交换而可逆，故 $q$ 是酉群元。且凡与 $v$ 正交的向量，$q$ 都固定。 [Lean 源码 · 展开秩一扰动并合并三个标量](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=42#L37)

### L47 transvectionGL_mem_intGL

若 $i\ne j$，则矩阵单位 $E_{ij}$ 的平方为零。因此 $I+aE_{ij}$ 的逆是 $I-aE_{ij}$。当 $a$ 整时，原矩阵与逆都整，故属于整可逆群。 [Lean 源码 · 对整初等矩阵验证逆的整性](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=48#L47)

### L50 isValuationPair_top

在赋值整环中，任意两元素生成的主理想可比较。若 $(a)$ 包含 $(b)$，取幂等元 $e=0$；若 $(b)$ 包含 $(a)$，取 $e=1$。则 $(1-e)a+eb$ 生成同时包含二者的主理想，给出赋值对条件。 [Lean 源码 · 用整除关系的全序选择零或一](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=51#L50)

### L58 IsValuationPair.hermite

设列索引通过 $\iota$ 嵌入行索引，列权重为 $w(j)$。目标是用整可逆行变换把每列 $j$ 的非零位置限制在已经处理且权重不大于 $w(j)$ 的枢轴行。按非降权重处理列，已处理的列只在其枢轴行集合内非零。处理新列 $a$ 时，对枢轴行 $\iota(a)$ 与任何尚不属于枢轴集合的行 $i$ 做消元。它们在先前列的相关项均为零，所以这次操作保持先前列的条件。

若本列这两行的值是 $u,v$，赋值对条件给幂等元 $e$，使 $d=(1-e)u+ev$ 生成包含 $u,v$ 的主 $\mathcal O$ 模。写 $u=A d,\ v=B d$，$A,B$ 整。用整行操作将枢轴值改为 $u+e(1-A)v=d$，因为在 $1-e$ 部分原值就是 $d$，在 $e$ 部分 $v=d$。再从第 $i$ 行减 $B$ 倍枢轴行，本列的该项成为零。两个操作都是可逆整初等变换。

重复清去本列不允许的行，再进入下一列。最后若 $L$ 是所有行操作的积，则 $Ly$ 仅在 $\iota$ 标记的行有非零项，沿这些行读取的方阵 $D$ 按权重块上三角。令 $U=L^{-1}$，即得 $y=U_\iota D$ 及 $D=(U^{-1})_\iota y$，前一式取 $U$ 的列，后一式取其逆的行。 [赋值对的幂等生成条件](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean#l382-isvaluationpair) · [Lean 源码 · 按权重选择下一列，用两次整初等变换清一个矩阵项](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=69#L55)

### L74 IsValuationPair.exists_isPrimitiveMatrix_mul

设 $X$ 有左逆。给 $X$ 在下方补零行，使列索引能嵌入新行集的补块。对补行矩阵应用 L58，得到 $[X;0]=U_\iota D$。取上侧行，$X$ 是上侧列块乘 $D$，而 $X$ 有左逆，所以方阵 $D$ 有左逆，因而可逆。取 $b=D^{-1}$，它仍按原权重块上三角。

$Xb$ 是 $U_\iota$ 的上侧行，故整。由 $[Xb;0]=U_\iota$，取 $U^{-1}$ 的对应行并限制到原列，可得 $Xb$ 的整左逆。于是 $Xb$ 原始。 [数学证明 · 赋值对上的块 Hermite 型](#l58-isvaluationpairhermite) · [Lean 源码 · 补零行并取 Hermite 方阵的逆作为右因子](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=80#L71)

### L85 IsValuationPair.exists_mul_clear_cols

对 $M^{\mathsf T}$ 应用 L58，找到整行变换 $U^{-1}$，使结果在嵌入行集以外为零。取转置，将整行变换变为 $M$ 的整右因子 $(U^{-1})^{\mathsf T}$，因此在嵌入列集以外取零。 [Lean 源码 · 将 Hermite 型的行消元转回列消元](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=88#L82)

### L94 HasLeftInv.mulVec_injective

若 $LX=I$，对等式 $Xv=Xw$ 左乘 $L$ 就得 $v=w$，所以乘 $X$ 的向量映射单射。 [Lean 源码 · 用左逆消去矩阵](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=95#L94)

### L97 HasLeftInv.of_ker_le_bot

在域上，若矩阵向量映射的核为零，则该映射单射。对它的像取逆坐标，再将这份线性映射沿一个补空间延到整个余域，得到矩阵左逆。 [Lean 源码 · 由核条件构造矩阵线性解](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=98#L97)

### L100 HasLeftInv.of_ne_zero

将非零向量 $x$ 看成一列。若 $ax=0$，取 $x$ 的一个非零坐标，在域中约去该坐标得 $a=0$。故此列的向量映射核为零，L97 给左逆。 [Lean 源码 · 由非零坐标得到秩一框架的左逆](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=101#L100)

### L103 Filling.exists_basis_matrix

设 $L$ 为有限维坐标空间的子空间。选 $L$ 与维数相同的标准坐标空间的线性同构，再复合 $L$ 到环境空间的包含映射。该线性映射的矩阵单射，故有左逆，而像恰为 $L$，所以其列张成 $L$。 [Lean 源码 · 将子空间坐标同构表示成基矩阵](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=105#L103)

### L110 HasLeftInv.of_isUnit_gram

若 $G=X^*JX$ 可逆，则 $G^{-1}X^*J$ 乘 $X$ 等于 $G^{-1}G=I$。所以框架 $X$ 有左逆。 [Lean 源码 · 用可逆 Gram 矩阵构造左逆](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=111#L110)

### L118 witt_of_quasiReflection_mem

设 $J$ 为域上可逆的 Hermitian 型，域的共轭非平凡。两个有左逆的等长框架 $X,Y$ 有同一个 Gram 矩阵。设酉群的子群 $H$ 包含所有准反射。按列归纳，设 $g\in H$ 已把若干列的 $X_i$ 送到 $Y_i$。要匹配下一列，写 $x=gX_j$、$y=Y_j$。保型性与相同 Gram 给 $h(x,x)=h(y,y)$，且 $h(x-y,Y_i)=0$ 对已匹配的列成立。

若 $\sigma=h(y,y-x)\ne0$，令 $v=x-y$。有 $h(v,x)=\sigma$ 及 $h(v,v)=\sigma+\bar\sigma$。L39 的准反射因此把 $x$ 送到 $y$，且固定每个已匹配的 $Y_i$。左乘这个准反射即可继续归纳。 [数学证明 · 准反射保型并固定正交方向](#l39-quasireflection) · [Lean 源码 · 匹配一个新列的非零配对情形](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=125#L115)

若 $\sigma=0$，先作一个准反射使配对非零。两框架的左逆分别给出消去已匹配列的线性行泛函 $a,b$，满足 $a(x)=1$、$b(y)=1$。在 $a,b,a+b$ 中选一个 $u$，使 $u(x),u(y)$ 均非零。$J$ 可逆，故可写 $u=h(v,\cdot)$。该 $v$ 与已匹配列正交。取域元素 $z$ 满足 $z\ne\bar z$，记 $s=h(v,v)$，令

$$
\tau=\frac{z(s-\bar z)}{z-\bar z}.
$$

由于 $s=\bar s$ 且 $z\ne\bar z$，$\tau$ 非零，并且直接相加得 $\tau+\bar\tau=s$。对应准反射 $q$ 固定已匹配列。对新列 $x'=q(x)$，有

$$
h(y,y-x')=\sigma+h(y,v)\tau^{-1}h(v,x)\ne0.
$$

再用上一情形匹配 $x'$ 与 $y$。每一步用的准反射都在 $H$，所以所得乘积也在 $H$。所有列匹配后得到 $gX=Y$。 [Lean 源码 · 用两个框架的对偶行选择非零方向并构造预备准反射](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=133#L124)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=133#L118)

### L140 witt

在 L118 取 $H$ 为整个酉群，它自动包含全部准反射。因此任何两个有左逆且 Gram 矩阵相同的框架，都由一个保型元互相送达。 [Lean 源码 · 将准反射延拓定理用于整个酉群](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=141#L135)

### L151 besselFrame_castSucc

Bessel 框架按顺序列出前 $\varrho$ 个各向同性标准向量 $e_a$，再添最后的 $z$。取前 $\varrho$ 个索引的嵌入 $\operatorname{castSucc}$，所以得到对应的 $e_a$。 [Lean 源码 · 读取框架的前段](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=151#L151)

### L153 besselFrame_last

按框架定义，尾端的最后一个向量为 $z$。 [Lean 源码 · 读取框架的末项](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=153#L153)

### L155 level_besselFrame

对前 $\varrho$ 个框架向量，层数按各向同性索引给出。末项 $z$ 是中间块向量，其层数是末索引。分两类读定义，得到层数正是框架索引。 [Lean 源码 · 检查前段和末端的层数](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=155#L155)

### L157 besselFrame_injective

框架向量的层数恢复其索引，故若两个框架索引给同一向量，由层数相同可得索引相同。 [Lean 源码 · 用索引的可恢复性证明单射](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=157#L157)

### L159 frameMatrix_unitriangular

Bessel 幺幂群元素在规定层数上是单位上三角。限制到 Bessel 框架后，层数与索引相同，所以在 $b\le a$ 的位置，矩阵项仍为单位矩阵的项。 [Lean 源码 · 将全矩阵的层三角条件限制到框架](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=160#L159)

### L162 mem_besselU0_iff

$U^0$ 的条件是先属于 $U$，再逐列固定 Bessel 框架。由层三角条件，框架各列的像落在框架线性张成中，所以逐列固定等价于限制矩阵为恒等。 [Lean 源码 · 从框架列条件化成限制矩阵等于一](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=163#L162)

### L169 apply_inr_of_mem_besselU

取第一各向同性块以外的行 $i$，以及末对偶块以外的列 $j$。层数定义给列层数不超过行层数，所以 $U$ 的三角条件强迫该位置等于单位矩阵项。故这些行的非恒等项只能在末对偶块列上出现。 [Lean 源码 · 按 Bessel 分层比较指定行和列](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=170#L167)

### L174 eq_one_of_mem_besselU_of_fix

设 $u\in U$ 固定矩阵 $B$ 的列，而 $B$ 在末对偶行块上为单位矩阵。由 L169，$u-I$ 的后两组行只有末对偶列块可能非零。将这些行乘 $B$，因为 $B$ 的末行块为单位，所得就是该偏差块。固定条件令它为零，所以 $u$ 的后两组行全与单位矩阵相同。

现在以整组分解写 $u=\left(\begin{smallmatrix}A&P&Q\\0&I&0\\0&0&I\end{smallmatrix}\right)$。保型等式的末行读出 $A=I$、$P=0$，因为第一组与末对偶组双曲配对为单位。再用第一组行的 $(u-I)B=0$，从 $B$ 的末行单位块得 $Q=0$。于是 $u=I$。 [Lean 源码 · 用末行单位块检测偏差，再用保型条件消去首块](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=178#L172)

### L180 submatrix_mul_besselFrame

对 $u\in U$，其 Bessel 框架列只有框架中的行位置可非零，这是层三角条件与 L169 的结果。因此任意 $M$ 与 $u$ 相乘后再取框架列，和式只需用 $M$ 的框架列及 $u$ 的框架限制矩阵。所选行映射 $e$ 可以在两边同时施加，给出声明等式。 [Lean 源码 · 按框架索引展开乘积并消去其余项](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=182#L180)

### L184 frameMatrix_mul

取 L180 的 $M$ 为另一个群元的矩阵、行映射为框架索引，即得限制矩阵保持乘积。 [Lean 源码 · 在所选框架行上应用乘积限制式](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=185#L184)

### L187 frameGram_inv_mul_mul

记完整型为 $J$。由保型性，$Jx'^{-1}=(x')^*J$，所以 $Jx'^{-1}\gamma x=(x')^*(J\gamma)x$。取两边的框架行和列。因 $x,x'$ 都在 $U$，L180 及其共轭转置式使两侧乘法分别限制到框架矩阵，于是得到 $\operatorname{frameMatrix}(x')^*\operatorname{frameGram}(\gamma)\operatorname{frameMatrix}(x)$。 [Lean 源码 · 将保型等式与两侧的框架限制合成](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=190#L187)
