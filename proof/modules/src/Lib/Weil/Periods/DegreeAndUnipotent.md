# 分次厄米空间与 Bessel 子群

用一组与串基正交的标准正定基 $X$，以及长度为 $s$ 的串基 $e_0,\ldots,e_{s-1}$，表示厄米空间 $V=(J,x)$。在串基中相互配对的位置关于中点对称。级数用来限制矩阵哪些条目可以出现，并由此定义 Bessel 子群和它的幺幂子群。

### L18 gradedBlocks

将 $X\to X'$ 的矩阵 $A$ 与串基之间的矩阵 $B$ 作块对角和，两个交叉块取零。再沿源与目标的基指标双射重排列指标和行指标。 [Lean 源码 · 定义重排后的分块矩阵](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=18#L16)

### L22 gradedGram

正定块为恒等矩阵，串基上只有 $e_a$ 和 $e_{s-1-a}$ 配对非零。两者不同时配对为 $1$，相同时为 $-N$。 [Lean 源码 · 用反对角条件定义 Gram 矩阵](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=22#L20)

### L28 Space.ratCoordMatrix

群元在阿代尔标准坐标中的矩阵记为 $g$，其在有理坐标中的矩阵为 $xgx^{-1}$。这是保持 $J$ 的阿代尔矩阵。它随群元的乘法相容。 [Lean 源码 · 取变换到有理坐标后的底层矩阵](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=28#L26) · [有理坐标变换](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l278-spacetoratcoords)

### L32 Grading

分次结构记录从 $X\sqcup\{0,\ldots,s-1\}$ 到原基指标的双射，要求 $J$ 等于 L22 的矩阵，并记录两个非零自伴标量 $N,c$。 [Lean 源码 · 记录基重排、Gram 矩阵和两个标量](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=36#L30)

### L44 Grading.gradeOf

定义 $X$ 上的级数为 $0$，串基向量 $e_a$ 的级数为 $s-1-2a$。因此相邻串基的级数相差 $2$。 [Lean 源码 · 按基指标来自哪一块定义级数](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=44#L42)

### L47 Grading.gradeOf_inl

将来自 $X$ 的基指标代入 L44，取左分支即得级数为 $0$。 [Lean 源码 · 计算正定块的级数](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=48#L47)

### L51 Grading.gradeOf_inr

将第 $a$ 个串基指标代入 L44，取右分支即得级数 $s-1-2a$。 [Lean 源码 · 计算串基位置的级数](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=52#L51)

### L56 Grading.unipotent

取所有群元 $g$，使其有理坐标矩阵 $M$ 的差 $M-I$ 只可能把基向量送到级数更高的分量。它是按负级数排序的块单位上三角群在酉群中的原像。 [Lean 源码 · 沿有理矩阵映射拉回块单位上三角群](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=56#L54)

### L60 Grading.inclX

在有理坐标中，将 $U(X)$ 的元素放进正定块，在串基块取恒等。该块对角矩阵保持 L22 的 Gram 矩阵，再用标架改变坐标，得到 $U(X)(\mathbb A)\to U(V)(\mathbb A)$。 [Lean 源码 · 组成块对角嵌入和坐标同构](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=61#L58)

### L63 Grading.ratCoordMatrix_inclX

取嵌入结果的有理坐标，抵消 L60 中最后的标架变换。余下矩阵正是重排后的 $\operatorname{diag}(h,I)$。 [Lean 源码 · 展开嵌入并消去两次逆向坐标变换](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=64#L63)

### L68 Grading.besselGroup

要求每个非负级的串基向量 $e_a$ 被送到 $e_a$ 加上严格更高级的分量。正定块的基指标级数为 $0$，而定义只在该块遇到级数至少为 $1$ 时才施加约束，所以这些基向量无须满足此条件。 [Lean 源码 · 在给定列和行范围要求矩阵与恒等元相同](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=69#L66)

### L73 Grading.ratBessel

将 Bessel 子群与有理酉群的阿代尔像 $\Gamma_V$ 相交，取得 Bessel 子群的有理点。 [Lean 源码 · 取 Bessel 子群与有理点的交](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=73#L71)

### L82 HasDegreeGe

对于源权重 $w$、目标权重 $w'$，矩阵 $M$ 的次数至少为 $d$，意即当 $w'(b)<w(a)+d$ 时 $M_{ba}=0$。所以每个非零条目至少将权重提高 $d$。 [Lean 源码 · 按源与目标权重差定义条目消失条件](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=83#L81)

### L85 HasDegreeGe.mul

若 $X,Y$ 的次数下界依次为 $d,d'$，考虑 $(XY)_{ba}$ 的一个非零乘积项 $X_{bk}Y_{ka}$。这要求 $w''(b)\ge w'(k)+d$ 且 $w'(k)\ge w(a)+d'$，所以 $w''(b)\ge w(a)+d+d'$。当这最后一个不等式失败时，求和的每项均为零。因而乘积次数至少为 $d+d'$，也至少为任何更小的给定下界。 [Lean 源码 · 对矩阵乘积的每个中间指标加上两个次数界](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=87#L85)

### L89 Space.isEmbedding_ratCoordMatrix

群的矩阵坐标映射是拓扑嵌入。共轭 $g\mapsto xgx^{-1}$ 在矩阵空间中是同胚，逆为反向共轭。复合后仍为拓扑嵌入。 [Lean 源码 · 将矩阵嵌入与可逆共轭复合](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=90#L89)

### L92 Space.mem_Gamma_iff_ratCoordMatrix

$g\in\Gamma_V$ 等价于 $xgx^{-1}$ 的所有条目均在 $E$ 嵌入阿代尔的像内。这是在 L28 的记号下应用有理点的逐项判据。 [Lean 源码 · 调用有理坐标成员判据](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=93#L92) · [有理点成员判据的证明](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean#l51-spacemem_%CE%B3_iff_range)

### L95 ratCoordMatrix_stdSpace

标准正定空间的标架为 $I$，所以 $I g I^{-1}=g$。 [Lean 源码 · 消去标准空间的恒等标架](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=96#L95)

### L106 Grading.mem_unipotent

L56 的单位上三角条件是当目标级数小于等于源级数时，$M-I$ 的相应条目为零。级数取整数，等价于 $M-I$ 的次数至少为 $1$。 [Lean 源码 · 逐项匹配严格升次数与块单位上三角条件](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=107#L103)

### L110 Grading.hasDegreeGe_two_of_odd

当 $s$ 为奇数时，串基级数 $s-1-2a$ 均为偶数，正定块级数也为偶数。此时严格提高级数就至少提高 $2$。对 L106 的所有非零差项应用这一事实。 [Lean 源码 · 用奇数串长令所有级数差为偶数](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=111#L110)

### L117 Grading.mem_besselGroup_iff_sub_one

对 L68 要求固定到更高级的每个串基列，比较 $M$ 与 $I$ 的条目。这等价于在行级数不超过列级数时，差矩阵的条目为零。 [Lean 源码 · 将等于恒等条目改写成差项为零](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=119#L114)

### L121 Grading.inclX_mem_besselGroup

L63 的块对角矩阵在串基块为 $I$，且无交叉项。因此它固定每个串基列，满足 L68。 [Lean 源码 · 验证正定块嵌入固定串基](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source#L121)

### L124 Grading.unipotent_le_besselGroup

L106 要求任何不严格提高级数的差项均为零。L117 只对指定的串基列提出同一条件，所以幺幂子群包含于 Bessel 子群。 [Lean 源码 · 将完全升次数条件限制到串基列](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source#L124)

### L126 Grading.instIsClosedGCoeSubgroupRg

L68 的条件由连续的矩阵条目映射取恒定值给出。每项条件都是闭的，取交得到 Bessel 子群闭。 [Lean 源码 · 对每个约束条目将等式传到闭包](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=128#L126)

### L130 Grading.continuous_inclX

通过 L89，可在有理矩阵坐标中检查连续性。按 L63，嵌入是插入固定的零块和恒等块，随后重排指标。这些运算均连续。 [Lean 源码 · 用有理矩阵拓扑检查块嵌入的连续性](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=131#L130)

### L133 Grading.inclX_mem_ratBessel

若 $a$ 是正定块的有理点，它的标准矩阵逐项有理。L63 的嵌入只增添有理的零和单位条目，所以由 L92，嵌入结果仍有理。L121 已给出 Bessel 条件，合起来就是有理 Bessel 点。 [Lean 源码 · 合并有理条目与 Bessel 条件](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean&view=source&end=134#L133)
