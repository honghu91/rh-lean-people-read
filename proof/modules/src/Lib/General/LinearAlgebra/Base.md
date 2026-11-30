# 线性代数基础实例与矩阵恒等式

### L9 IsVoid

定义 $\alpha$ 的 `IsVoid` 条件为 $\alpha$ 的 `IsEmpty` 条件，即 $\alpha$ 中没有元素。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source#L9)

### L10 isEmpty_iff_isVoid

展开 L9 后，等价式两边是同一命题，故使用自反性。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source#L10)

### L50 类型类实例 L50

直接使用 Mathlib 中复数拓扑的第二可数实例。实部与虚部将该拓扑识别为 $\mathbb R^2$ 的乘积拓扑。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source#L50)

### L51 类型类实例 L51

使用 Mathlib 的有限乘积 Borel 实例。各坐标的 $\mathbb C$ 是第二可数 Borel 空间，故有限乘积的乘积可测结构等于其拓扑的 Borel 结构。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source#L51)

### L52 类型类实例 L52

使用有限乘积的第二可数实例。把各坐标可数基中的开集作积，得到乘积拓扑的可数基。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source#L52)

### L53 类型类实例 L53

把 `Lean.Grind.IsCharP` 的通用环特征实例应用于矩阵环自身的 `ringChar`。因此特征参数由该矩阵环确定，空指标情形也适用。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source&end=54#L53)

### L57 SubmoduleElem

把子模 $S$ 看成其元素的类型，即由底层元素 $x\in M$ 与成员条件 $x\in S$ 组成的子类型。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source#L57)

### L58 类型类实例 L58

以 L57 作为从子模对象到类型的强制转换，故以 $S$ 本身作类型时取的是这个子类型。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source#L58)

### L59 类型类实例 L59

用子群继承的乘法和单位元。两种单位恒等式在底层群中成立，故在子类型中也成立。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source#L59)

### L60 类型类实例 L60

用子群对乘法封闭及包含单位元的性质限制群的乘法幺半群结构。结合律与单位律经包含映射继承。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source#L60)

### L61 类型类实例 L61

用子群对逆封闭的性质加上继承的除法和求幂。相应的群等式逐项在底层群中检查，再由子类型外延性得到 `DivisionMonoid` 实例。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source#L61)

### L101 alias L101

这是 `injective_iff_map_eq_zero` 从零核到单射的方向。对两个像相同的元素，映射保减法，故它们的差在零核中，从而原元素相等。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source#L101)

### L102 alias L102

这是 `Function.bijective_iff_existsUnique` 从唯一原像到双射的方向。存在性给满射，唯一性保证同像的两个原像相等。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source#L102)

### L103 alias L103

取 `isCompact_iff_compactSpace` 从集合紧致到其子空间紧致的方向。子空间的开覆盖由环境中的开集限制得到，集合紧致使其有有限子覆盖。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source#L103)

### L104 alias L104

取 `continuous_iff_continuousAt` 的反向。若在每一点都连续，则目标开集的逆像是其每一点的邻域，故为开集。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source#L104)

### L105 alias L105

用 `Filter.eventually_all` 的反向。每个指标的条件在滤子的一个成员上成立，对有限指标取交仍是成员，因此这些条件最终同时成立。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source#L105)

### L106 alias L106

引用 `CharP.charP_iff_prime_eq_zero` 的反向。在该引理的素数及非平凡环条件下，$p$ 在环中为零恰给出特征 $p$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source#L106)

### L107 star_mulVec_dotProduct

由 `star_mulVec`，将向量 $Bx$ 逐项取星所得的行向量写为 $\operatorname{star}(x)B^\mathrm{H}$。再用 `dotProduct_mulVec` 重新结合有限和，得 $\operatorname{star}(Bx)\cdot y=\operatorname{star}(x)\cdot(B^\mathrm{H}y)$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source&end=108#L107)

### L113 diagonal_classical

矩阵的对角线构造只按行列指标是否相等选值。任意两种等号的可判定结构相同，故显式实例和经典实例给出同一矩阵。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source#L113)

### L114 one_classical

两侧单位矩阵由相同的规则给出，对角取 $1$，其余位置取 $0$。不同的等号可判定结构不改变这些值。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source&end=115#L114)

### L116 fromBlocks_one'

按行列的和类型分成四种位置。同一分块中的值是该块单位矩阵对应的值，跨分块的值为零。这正是整个单位矩阵的逐项取值。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source&end=117#L116)

### L119 det_classical

行列式的有限求和公式采用同一方阵和同一有限指标族。等号的可判定实例唯一，故显式实例和经典实例下的行列式相同。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source#L119)

### L120 det_fromBlocks_zero₁₂'

直接应用 `Matrix.det_fromBlocks_zero₁₂`。右上块为零时，行列式是两个对角块行列式的乘积。用 L119 识别两种等号判定下的表达式。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source&end=121#L120)

### L122 det_fromBlocks_zero₂₁'

用 `Matrix.det_fromBlocks_zero₂₁`，将左下块为零的行列式拆为 $\det A\det D$。可判定实例的差异由 L119 消去。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source&end=123#L122)

### L124 det_fromBlocks_one₁₁'

用 `Matrix.det_fromBlocks_one₁₁`。左上块为单位矩阵时，下右块的 Schur 补是 $D-CB$。这给出所需行列式，等号判定的切换由 L119 保持。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source&end=125#L124)

### L126 det_fromBlocks_one₂₂'

用 `Matrix.det_fromBlocks_one₂₂`。右下块为单位矩阵时，上左块的 Schur 补是 $A-BC$，所以取其行列式即可。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source&end=127#L126)

### L128 charpoly_fromBlocks_zero₂₁'

用 `Matrix.charpoly_fromBlocks_zero₂₁`。特征矩阵仍为左下块为零的块三角矩阵，两个对角块是 $A,D$ 各自的特征矩阵，故特征多项式相乘。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source&end=129#L128)

### L130 inv_fromBlocks_zero₂₁_of_isUnit_iff'

把两个对角块同时为单位或同时为非单位的条件 $h$ 传给 `Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff`。所得逆的左下块为零，对角块为 $A^{-1},D^{-1}$，右上块为 $-A^{-1}BD^{-1}$。这里使用该引理对 Lean 的矩阵逆的约定。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source&end=131#L130)

### L132 det_kronecker'

用 `Matrix.det_kronecker`。对 $m$、$n$ 编号的两方阵，公式给出 $\det(A)^{\#n}\det(D)^{\#m}$，在经典等号判定下为同一等式。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source&end=133#L132)

### L134 twoBlockTriangular_det₀

由给定的零块条件，按 $p$ 与其补集重排后为块三角。应用 `Matrix.twoBlockTriangular_det`，行列式是按这两个谓词限制的方块行列式之积。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source&end=136#L134)

### L138 isUnit_fromBlocks_zero₂₁'

直接使用 `Matrix.isUnit_fromBlocks_zero₂₁` 的两个方向。左下块为零时，整块可逆恰当且仅当两个对角块各自可逆。换用经典等号判定不影响该条件。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source&end=139#L138)

### L140 isUnit_fromBlocks_zero₁₂'

直接使用 `Matrix.isUnit_fromBlocks_zero₁₂`。右上块为零时，整块可逆恰等价于 $A$ 和 $D$ 都可逆。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source&end=141#L140)

### L143 det_succ_row'

应用 `Matrix.det_succ_row` 沿第 $i$ 行展开。第 $j$ 项取该位置的元素、删除行 $i$ 和列 $j$ 后的子式及符号 $(-1)^{i+j}$。两处 `succAbove` 正好跳过所删的指标。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source&end=144#L143)

### L145 det_succ_column'

应用 `Matrix.det_succ_column` 沿第 $j$ 列展开。对每行 $i$ 取元素 $A_{ij}$、删行 $i$ 和列 $j$ 的子式，并乘 $(-1)^{i+j}$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source&end=146#L145)

### L147 det_succ_row_zero'

用 `Matrix.det_succ_row_zero` 沿首行展开。删首行用指标后继，删第 $j$ 列用 $j$ 的 `succAbove`，符号为 $(-1)^j$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source&end=148#L147)

### L149 det_succ_column_zero'

用 `Matrix.det_succ_column_zero` 沿首列展开。删首列用指标后继，删第 $i$ 行用 $i$ 的 `succAbove`，符号为 $(-1)^i$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source&end=150#L149)

### L151 adjugate_fin_succ_eq_det_submatrix'

由 `Matrix.adjugate_fin_succ_eq_det_submatrix`，伴随矩阵的 $(i,j)$ 项是转置的代数余子式。删的是第 $j$ 行和第 $i$ 列，符号为 $(-1)^{j+i}$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source&end=152#L151)

### L153 det_vandermonde_ne_zero_iff'

用 `Matrix.det_vandermonde_ne_zero_iff`。Vandermonde 行列式是在整环中的所有节点差的乘积，非零恰要求不同指标对应不同节点。该判定在经典实例下仍相同。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source&end=154#L153)
