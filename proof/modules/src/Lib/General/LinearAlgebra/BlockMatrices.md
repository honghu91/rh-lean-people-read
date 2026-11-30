# 坐标嵌入与二块抛物子群

记 $I_u$ 为指标嵌入 $u:r\hookrightarrow n$ 的坐标矩阵，其第 $j$ 列是第 $u(j)$ 个标准坐标向量。

### L20 map_inclMatrix

$I_u$ 每个条目只可能是 $0$ 或 $1$。系数同态保持这两个值，所以把矩阵逐项映射等于在目标环中构造同一坐标矩阵。[Lean 源码 · 证明](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockMatrices.lean&view=source&end=21#L20)

### L24 inclMatrix_transpose_mul

左乘 $I_u^{\mathsf T}$ 时，第 $i$ 行在矩阵乘法的求和中只选出原矩阵第 $u(i)$ 行。列不变，故结果是按 $u$ 取行的子矩阵。[Lean 源码 · 证明](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockMatrices.lean&view=source#L24)

### L27 inclMatrix_transpose_mul_self

由取行公式，$I_u^{\mathsf T}I_u$ 的 $(i,j)$ 项是 $I_u$ 在 $(u(i),j)$ 的值，即 $u(i)=u(j)$ 时为 $1$，否则为 $0$。$u$ 单射，故该乘积为单位阵。 [左乘转置坐标矩阵的取行公式](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockMatrices.lean#l24-inclmatrix_transpose_mul) · [Lean 源码 · 证明](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockMatrices.lean&view=source#L27)

### L31 residueDatum

输入为有限阿代尔矩阵。若所有指定有限位 $w_i$ 上该矩阵逐项整，则逐位点取剩余矩阵，并把这一族交给给定函数 $f$。只要有一个指定条目非整，就赋值零。[Lean 源码 · 定义](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockMatrices.lean&view=source&end=32#L29)

### L36 extendGL

扩展矩阵为 $E(g)=I+I_u(g-I)I_u^{\mathsf T}$。由 $I_u^{\mathsf T}I_u=I$，展开 $E(g)E(h)$，将括号中的 $(g-I)+(h-I)+(g-I)(h-I)$ 化为 $gh-I$，即得 $E(gh)$。单位阵保持，故 $E(g^{-1})$ 是 $E(g)$ 的双侧逆。这给出一般线性群的同态。 [坐标矩阵的左逆](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockMatrices.lean#l27-inclmatrix_transpose_mul_self) · [Lean 源码 · 定义](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockMatrices.lean&view=source&end=37#L34)

### L39 extendGL_mul_inclMatrix

右乘 $I_u$ 后，$E(g)I_u=I_u+I_u(g-I)$，因为 $I_u^{\mathsf T}I_u=I$，结果为 $I_ug$。[Lean 源码 · 证明](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockMatrices.lean&view=source&end=40#L39)

### L42 extendGL_spec

在 $u$ 的行和列上取子矩阵，$I_u(g-I)I_u^{\mathsf T}$ 正好给 $g-I$，加上单位阵限制即得 $g$。在像 $u(r)$ 之外的行上，$I_u$ 的相应行全零，因此 $E(g)$ 与单位阵同行一致。[Lean 源码 · 证明](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockMatrices.lean&view=source&end=43#L42)

### L45 mem_stabilizer_col_iff

作用于矩阵的列族，就是逐列用 $x$ 左乘。列族逐一固定当且仅当乘积矩阵 $xT$ 的每一列等于 $T$ 的对应列，即 $xT=T$。[Lean 源码 · 证明](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockMatrices.lean&view=source#L45)

### L48 eq_inclMatrix_mul_iff

先沿 $u$ 从 $T$ 提取行，再左乘 $I_u$ 把这些行放回原位置。由于 $u$ 单射，像内的每一行恢复原值，像外的行均为零。因此恢复整个 $T$ 当且仅当原像外行全部为零。[Lean 源码 · 证明](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockMatrices.lean&view=source&end=49#L47)

### L55 rangeParabolic

按是否在 $u$ 的像内把矩阵拆成两块。先取对应的块上三角子群，再沿逆转置 $g\mapsto g^{-\mathsf T}$ 取像，定义为 $\mathrm{rangeParabolic}(u)$。[Lean 源码 · 定义](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockMatrices.lean&view=source&end=56#L53)

### L59 mem_rangeParabolic_iff

块上三角子群对取逆封闭。因此逆转置所给的像等于转置所给的像。转置把像外行、像内列的零块换到像内行、像外列。故成员条件恰为 $x_{u(i),j}=0$ 对所有 $j\notin u(r)$ 成立。[Lean 源码 · 证明](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockMatrices.lean&view=source&end=60#L58)

### L62 submatrix_mul_of_mem_rangeParabolic

取乘积 $xT$ 在行 $u(i)$、列 $f(j)$ 的项。由成员判据，求和中在像外的中间指标贡献为零。将余下指标唯一写为 $u(k)$，得 $x$ 的 $(u,u)$ 块乘 $T$ 的 $(u,f)$ 子矩阵。 [二块抛物子群的成员判据](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockMatrices.lean#l59-mem_rangeparabolic_iff) · [Lean 源码 · 证明](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockMatrices.lean&view=source&end=64#L62)

### L67 index_rangeParabolic

逆转置是一般线性群的自同构，给出原块上三角子群的陪集与其像子群的陪集之间的双射，故两者指数相等。[Lean 源码 · 证明](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockMatrices.lean&view=source&end=68#L66)
