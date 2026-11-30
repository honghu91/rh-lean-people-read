# 定号自守形式一侧的 Hecke 迹公式

### L13 definiteForms

取三类函数条件的交。函数 $F$ 满足 $F(\iota(y)x)=\xi(y)F(x)$，沿水平子群 $K(\mathfrak N)$ 右平移不变，并且在不满足 `IsSignedFrame` 条件的 $x$ 处为零，此处符号矩阵取 $1$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FTraceFormula%2FDefiniteTrace.lean&view=source&end=14#L13)

### L21 definiteForms.rep

先让群代数按右平移作用，再限制到 Hecke 子代数。右平移保持左 $\xi$ 等变性。Hecke 元素是由 $\operatorname{GU}^+$ 中的元素张成的，引理 `isSignedFrame_mul_iff` 表明沿这些元素右平移保持定号框架条件，因此也保持消失条件。Hecke 代数的 `fixedToEigen` 条件把右 $K(\mathfrak N)$ 不变向量送到右 $K(\mathfrak N)$ 不变向量。整个函数子空间于是对该作用稳定，可用 `Representation.subrepresentation` 限制。 [定号框架条件的平移不变性](/proof/notes?file=src%2FLib%2FShimura%2FTransfer%2FMarkedPairs.lean#l21-issignedframe_mul_iff) · [群代数保持固定向量的条件](/proof/notes?file=src%2FLib%2FShimura%2FHeckeTower%2FGroupRingOperators.lean#l32-fixedtoeigen) · [Lean 源码](/?file=src%2FLib%2FShimura%2FTraceFormula%2FDefiniteTrace.lean&view=source&end=24#L21)

### L33 trace_definiteForms

假设系数表示空间 $W$ 有限维，水平满足 neat 条件。写 $K=K(\mathfrak N)$，$\iota=\operatorname{toFinGL}$。取所有有定号框架的双陪集 $i$，代表元记作 $x_i$。由 `finite_isSignedFrame_classes` 及水平的开性，此指标集有限。任一有限阿代尔矩阵 $g$ 可写为 $\iota(y)x k$，其中 $x$ 是它所在双陪集的代表元，$k\in K$。由 `isSignedFrame_mul_iff`，$g$ 是定号框架当且仅当 $x$ 是，此时 $x=x_i$。若两种这样的表达给出相同右陪集，双陪集判定给相同的 $i$。两个有理矩阵之商经 $x_i$ 共轭后落在 $K$。对符号矩阵 $1$ 使用 neat 条件得商为 $1$。故在定号情形有唯一的 $(i,y)$，在其余情形无解。

将 `trace_eq_weighted_sum` 用于这些代表元，权取 $1$，两个扭转也都取恒等，纤维有限集是上面的单点或空集。得到形式空间有限维，及迹 [一般加权迹公式](/proof/notes?file=src%2FLib%2FShimura%2FTraceFormula%2FTraceFormula.lean#l15-trace_eq_weighted_sum)
$$
\sum_i\sum_y^{\mathrm{fin}} f_a(x_i^{-1}\iota(y)x_i)\,\operatorname{tr}\xi(y),
$$
其中 $f_a$ 是 Hecke 元素在右陪集上的函数。固定 $i$，映射 $y\mapsto x_i^{-1}\iota(y)x_iK$ 单射，仍由 neat 条件。因此 $f_a$ 的有限支集只允许有限多个 $y$。

对每个标记 $\mu$，把 $(i,y,\mu)$ 送到 $(x_iK,y^{-1},\mu)$ 的有理群轨道。等轨道时，第一坐标所在的双陪集相同，故两者都取了同一个代表元的右陪集。连接该陪集的有理矩阵按 neat 条件必为 $1$，于是 $y$ 与 $\mu$ 也相同，映射为单射。每个定号项非零的轨道都在像中，用上述双陪集分解把其第一坐标搬到某个 $x_iK$。由 `countTerm_mk`，拉回后的非零项要求 $f_a(x_i^{-1}\iota(y)x_i)\ne0$。指标 $i$、标记 $\mu$ 及每个 $i$ 所允许的 $y$ 都有限，于是轨道项有限支撑。 [轨道项在代表元处的公式](/proof/notes?file=src%2FLib%2FShimura%2FTransfer%2FMarkedPairs.lean#l54-countterm_mk)

最后，若 $f_a$ 在上述陪集处为零，两种求和的对应项都为零。否则正则性给 $y^{-1}$ 的特征多项式 $P$ 可分，故题设给 $\operatorname{tr}\xi(y)=\sum_\mu w(P,\mu)$。展开这个有限和并沿单射把求和搬到轨道，使用 `countTerm_mk` 识别每项，得所求迹等式。 [Lean 源码](/?file=src%2FLib%2FShimura%2FTraceFormula%2FDefiniteTrace.lean&view=source&end=61#L33)
