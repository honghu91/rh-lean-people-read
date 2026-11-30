# 通用子式基的逐行构造

归纳所用的交错条件来自相邻两列的半不变式。添回一行时，沿该行展开子式给出所需的首系数。 [交错条件的系数证明](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FInterlacing.lean#l21-polyrepdegree_rowexpansion_mem_interlacing) · [添回一行的子式计算](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean#l87-polyrepexists_bordering)

### L20 PolyRep.exists_minorProduct_basis

给定有限行集，每行有颜色，每列有指定颜色与高度。一个填表为每列选相应颜色的行，取这些行和前若干列的子式，再对各列相乘。要构造一组填表，使它们的子式乘积在任意交换环上都线性无关并张成相应权的 Borel 半不变模。填表的选择只依赖行、列数据。

**按行数归纳。** 行集为空时，若所有列高度为零，空的选择给常数基元 $1$。若有正高度列，无填表可选，半不变模也为零，因为常数无法有该正列权。现在选一行 $y$，把原多项式写成该行变量的多项式，其系数来自其余行的变量。对指数先比较最大的不同列指标。

记 $y$ 的颜色上的列权为 $\lambda$。交错引理说明，对半不变多项式，$y$ 行的首指数 $\gamma$ 必须满足

$$
0\le \gamma_i\le\lambda_i-\lambda_{i+1}.
$$

对每个允许的 $\gamma$，选 $\gamma_i$ 个同色、高度 $i+1$ 的列，将它们缩短一格。这样的列恰有 $\lambda_i-\lambda_{i+1}$ 个可供选择。缩短后的权为 $\lambda-\gamma$，其余颜色的权保持原值。对删去 $y$ 行且已缩短的列数据应用归纳假设。在得到的每个填表中，把 $y$ 添到先前缩短的列的末端。对这些子式沿 $y$ 的行展开，首项取该行的最后一个允许变量，系数是对应缩短列的子式。因此提升后的首项是 $y^\gamma$ 乘原填表多项式。这个构造及系数等式在任意交换环上成立。 [Lean 源码 · 空行集的情形、交错指标和基元提升](/?file=src%2FLib%2FGLn%2FSchurModule%2FMinorBasis.lean&view=source&end=36#L25) · [首指数满足交错条件](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FInterlacing.lean#l21-polyrepdegree_rowexpansion_mem_interlacing) · [缩短再补回一行的构造](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean#l87-polyrepexists_bordering)

**线性无关与张成。** 若有非零线性关系，取系数非零的各组里最大的 $\gamma$。较小组对 $y^\gamma$ 的系数贡献为零。最大组的系数是较小行集上基元的线性关系，归纳假设使它不能为零，矛盾。对于任一非零半不变多项式 $f$，其首系数仍是较小行集上的半不变多项式，权减去 $y$ 行贡献的 $\gamma$。用该组归纳基展开首系数，减去相应的提升组合，便消去 $y^\gamma$ 项。余项仍有原权，且首指数严格减小。在良基的单项式序上归纳，余项也在所构造基元的张成内。 [Lean 源码 · 分组取最大指数并用首系数消去完成张成](/?file=src%2FLib%2FGLn%2FSchurModule%2FMinorBasis.lean&view=source&end=52#L37) · [首系数的半不变权](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FInterlacing.lean#l44-polyrephasleadingtermleadingcoeff_mem_nabla)

**特征恒等式。** 只有一种颜色时，记所选填表的权单项式和为 $\chi_\lambda(x)$。加回行 $y$ 时，每个提升填表恰多出 $|\gamma|=\sum_i\gamma_i$ 个 $y$，所以

$$
\chi_\lambda(x)=\sum_\gamma x_y^{|\gamma|}
\chi_{\lambda-\gamma}(x_{\widehat y}).
$$

若 $y$ 的行号为 $i$，交替式的逐行展开给

$$
a_\lambda(x)=(-1)^i\prod_{j\ne y}(x_j-x_y)
\sum_\gamma x_y^{|\gamma|}a_{\lambda-\gamma}(x_{\widehat y}).
$$

对 $\lambda=0$，交错集合只含 $0$，因此 $a_0(x)$ 具有同一个前因子乘 $a_0(x_{\widehat y})$。把较小行集的恒等式 $\chi_{\lambda-\gamma}a_0=a_{\lambda-\gamma}$ 代入上述两式，得到 $\chi_\lambda(x)a_0(x)=a_\lambda(x)$。 [Lean 源码 · 对两个交替式同时使用末行递推](/?file=src%2FLib%2FGLn%2FSchurModule%2FMinorBasis.lean&view=source&end=58#L53) · [交替式的逐行递推](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FBordering.lean#l106-polyrepalternant_succ)

[Lean 源码](/?file=src%2FLib%2FGLn%2FSchurModule%2FMinorBasis.lean&view=source&end=58#L20)
