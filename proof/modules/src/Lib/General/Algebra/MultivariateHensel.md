# 多变量 Hensel 引理

### L11 IsAICLocal.multivariate_hensel

令 $C=A[X_i]/(X_i-p_i(X))_i$。各 $p_i$ 的系数都在极大理想中，所以零点给出 $C\to k=A/\mathfrak m_A$。方程的 Jacobian 在这个点为恒等矩阵，因为各偏导中的 $p_i$ 项也消失。故在 Jacobian 行列式处局部化后，零点给出该局部化的 $k$ 点，且所得呈示是相对维数零的标准光滑呈示。

对这个 $k$ 点用 `IsEtaleAt.exists_isStandardEtale`，经过在该点非零的进一步局部化得到标准 étale 呈示。其 $k$ 点由首一多项式的根及需要保持可逆的局部化元素的数据给出。由 `IsAIC.exists_root_map_eq`，首一多项式有提升指定剩余根的根。局部化元素在该根处仍有非零余像，在局部环 $A$ 中因此为单位。标准 étale 呈示给出到 $A$ 的代数映射，限制到原始呈示，再取各变量的像 $x_i$。映射保持关系，故 $x_i=p_i(x)$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FMultivariateHensel.lean&view=source&end=24#L11)
