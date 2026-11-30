# 由矩阵环商估计分块行列式估值

### L14 exists_rows_addVal_det_le

记 $O$ 为给定 DVR，$\psi$ 为满射。将指标对 $(j,\ell)$ 展平。对 $t\in N$ 定义行向量 $\lambda(t)_{j,\ell}=\sum_c\psi(t_j)_{c,\ell}$，令 $L=pO^{\iota\times d}+\lambda(N)$。对 $L$ 用 `exists_matrix_addVal_det_le_length`，得到各行在 $L$ 的方阵 $M$ 和模 $p$ 的子模 $S$，使 $\operatorname{val}(\det M)\le\operatorname{length}(S)$，且 $S$ 中每个向量都与 $L$ 正交。

把 $S$ 中的向量写成一组 $w_j\in(O/p)^d$。固定 $t\in N$ 和行号 $c$。由 $\psi$ 满射，可把只保留第 $c$ 行的对角投影矩阵从 $M_d(O)$ 提升到 $A$，用其左乘 $t$ 后仍在 $N$。对这个新行应用 $\lambda$ 得到的配对，正是 $\sum_j\psi(t_j)w_j$ 的第 $c$ 坐标，故为零。于是展平的逆将 $S$ 单射到假设中的 $Z$。长度单调性给出 $\operatorname{val}(\det M)\le b$。

对 $M$ 的每行 $(i,c)$，由成员关系选 $t_{i,c}\in N$，使该行模 $p$ 等于 $\lambda(t_{i,c})$。将只在第 $c$ 行全为一的矩阵提升到 $A$，用它左乘 $t_{i,c}$ 后对 $c$ 求和，定义 $B$ 的第 $i$ 行。各行仍在 $N$，且 $\psi(B)$ 展开的分块矩阵逐项模 $p$ 等于 $M$。行列式也模 $p$ 相同，而 $\operatorname{val}(\det M)\le b<\operatorname{val}(p)$，故两行列式的赋值相同，得到结论。 [从关系模选取方阵](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean#l160-exists_matrix_addval_det_le_length) · [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FBlockFittingBound.lean&view=source&end=30#L14)
