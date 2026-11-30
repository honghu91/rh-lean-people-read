# 广义指标、共轭与格指标

### L10 IsIntMatrix.det_mem

将 $M$ 的每个条目按假设视为 $R$ 的元素，得到 $R$ 上的矩阵。包含映射保持行列式，所以 $M$ 的行列式是这个 $R$-行列式的像。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FGeneralisedIndex.lean&view=source&end=11#L10)

### L13 IsIntMatrix.adjugate

取同一个 $R$ 上的矩阵提升。伴随矩阵通过余子式由环运算给出，`map_adjugate` 表明其像是 $M$ 的伴随矩阵，故每个条目仍在 $R$ 中。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FGeneralisedIndex.lean&view=source&end=14#L13)

### L19 one_le_genIndex

由于 $a$ 属于紧开子环 $R$ 且在环境环中可逆，`genIndex_eq_card` 将 $\operatorname{genIndex}(a)$ 写成 $R/aR$ 的基数。`genIndex_pos` 给出它严格为正，故其整数值至少为 $1$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FGeneralisedIndex.lean&view=source&end=20#L19)

### L24 genIndex_star

若 $a$ 不可逆，共轭也不可逆，两个广义指标均为零。若可逆，通过 `genIndex_eq_inv_distribHaarChar` 与紧开格的指标公式，将它们写成 $R$ 与 $aR$ 或 $\bar aR$ 的两个相对指标之比。共轭是加法群同构，保持 $R$，把 $aR$ 送到 $\bar aR$，故保持两个相对指标，所得比值相等。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FGeneralisedIndex.lean&view=source&end=29#L24)

### L33 submoduleIndex_colLattice_div

设 $L=MR^n$。对紧开加法子群 $R^n$ 及其 $M$ 像用 `inv_distribHaarChar_eq_relIndex_div`，得逆 Haar 因子为 $[R^n:R^n\cap L]/[L:R^n\cap L]$。这就是所述两个格指标之比。`distribHaarChar_GL_eq_det` 用局部紧赋值对的假设将该逆因子认作 $\operatorname{genIndex}(\det M)$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FGeneralisedIndex.lean&view=source&end=36#L33)

### L38 submoduleIndex_colLattice_intVectors

条目在 $R$ 中，所以 $L\subseteq R^n$。于是 L33 的分母 $[L:L\cap R^n]$ 为 $1$，直接得到所需等式。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FGeneralisedIndex.lean&view=source&end=41#L38)
