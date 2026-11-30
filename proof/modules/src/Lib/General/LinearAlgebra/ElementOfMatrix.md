# 阿代尔保型矩阵与酉群元素

### L15 G.ofMat

设 $J$ 为标准型，$m^*Jm=J$。由 `isUnit_stdForm`，$J$ 可逆。取行列式知 $\det(m^*)\det(J)\det(m)=\det(J)$。消去可逆的 $\det(J)$，可得 $\det(m)$ 是单位，因而 $m$ 可逆。因此 `U.of` 用 $m$ 及其保型等式构造 $U(J)$ 的元素。再取 `G.toUnitary` 的逆，得到 $G(E,s)$ 的元素。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FElementOfMatrix.lean&view=source#L15)

### L17 G.mat_ofMat

`G.mat` 先用 `G.toUnitary` 取保型元素，再取其底层矩阵。与 `G.ofMat` 组成后，等价映射抵消，`U.of` 保存的底层矩阵就是 $m$。按定义等于 $m$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FElementOfMatrix.lean&view=source#L17)
