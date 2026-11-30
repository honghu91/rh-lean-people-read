# 酉群矩阵的块对角行列式

### L11 norm_det_blockDiagPart

按 $\varepsilon_i=\sigma$ 与其补集分块，块对角部分的行列式是这两个主子式的积，因为 $\mathbb Z^\times$ 只有两个符号。由 `U.principalMinor_compl`，补块主子式等于 $\det g$ 乘原块主子式的共轭。酉相似方程给 $|\det g|=1$，所以取绝对值后得到原块主子式模的平方。 [互补主子式恒等式](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean#l173-uprincipalminor_compl) · [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockDiagonalDet.lean&view=source&end=14#L11)

### L16 U.principalMinor_sign_ne_zero

由 `isAccretive_blockDiagPart_inv_mul`，块对角部分的行列式非零。若该主子式为零，L11 给出块对角行列式的模为零，矛盾。 [块对角部分的行列式非零](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean#l225-isaccretive_blockdiagpart_inv_mul) · [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockDiagonalDet.lean&view=source&end=17#L16)

### L19 sq_le_norm_det_blockDiagPart

假设指标集非空。由 `exists_polar` 写 $g=kz$，其中 $k$ 属于最大紧子群，$z$ 正定。$k$ 是保持符号块的普通酉矩阵，故左乘它既保持算子范数，也只把块对角行列式乘模为 $1$ 的因子。又 $z^*=z$ 且 $z^{-1}=S z S$，其中 $S=\operatorname{diag}(\varepsilon)$，于是块对角部分为 $(z+z^{-1})/2$。在正定谱中，其行列式为各 $(\lambda+\lambda^{-1})/2$ 的乘积，每因子至少 $1$。谱的最大值为 $\|z\|$，而 $\|z^{-1}\|=\|z\|$，故谱中也有 $\|z\|^{-1}$。若 $\|z\|=1$，乘积至少 $1$ 已足够。否则这两个谱值不同，所对应的两个因子都至少 $\|z\|/2$。乘上其余至少 $1$ 的因子，得所需下界。 [酉群的极分解](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean#l196-exists_polar) · [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockDiagonalDet.lean&view=source&end=31#L19)
