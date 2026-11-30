# Hermitian 对合与酉群矩阵的范数

这里的矩阵范数是 Euclidean 算子范数。保持 Hermitian 对合的矩阵满足一个显式逆式，由此可同时控制矩阵、其逆和行列式。 [Hermitian 对合的定义](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean#l12-isherminvolution) · [逆矩阵的算子范数](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean#l46-unorm_inv) · [行列式的绝对值](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean#l41-unorm_det)

### L12 IsHermInvolution

要求 $J^*=J$ 且 $J^2=I$。第一个条件给出 Hermitian 形式，第二个条件使该形式的矩阵可逆且自逆。 [Lean 源码 · 自伴性与平方等于单位阵](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean&view=source&end=13#L11)

### L17 符号对角矩阵是 Hermitian 对合

符号矩阵为实对角矩阵，且每个对角元是 $1$ 或 $-1$。共轭转置保持它，平方把每项变成一。 [Lean 源码 · 按符号逐项验证对角矩阵的两个条件](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean&view=source&end=18#L17)

### L20 单位阵是 Hermitian 对合

$I^*=I$ 且 $I^2=I$，所以单位阵满足条件。 [Lean 源码 · 单位阵的 Hermitian 对合实例](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean&view=source#L20)

### L22 IsHermInvolution.det_ne_zero

由 $J^2=I$，$J$ 有左逆 $J$，故 $\det J\ne0$。也可直接取行列式得到 $(\det J)^2=1$。 [Lean 源码 · 从左逆得到非零行列式](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean&view=source&end=23#L22)

### L27 skewOfReal

把实矩阵 $y$ 送到斜 Hermitian 矩阵 $S(y)$。对角项是 $iy_{aa}$。每对不同指标给出

$$
S(y)_{ab}=\frac{y_{ab}-y_{ba}}{\sqrt2}+i\frac{y_{ab}+y_{ba}}{\sqrt2},
\qquad
S(y)_{ba}=-\overline{S(y)_{ab}}.
$$

各项都是实线性的，因此构成从实矩阵到复矩阵的实线性映射。 [Lean 源码 · 斜 Hermitian 矩阵的实坐标构造](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean&view=source&end=29#L25)

### L33 skewCoords

沿对角项取 $\Re X_{aa}+\Im X_{aa}$，非对角项取 $(\Re X_{ab}+\Im X_{ab})/\sqrt2$。在斜 Hermitian 子空间上，这个实线性映射恰恢复构造 $S(y)$ 时的 $y$。 [Lean 源码 · 定义反向的实坐标映射](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean&view=source&end=34#L31) · [数学证明 · 两个实坐标映射互逆](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FSkewCoordinates.lean#l37-skewofreal_skewcoords)

### L36 IsHermInvolution.isUnit

$J$ 与自身相乘得到单位矩阵，因此 $J$ 是矩阵环的单位，逆仍为 $J$。 [Lean 源码 · 用 $J$ 本身给出逆](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean&view=source#L36)

### L38 IsHermInvolution.mem_unitary

$J^*J=J^2=I$，同样 $JJ^*=I$，因此 $J$ 对标准 Euclidean 内积也是酉矩阵。 [Lean 源码 · 用自伴与对合的条件验证 Euclidean 酉性](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean&view=source&end=39#L38)

### L41 U.norm_det

对 $g\in U(J)$，在 $g^*Jg=J$ 中取行列式。由于 $\det J\ne0$，约去它得 $\overline{\det g}\det g=1$，因此 $|\det g|=1$。 [对合矩阵的行列式非零](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean#l22-isherminvolutiondet_ne_zero) · [Lean 源码 · 用保持形式的行列式落在单位圆上](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean&view=source&end=42#L41)

### L46 U.norm_inv

由群的等式 $g^*Jg=J$ 和 $J^{-1}=J$，得到 $g^{-1}=Jg^*J$。左右乘 Euclidean 酉矩阵 $J$ 保持算子范数，取共轭转置也保持它，所以 $\|g^{-1}\|=\|g\|$。 [对合矩阵本身是 Euclidean 酉矩阵](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean#l38-isherminvolutionmem_unitary) · [Lean 源码 · 用显式逆式与两个酉乘法的等距性](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean&view=source&end=48#L46)

### L50 U.one_le_norm

矩阵维数为正时，单位阵的算子范数为一。由 $g^{-1}g=I$ 和范数次乘性，$1\le\|g^{-1}\|\|g\|=\|g\|^2$。取非负平方根即得 $\|g\|\ge1$。 [Lean 源码 · 估计逆与原矩阵的乘积](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean&view=source&end=51#L50)
