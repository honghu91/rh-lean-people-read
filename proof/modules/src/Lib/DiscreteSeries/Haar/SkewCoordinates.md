# 斜 Hermitian 矩阵的实坐标

记 $S=\operatorname{skewOfReal}$、$c=\operatorname{skewCoords}$。若 $y$ 是实矩阵，则 $S(y)_{aa}=iy_{aa}$，而在 $a\ne b$ 时有

$$
S(y)_{ab}=\frac{y_{ab}-y_{ba}}{\sqrt2}
+i\frac{y_{ab}+y_{ba}}{\sqrt2}.
$$

反向取 $c(X)_{ab}=(\Re X_{ab}+\Im X_{ab})/\sqrt2$ 于非对角项，取 $c(X)_{aa}=\Re X_{aa}+\Im X_{aa}$。 [两个实线性坐标映射](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean#l27-skewofreal "从这组定义或引理的第一条中文小节开始")

### L14 det_mulLeft_mulRight_real

对 $m\times n$ 的复矩阵 $X$，按列向量化后，映射 $X\mapsto PXQ$ 由 Kronecker 矩阵 $Q^{\mathsf T}\otimes P$ 表示。其复行列式为 $(\det P)^n(\det Q)^m$。把复线性映射视作实线性映射时，实行列式是复行列式的模平方。因此所求为 $|\det P|^{2n}|\det Q|^{2m}$。 [Lean 源码 · 取 Kronecker 行列式并限制标量到实数](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FSkewCoordinates.lean&view=source&end=18#L12)

### L20 exists_U_coe_eq

设 $J$ 是 Hermitian 对合。若 $X^*JX=J$，则 $J^{-1}X^*J$ 是 $X$ 的左逆。有限阶方阵有左逆即为可逆，所以 $X$ 属于保持 $J$ 的酉群，且其群元素的底层矩阵正是 $X$。 [Hermitian 对合可逆](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean#l36-isherminvolutionisunit) · [Lean 源码 · 由保持形式的矩阵等式构造酉群元素](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FSkewCoordinates.lean&view=source#L20)

### L22 isClosedEmbedding_U

对 Hermitian 对合 $J$，在全体矩阵中 $X^*JX=J$ 是闭条件，且该条件蕴含可逆性。逆矩阵在这组矩阵上由连续公式 $J^{-1}X^*J$ 给出，因此只记底层矩阵仍保留原酉群拓扑。由此 $U(J)$ 闭嵌入矩阵空间。 [Lean 源码 · 用可逆 $J$ 的酉群闭嵌入引理](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FSkewCoordinates.lean&view=source#L22)

### L24 continuous_U_iff_matrix

既然酉群拓扑由底层矩阵的嵌入诱导，一个取值于 $U(J)$ 的映射连续当且仅当其矩阵坐标映射连续。 [Lean 源码 · 从拓扑嵌入得到连续性等价](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FSkewCoordinates.lean&view=source&end=25#L24)

### L31 skewCoords_skewOfReal

对角项 $iy_{aa}$ 由取虚部恢复 $y_{aa}$。非对角项的实部加虚部为 $\sqrt2\,y_{ab}$，再除以 $\sqrt2$ 恢复 $y_{ab}$。所以 $c(S(y))=y$。 [Lean 源码 · 分对角项和非对角项计算复合映射](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FSkewCoordinates.lean&view=source&end=32#L31)

### L34 conjTranspose_skewOfReal

对角项纯虚，故共轭得其负值。对 $a\ne b$，交换 $a,b$ 令实部变号，虚部保持，再取共轭得到 $-S(y)_{ab}$。因此 $S(y)^*=-S(y)$。 [Lean 源码 · 逐项验证共轭转置为负](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FSkewCoordinates.lean&view=source&end=35#L34)

### L37 skewOfReal_skewCoords

设 $X^*=-X$。对角项纯虚，先取其虚部再乘 $i$ 即恢复它。若 $X_{ab}=u+iv$，则 $X_{ba}=-u+iv$，所以两实坐标分别为 $(u+v)/\sqrt2$ 与 $(-u+v)/\sqrt2$。代入 $S$ 恰恢复 $X_{ab}$，故 $S(c(X))=X$。 [Lean 源码 · 用斜 Hermitian 条件恢复每个复矩阵项](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FSkewCoordinates.lean&view=source&end=38#L37)
