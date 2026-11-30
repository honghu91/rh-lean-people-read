# Cayley 图的一列坐标与 Jacobian

固定一个坐标 $k_0$，把它排在第一位。对斜 Hermitian 矩阵，抽出该列及对角实参数，剩下的方块仍为斜 Hermitian。这个分解同时用于计算紧酉群的总质量和列映射的 Jacobian。 [数学证明 · 斜 Hermitian 的实坐标公式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FSkewCoordinates.lean)

### L14 Haar.val_ne_and_ne_val

剩余坐标的指标属于子类型 $\{i:i\ne k_0\}$，因此它与 $k_0$ 双向都不相等。 [Lean 源码 · 从子类型读出指标不等](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FHaarColumnChart.lean&view=source&end=14#L13)

### L18 skewColumnEquiv

将实矩阵 $y$ 送到三项 $(t,w,\eta)$，其中 $t=y_{k_0k_0}$、$w$ 是 $S(y)$ 的第 $k_0$ 列去掉对角后的部分，$\eta$ 是其余实坐标方块。对每对 $y_{ik_0},y_{k_0i}$，取 $w_i$ 的实部与虚部相当于一次实正交变换，其余坐标只作重排。各项都可从输出恢复，因此此映射和它的逆都是保 Lebesgue 测度的实线性同构。 `skewColumnEquiv` 取的是从 $(t,w,\eta)$ 回到 $y$ 的方向。 [由 Gaussian 归一化得到保测的线性同构](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FLogDerivative.lean#l88-hasgaussianintegralexists_measurepreserving_equiv) · [Lean 源码 · 用坐标平方和与维数构造保测线性同构](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FHaarColumnChart.lean&view=source&end=22#L16)

### L24 skewColumnEquiv_spec

上一步的同构保测。按构造，其逆从 $y$ 恢复指定的对角坐标、斜 Hermitian 列和剩余实矩阵方块。 [Lean 源码 · 读出保测性及逆映射公式](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FHaarColumnChart.lean&view=source&end=25#L24)

### L27 skewOfReal_skewColumnEquiv

在 $(t,w,\eta)$ 坐标中，所表示的斜 Hermitian 矩阵是

$$
S=
\begin{pmatrix}
it&-w^*\\
w&S(\eta)
\end{pmatrix}.
$$

左上项和左下列由坐标逆式给出，右上行由斜 Hermitian 条件给出，右下仍用原来的实坐标映射。 [Lean 源码 · 逐项展开斜 Hermitian 矩阵的四块](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FHaarColumnChart.lean&view=source&end=30#L27)

### L34 cayleyChart_col_injective

取 $J=I$ 和 $\eta=0$。若 $g$ 是相应的 Cayley 元素，$D=I-S/2$ 非奇异。由 Cayley 公式写 $v=(g+I)e_{k_0}/2=D^{-1}e_{k_0}$，所以 $v$ 可由 $g$ 的第 $k_0$ 列读出。将 $Dv=e_{k_0}$ 分为两块，得到

$$
v_{\rm rest}=\tfrac12w v_{k_0},\qquad
(1-it/2)v_{k_0}+\tfrac12w^*v_{\rm rest}=1.
$$

两式共同排除 $v_{k_0}=0$。因此先由 $w=2v_{\rm rest}/v_{k_0}$ 求出列，再由第二式唯一求出 $t$。所以列映射单射。 [Cayley 分母矩阵的非奇异性](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean#l54-det_cayleydenom_one_ne_zero) · [Lean 源码 · 从 Cayley 逆矩阵的这一列恢复原始列坐标](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FHaarColumnChart.lean&view=source&end=40#L32)

### L45 abs_det_logDerivU_col_eq_cayleyDensity

仍取 $\eta=0$。把斜 Hermitian 空间分成列坐标所在的 $E$ 和剩余方块所在的 $O$。完整 Cayley 对数导数是 $A:S'\mapsto D^{-*}S'D^{-1}$。这里要求的是 $A$ 的 $E$ 到 $E$ 块 $A_{EE}$ 的绝对行列式。 [Cayley 图的对数导数](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean#l73-logderivu_cayleychart)

逆映射为 $A^{-1}(S')=D^*S'D$。当 $S'$ 只在 $O$ 的方块有值时，因 $D$ 的右下块为 $I$，$D^*S'D$ 的右下块仍是原块。所以 $(A^{-1})_{OO}=I$。定义 $T$ 在 $E$ 上等于 $A$，在 $O$ 上等于恒等映射。按块三角行列式，$\det T=\det A_{EE}$。而 $A^{-1}T$ 在 $E$ 上恒等，其 $O$ 到 $O$ 块也是恒等，因此 $\det(A^{-1}T)=1$。于是 $\det A_{EE}=\det A$。

记矩阵阶数为 $N$。完整合同变换的绝对行列式为 $|\det D^{-1}|^{2N}$，恰为 $J=I$ 的 Cayley 密度。故列坐标有同一个绝对 Jacobian。 [合同变换的绝对行列式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FLogDerivative.lean#l39-abs_det_skew_congruence) · [块三角映射的行列式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FLogDerivative.lean#l50-haardet_eq_mul_of_block_triangular) · [Lean 源码 · 利用逆合同变换的恒等方块计算列 Jacobian](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FHaarColumnChart.lean&view=source&end=55#L42)
