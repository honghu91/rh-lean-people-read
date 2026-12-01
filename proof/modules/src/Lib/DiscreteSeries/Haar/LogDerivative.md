# 酉群上的对数微分与实行列式

设 $G=U(J)$，$J$ 为 Hermitian 对合。把群的切向量用 $Jg^{-1}dg$ 移到斜 Hermitian 矩阵空间，再用实坐标取行列式。这个行列式既用于 Cayley 密度，也用于沿一列坐标对密度作积分。 [数学证明 · 用对数微分计算 Cayley 密度](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean#l128-abs_det_logderivu_cayleychart)

### L19 DifferentiableAtU

对实赋范空间中的一点 $p$，要求将 $\Phi(p)\in U(J)$ 看作复矩阵后，$\Phi$ 在 $p$ 实可微。 [Lean 源码 · 按矩阵分量定义取值于酉群的可微性](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FLogDerivative.lean&view=source&end=19#L17)

### L23 logDerivU

写 $g=\Phi(p)$，$d\Phi_p(v)$ 为矩阵微分。定义

$$
\omega_\Phi(p)(v)=g^*J\,d\Phi_p(v)=Jg^{-1}d\Phi_p(v).
$$

第二式用 $g^*Jg=J$。这就是 $Jg^{-1}dg$ 在参数方向 $v$ 上的拉回。 [Lean 源码 · 以左乘 $g^*J$ 定义对数微分](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FLogDerivative.lean&view=source&end=23#L21)

### L27 conjTranspose_logDerivU

对恒等式 $\Phi^*J\Phi=J$ 在 $p$ 求导，得到

$$
d\Phi_p(v)^*Jg+g^*Jd\Phi_p(v)=0.
$$

两项互为共轭转置，因此 $\omega_\Phi(p)(v)^*=-\omega_\Phi(p)(v)$。 [Lean 源码 · 微分保持 Hermitian 形式的等式](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FLogDerivative.lean&view=source&end=30#L27)

### L32 logDerivU_mul

写 $g=\Phi(p)$、$h=\Psi(p)$。乘积求导给出 $d(gh)=dg\,h+g\,dh$。因此

$$
J(gh)^{-1}d(gh)
=h^*(Jg^{-1}dg)h+Jh^{-1}dh,
$$

其中 $Jh^{-1}=h^*J$。这就是乘积的对数微分公式。 [Lean 源码 · 展开矩阵乘积的微分并使用群关系](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FLogDerivative.lean&view=source&end=34#L32)

### L39 abs_det_skew_congruence

设 $C$ 为 $N\times N$ 复矩阵。令 $L_C(X)=C^*XC$，其作用保持斜 Hermitian 子空间 $\mathcal K$。任意复矩阵唯一写作 $S+iT$，其中 $S,T\in\mathcal K$，由斜 Hermitian 部分和 Hermitian 部分得到。$L_C$ 复线性，所以在实分解 $\mathcal K\oplus i\mathcal K$ 上有两个相同的块。由左右乘矩阵的实行列式公式，整个空间上的行列式为 $|\det C|^{4N}$。因此单块的绝对行列式为 $|\det C|^{2N}$。

若还复合一个参数线性映射，则乘上该映射写在同一实坐标中的绝对行列式。这也涵盖 $C$ 奇异时两边同为零的情形。 [数学证明 · 复矩阵空间中左右乘法的实行列式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FSkewCoordinates.lean#l14-det_mulleft_mulright_real) · [Lean 源码 · 将全矩阵空间分成两个相同的实块](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FLogDerivative.lean&view=source&end=46#L36)

### L50 Haar.det_eq_mul_of_block_triangular

若 $V\times W$ 上的线性变换的第一分量只依赖于 $v$，且为 $Av$，则在乘积基中的矩阵是

$$
\begin{pmatrix}A&0\\ C&B\end{pmatrix}.
$$

块三角矩阵的行列式为 $\det A\det B$，其中 $B$ 是 $W$ 到 $W$ 的块。 [Lean 源码 · 选取乘积基并用块三角行列式公式](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FLogDerivative.lean&view=source&end=54#L48)

### L61 乘积空间的加法 Haar 测度

两个空间上的加法 Haar 测度取乘积。按分量平移时，每份测度都保持，因此乘积测度也是加法 Haar 测度。 [Lean 源码 · 两份加法 Haar 测度的乘积实例](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FLogDerivative.lean&view=source#L61)

### L63 矩阵坐标上的 Gaussian 归一化

设单个 $V$ 坐标的 Gaussian 函数由 $q$ 给出。矩阵上的函数是所有 $q(x_{ab})$ 之和，故 Gaussian 指数函数逐项分解。沿行列的有限积测度逐次积分，各因子使用单坐标归一化，因此新归一化指数等于单坐标指数乘矩阵项数。 [Gaussian 积分归一化](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean#l68-hasgaussianintegral) · [Lean 源码 · 对行和列各应用一次 Gaussian 乘积结构](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FLogDerivative.lean&view=source&end=64#L63)

### L67 circleScalar

对 $t\in\mathbb R$，取 $g=e^{it}I$。因为 $|e^{it}|=1$，有 $g^*Jg=J$，所以它是酉群中的标量旋转。 [Lean 源码 · 用模为一的复指数构造旋转](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FLogDerivative.lean&view=source&end=68#L66)

### L74 lintegral_gaussian_eq_one

Gaussian 归一化在参数 $\pi$ 处给出 $\int e^{-\pi q(x)}dx=1$。被积函数非负，将普通积分转为扩展非负积分后仍等于一。 [Lean 源码 · 在 Gaussian 积分公式中取参数 $\pi$](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FLogDerivative.lean&view=source&end=75#L72)

### L80 HasGaussianIntegral.measurePreserving

设 $e:V\to W$ 是实线性同构，且 $q'(ex)=q(x)$。推前的体积与 $W$ 原有体积都是加法 Haar 测度，所以相差一个正比例。由于 $e$ 搬运了 Gaussian 函数，$e^{-\pi q'}$ 对两份测度的积分都是一。比例因子只能是一，所以 $e$ 保测。 [Lean 源码 · 以同一个 Gaussian 积分识别两份 Haar 测度](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FLogDerivative.lean&view=source&end=83#L77)

### L88 HasGaussianIntegral.exists_measurePreserving_equiv

设线性映射 $f$ 从实矩阵空间到同维的 $V$，且 $q(fy)=\sum_{a,b}y_{ab}^2$。当 $fy=0$，由 $q(0)=q(f0)=0$，各平方之和为零，故 $y=0$。所以 $f$ 单射，同维使其为同构。矩阵平方和与 $q$ 在 $f$ 下相容，由 L80 得同构保测。取其逆得到所需的 $e$，其逆恰是原来的 $f$。 [Lean 源码 · 用平方和验证核平凡，再用同维和 Gaussian 归一化](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FLogDerivative.lean&view=source&end=93#L85)
