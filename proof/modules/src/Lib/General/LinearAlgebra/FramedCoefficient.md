# 矩阵对数、Lagrange 权与换框后的系数

前半部分使用矩阵的 Frobenius 范数。矩阵对数只在单位阵的小邻域内用于行列式公式。插值权随后用于把一组整数节点的幂构造成指定 Gram 矩阵的列。最后将对角 Hermitian 形式上的矩阵系数及其卷积恒等式搬到一般框架。 [数学证明 · 利用插值权构造 Bessel 峰值处的框架](/proof/notes?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean#l108-issteepexists_istwofactor_besselpairhom)

### L15 intDiagonal

把整数向量 $w$ 的各项嵌入 $\mathbb C$，放到主对角线上，其余项置零，得到 $\operatorname{diag}(w)$。 [Lean 源码 · 整数向量的复对角矩阵](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=15#L14)

### L17 frobenius_norm_sq_eq_sum

Frobenius 范数是全部矩阵项组成的向量的 Euclidean 范数，因此 $\|X\|_{\rm F}^2=\sum_{i,j}|X_{ij}|^2$。 [Lean 源码 · 展开 Frobenius 范数并平方](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=18#L17)

### L20 norm_trace_mul_le

$\operatorname{tr}(XY)=\sum_{i,j}X_{ij}Y_{ji}$。这是 Frobenius 内积 $\langle X^*,Y\rangle$，取模并用 Cauchy–Schwarz 得 $|\operatorname{tr}(XY)|\le\|X\|_{\rm F}\|Y\|_{\rm F}\le\rho\sigma$。 [Lean 源码 · 将乘积的迹作为矩阵内积估计](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=22#L20)

### L24 trace_star_mul_self_eq_norm_sq

展开 $(X^*X)_{jj}=\sum_i|X_{ij}|^2$，再对 $j$ 求和，得到 $\operatorname{tr}(X^*X)=\|X\|_{\rm F}^2$。右边视为实数嵌入复数。 [Lean 源码 · 逐项把共轭乘积写为模平方](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=25#L24)

### L27 frobenius_norm_mul_of_unitary

若 $X^*X=I$，则 $(XY)^*(XY)=Y^*Y$。取迹得到 Frobenius 范数平方相等，取非负平方根即 $\|XY\|_{\rm F}=\|Y\|_{\rm F}$。 [Lean 源码 · 用 $X^*X=I$ 化简范数平方](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=28#L27)

### L30 norm_smul_le_of_le_one

若 $0\le\rho\le1$ 且 $\|X\|_{\rm F}\le\sigma$，则 $\|\rho X\|_{\rm F}=\rho\|X\|_{\rm F}\le\sigma$。 [Lean 源码 · 非负缩放因子至多一](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=31#L30)

### L33 inv_one_add_bounds

若 $\|X\|_{\rm F}\le\sigma\le1/2$，由 Neumann 级数，$I+X$ 可逆，且

$$
(I+X)^{-1}-I=\sum_{j\ge1}(-X)^j.
$$

Frobenius 范数次乘，所以右边的范数至多 $\sigma/(1-\sigma)\le2\sigma$。可逆性给出非零行列式和左右两个逆式。 [Lean 源码 · 取小扰动的逆并估计逆与单位阵之差](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=39#L33)

### L42 logOneAdd

定义 $\mathcal L(X)=\int_0^1 (I+sX)^{-1}X\,ds$。若 $\|X\|_{\rm F}<1$，沿整条线段一致收敛的 Neumann 级数可逐项积分，得到 $\mathcal L(X)=\sum_{j\ge1}(-1)^{j-1}X^j/j$。这就是 $I+X$ 在单位阵附近的矩阵对数。 [Lean 源码 · 矩阵对数的积分定义](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=42#L41)

### L44 trace_mul_logOneAdd

当 $\|X\|_{\rm F}\le1/2$ 时，每个 $I+sX$（$0\le s\le1$）都可逆，故矩阵逆沿这条线段连续。由紧区间上的连续性，被积函数可积。把连续线性映射 $Y\mapsto\operatorname{tr}(DY)$ 移到积分外，得到

$$
\int_0^1\operatorname{tr}\bigl(D(I+sX)^{-1}X\bigr)\,ds
=\operatorname{tr}\bigl(D\mathcal L(X)\bigr).
$$

[Lean 源码 · 验证积分连续性并交换迹与积分](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=48#L44)

### L52 det_one_add_eq_exp_trace_logOneAdd

令 $A(t)=I+tX$，$L(t)=\int_0^t\operatorname{tr}(A(s)^{-1}X)\,ds$。在 $0\le t\le1$ 上 $A(t)$ 可逆。Jacobi 公式与微积分基本定理给出

$$
\frac{d}{dt}\det A(t)=\det A(t)\operatorname{tr}(A(t)^{-1}X),
\qquad
L'(t)=\operatorname{tr}(A(t)^{-1}X).
$$

于是 $\det A(t)\exp(-L(t))$ 的导数为零，在 $t=0$ 等于一，故在 $t=1$ 也等于一。由 L44 取 $D=I$，$L(1)=\operatorname{tr}(\mathcal L(X))$，从而 $\det(I+X)=\exp(\operatorname{tr}\mathcal L(X))$。 [Lean 源码 · 对行列式与指数的比求导](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=63#L50)

### L65 norm_logOneAdd_le

若 $\|X\|_{\rm F}\le1/2$，L33 应用于 $sX$ 给出 $\|(I+sX)^{-1}-I\|_{\rm F}\le2s\|X\|_{\rm F}$。因此

$$
\|(I+sX)^{-1}X\|_{\rm F}
\le \bigl(1+2s\|X\|_{\rm F}\bigr)\|X\|_{\rm F}
\le 2\|X\|_{\rm F}.
$$

在单位长度的区间上积分，得到 $\|\mathcal L(X)\|_{\rm F}\le2\|X\|_{\rm F}$。 [Lean 源码 · 逐点估计积分核的范数](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=67#L65)

### L69 norm_proj_mul_le

设 $P=P^*=P^2$。则 $U=2P-I$ 是酉矩阵，且 $PX=(X+UX)/2$。由酉矩阵保持 Frobenius 范数及三角不等式，$\|PX\|_{\rm F}\le\|X\|_{\rm F}\le\rho$。 [Lean 源码 · 把投影写成恒等与酉对合的平均](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=71#L69)

### L77 coordProj

给定坐标谓词 $p$，对满足 $p(i)$ 的坐标在对角线填一，其余位置填零，得到坐标投影矩阵。 [Lean 源码 · 定义由坐标条件给出的对角投影](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=77#L75)

### L79 isStarProjection_coordProj

坐标投影为取值在 $\{0,1\}$ 的实对角矩阵，因而共轭转置等于自身，且平方等于自身。 [Lean 源码 · 检查自伴性和幂等性](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=80#L79)

### L82 norm_entryMask_le

按条件保留某些矩阵项并将其余置零，Frobenius 范数平方的和只保留原来的一部分非负项，所以范数不会增加。 [Lean 源码 · 逐项比较掩码后的平方和](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=83#L82)

### L85 isAccretive_of_norm_sub_one_lt

若 $\|X-I\|_{\rm F}<1$，对任意非零 $v$，

$$
\Re(v^*Xv)\ge
\|v\|^2-\|X-I\|_{\rm F}\|v\|^2>0.
$$

这里用算子范数至多为 Frobenius 范数。因此 $X$ 的 Hermitian 部分正定。 [Lean 源码 · 从单位阵附近的严格范数界得到正定 Hermitian 部分](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=89#L85)

### L91 flenstedJensen_shift_eq_conj

记 $\Xi(A,Z)$ 为 Flensted–Jensen 积分，令 $B=I-u$。题设允许 $u_{ij}$ 非零的地方都处在同号块内，且 $\ell_i<\ell_j$。所以 $B$ 是按 $\ell$ 次序上三角、对角全为一的同号分块矩阵。设 $X,BX$ 的 Hermitian 部分都正定。分解不变性给出 $\Xi(I,BX)=\Xi(B,X)$。最低 $K$ 型的权子式在左乘 $B$ 时只乘上对角特征，而 $B$ 的对角全为一，所以 $\Xi(B,X)=\Xi(I,X)$。 [引用引理 · 正定 Hermitian 部分下的分解不变性](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean#l67-flenstedjensen_eq_of_accretive) · [引用引理 · 权子式对三角矩阵的协变性](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FMinorEquivariance.lean#l34-iskdominantweightminors_oppborel_mul)

在 $\Xi(I,Z)$ 的积分中，分子是紧群权子式的模平方。将 $Z$ 换成 $Z^*$，所得分母由原分母取共轭得到，因为所用主子式与共轭转置相容。归一化常数为实数，故 $\Xi(I,Z^*)=\overline{\Xi(I,Z)}$。合并前段等式即得 $\Xi(I,(BX)^*)=\overline{\Xi(I,X)}$。 [写出归一化积分](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean#l106-hcparamflenstedjensen) · [Lean 源码 · 合并三角协变性与积分取共轭](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=98#L91)

### L106 exists_lagrange_weights

给定严格下降的整数节点 $x_0,\ldots,x_{M-1}$。第 $k$ 项的节点差乘积 $d_k=\prod_{j\ne k}(x_k-x_j)$ 中恰有 $k$ 个负因子。其绝对值是正整数，所以取 $c_k=\sqrt{|d_k|}$ 得 $c_k\ge1$ 且 $d_k=(-1)^k c_k^2$。对次数小于 $M$ 的多项式 $P$，Lagrange 插值式是

$$
P(T)=\sum_{k=0}^{M-1}P(x_k)
\frac{\prod_{j\ne k}(T-x_j)}{d_k}.
$$

每个分子的 $T^{M-1}$ 系数为一，故 $[T^{M-1}]P=\sum_k(-1)^k P(x_k)/c_k^2$。当节点集为空，次数假设只允许零多项式，等式也成立。 [Lean 源码 · 数节点差的负因子，并使用插值首项系数公式](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=112#L102)

### L117 SignFrame

带符号框架是一个可逆矩阵 $p$，满足 $p^*Jp=\operatorname{diag}(\varepsilon)$。这表示 $p$ 的列在形式 $J$ 下具有指定的正负号配对。 [Lean 源码 · 框架的可逆性与 Gram 条件](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=117#L116)

### L123 frameEquiv

若 $g^*Jg=J$，将该式在 $p$ 的基下重写，得到 $p^{-1}gp$ 保持 $\operatorname{diag}(\varepsilon)$。反向用 $p$ 共轭。两映射是连续的群同态且互逆，因而构成拓扑群同构。 [Lean 源码 · 基变换的连续共轭同构](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=123#L121)

### L126 HCParam.psiInFrame

框架中的矩阵系数是在对角形式的系数函数中代入 $p^{-1}gp$。因此 $\psi_{\rm fr}(g)=\psi_\ell(p^{-1}gp)$。 [Lean 源码 · 将矩阵系数沿框架同构拉回](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=126#L125)

### L129 continuous_psiInFrame

对角形式上的矩阵系数连续，框架同构也连续，所以复合得到的 $\psi_{\rm fr}$ 连续。 [Lean 源码 · 连续函数的复合](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=130#L128)

### L132 measurePreserving_frameEquiv

框架 $p$ 将 $J$ 变为 $\operatorname{diag}(\varepsilon)$。紧对偶 Haar 测度的换框公式适用于这样的 Hermitian 形式同构，并确保选定的归一化在共轭下保持。因此 $g\mapsto p^{-1}gp$ 保测。 [紧对偶 Haar 测度的换框公式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean#l173-measurepreserving_haaru) · [Lean 源码 · 对两个形式及框架应用 Haar 测度换框公式](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=133#L132)

### L135 integral_comp_frameEquiv

用上一步的保测性作变量代换，沿框架同构拉回的函数在 $U(J)$ 上的积分等于原函数在对角形式的群上的积分。 [Lean 源码 · 保测嵌入的积分换元](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=137#L135)

### L142 isIdempotentKernel_psiInFrame

在足够大的间隙下，参数 $-\ell$ 的离散级数核是最小幂等核。共轭参数的恒等式将它写成 $\deg_\ell\psi_\ell$。将该核沿框架同构拉回，连续性和取逆的共轭关系由同构保持，可积性与卷积恒等式由保测换元保持，单位元处的值也相同。因此 $\deg_\ell\psi_{\rm fr}$ 满足幂等核的全部条件。 [引用引理 · 共轭参数的核公式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean#l21-conj_dskernel_neg) · [引用引理 · 对角形式上离散级数核的幂等性](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean#l64-hcparamhaslargegapisidempotentkernel_dskernel) · [Lean 源码 · 将核的所有条件沿框架同构搬运](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean&view=source&end=147#L139)
