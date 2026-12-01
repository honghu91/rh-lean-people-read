# 扭曲迹恒等式、傅里叶衰减与矩阵光滑性

### L16 trace_restrict_ne_zero

由 genEigenspace_restrict，$b|_p-cI$ 将 $p$ 的每个向量在某次幂下杀掉。因 $p$ 有限维，由 isNilpotent_iff_of_finite 得它幂零，故迹为零。于是 $\operatorname{tr}(b|_p)=c\dim_{\mathbb C}p$，由 $c\ne0$ 且 $p\ne0$ 得非零。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FSmoothMatrices.lean&view=source&end=19#L16)

### L24 exists_eigenvector_of_trace_identity

记 $U=\bigcap_a E_{\theta_a}(A(k(a)))$，其中 $E$ 为广义特征空间，计算在 $p$ 上。由限制与广义特征空间相容，$U$ 同构于题设在原空间中与 $p$ 相交所得子空间，故 $A(b)$ 在 $U$ 的迹非零。任何与所有 $A$ 交换的算子都保持 $U$。

取算子对的线性子空间 $S$，要求 $(x,y)$ 各自与两边的族交换，且对 $t\in Q$ 中右分量与所有 $A'$ 交换的对满足
\[
 \operatorname{tr}(yt_2s)=c\operatorname{tr}(xt_1).
\]
单位对属于 $S$。在 $S$ 上取两类左乘算子，分别由 $(A(k(a)),A'(j(a)))$ 及 $(0,A'(a)-A'(b'))$ 给出，第二类只取 $sA'(a)=A'(b')s$ 的指标对。第一类保持 $S$，因为可将左乘因子移入 $t$，而 $Q$ 对它封闭。第二类的右迹差为零，因为迹可循环、相关因子互相交换且满足扭曲关系。两类左乘算子彼此交换。泛函 $(x,y)\mapsto\operatorname{tr}((xA(b))|_U)$ 在单位对取非零值，故其核是 $S$ 的真子空间。

用交换算子族的共同广义特征分解，取广义特征值组 $\lambda$，使相应联合广义特征空间有元素 $(x,y)$ 在该核之外。若某个第一类特征值 $\lambda_a\ne\theta_a$，则 $xA(b)U$ 同时落在 $A(k(a))$ 的 $\lambda_a$ 和 $\theta_a$ 广义特征空间内，故为零，与限制迹非零矛盾。对第二类算子，左分量为零，而 $\lambda$ 的广义特征方程在左分量上有非零解，因此第二类特征值为零。第一分量的广义特征方程还给出 $x$ 的全像含于 $U$，故 $\operatorname{tr}(xA(b))$ 等于其在 $U$ 上的限制迹。将 $t=(A(b),A'(i))$ 代入迹等式，由 $c\ne0$ 得 $yA'(i)\ne0$。 [交换算子族的共同广义特征分解](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean#l97-exists_eigenvector_of_commute)

其像对所有 $A'(a)$ 稳定。再用 exists_eigenvector_of_commute，在其中取非零共同特征向量 $v=yA'(i)v_0=A'(i)yv_0$，特征值记 $\Theta_a$。因为 $v$ 也在 $y$ 的像内，第一类右分量的广义特征方程迫使 $\Theta_{j(a)}=\theta_a$。第二类右分量对 $v$ 的特征值是 $\Theta_a-\Theta_{b'}$，其广义特征方程给出该差为零。两次都使用不同广义特征空间的交为零。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FSmoothMatrices.lean&view=source&end=62#L24)

### L68 IsSampleTotal

要求存在有限支撑的权 $w$，使 $a=\sum_xw_xF(x)$，并且对每个 $y$，只要所有能经某个 $M(x,y)$ 中的元素到达 $y$ 的 $x$ 都满足 $F(x)\ne0$，便有 $\sum_x w_x\,\#M(x,y)=c$。这里基数取集合的 ncard。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FSmoothMatrices.lean&view=source&end=69#L68)

### L74 IsSampleTotal.mul_eq_of_double_count

设两边的有限支撑样本权为 $w_x,u_y$。对 $F'(y)\ne0$，选假设给出的 $z$ 与双射。若 $M(x,z)$ 非空，则双射给出从 $y$ 到 $m(x)$ 的元素且 $x\in S$，从而 $F(x)=F'(y)\ne0$。可用第一组权的总量条件，并将 $M(x,z)$ 的基数改为 $\#\{g\in N(y,m(x)):x\in S\}$。因此 $bc$ 可写为对 $x,y$ 的双重和，项为 $w_xu_yF'(y)$ 乘这一基数，$F'(y)=0$ 的项也可纳入。

若 $x\notin S$，此项基数为零且 $F(x)=0$。若 $x\in S$ 且 $N(y,m(x))$ 非空，由假设 $F'(y)=F(x)$，可在和中换成 $F(x)$。对 $F(x)\ne0$ 的 $x$，所有向 $m(x)$ 的有向移动都满足这一条件，可用第二组权的总量条件将对 $y$ 的加权基数和变成 $d$。交换有限求和顺序即得 $da$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FSmoothMatrices.lean&view=source&end=84#L74)

### L89 mem_rename_range_mul

由 rename_eq_aeval 与 aeval_range，两个重命名映射的像分别是由 $p$ 和 $q$ 像中的变量生成的子代数。Algebra.adjoin_union_coe_submodule 将两子代数的底子模乘积识别为由变量并集生成的子代数。覆盖假设使并集含所有变量，因此该子代数是全多项式代数。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FSmoothMatrices.lean&view=source&end=92#L89)

### L99 exists_pow_mul_norm_fourier_le

在 $a\ne0$、参数 $(s,a)$ 属于单位球且指数因子在 $K$ 上的模不超过 $D$ 时，对所要求的衰减次数 $M$ 归纳，同时允许更换参数空间。$M=0$ 时，$c$ 在紧集 $\overline B_T(0,1)\times K$ 上有范数上界 $B$。傅里叶核的模为一，且被积函数在 $K$ 外为零，故积分的范数至多 $B\,\operatorname{vol}(K)D$。

归纳步取 $v=\|b\|^{-1}b$，在 $b=0$ 时该定义给零。将振幅替为
\[
 c'((s,v,a),x)=a\bigl(ic(s,x)+\partial_v c(s,x)\bigr)+c(s,x)\partial_v q(s,x).
\]
它关于扩大的参数空间光滑。$K$ 外每点有 $c$ 恒为零的邻域，故 $c'$ 也在 $K$ 外为零。因 $\|v\|\le1$，参数 $(s,v,a)$ 仍在单位球内。设 $F=c(s,\cdot)e^{q(s,\cdot)/a}$，其光滑紧支撑使它为 Schwartz 函数。由乘积和链式法则，$c'e^{q/a}=a(iF+\partial_v F)$。用 fourier_lineDerivOp_eq，其在 $b$ 的傅里叶变换为
\[
 a\bigl(i+2\pi i\langle b,v\rangle_{\mathbb R}\bigr)\widehat F(b).
\]
由于 $\langle b,v\rangle_{\mathbb R}=\|b\|$，第二因子范数至少 $1+\|b\|$。因此要估计的 $M+1$ 次式由 $c'$ 的 $M$ 次式控制，应用归纳假设即可。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FSmoothMatrices.lean&view=source&end=124#L99)

### L131 exists_contDiff_eventuallyEq

由解析性，$f$ 在 $x$ 的某个邻域内处处光滑。由 SmoothBumpFunction.nhds_basis_tsupport 取在 $x$ 附近等于一、拓扑支撑包含于该邻域的光滑截断函数 $b$。取 $g=bf$。在支撑内它是光滑函数之积，在支撑外局部恒零，故全局光滑，并在 $x$ 附近等于 $f$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FSmoothMatrices.lean&view=source&end=135#L131)

### L137 contDiff_star

复共轭由连续实线性映射 starL' 表示。连续线性映射在任意阶光滑。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FSmoothMatrices.lean&view=source#L137)

### L139 contDiff_matrix_mul

矩阵乘积的 $(i,j)$ 项是有限和 $\sum_k p_{ik}q_{kj}$。各坐标投影连续线性，复数乘法光滑，所以每项是光滑函数之和。逐项得矩阵值映射光滑。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FSmoothMatrices.lean&view=source&end=140#L139)

### L142 contDiff_conjTranspose

共轭转置的 $(i,j)$ 项为原矩阵的 $(j,i)$ 项的复共轭。由坐标投影和 contDiff_star 的复合光滑，再用坐标判据 contDiff_pi'。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FSmoothMatrices.lean&view=source&end=143#L142)

### L145 contDiff_matrix_exp

在矩阵的算子范数下，范数代数指数由 exp_analytic 在每一点解析，故任意阶光滑。有限维矩阵空间的逐项范数与算子范数间有恒等连续线性等价，用 comp_contDiff_iff 沿此等价传递光滑性。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FSmoothMatrices.lean&view=source&end=147#L145)
