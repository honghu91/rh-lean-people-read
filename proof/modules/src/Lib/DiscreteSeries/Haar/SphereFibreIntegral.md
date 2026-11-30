# 积掉 Cayley 坐标的一行一列

固定剩余方块后，对一行一列的自由坐标积分。Schur 补将该积分化为一个实变量与一个复向量的积分，得到恰好一个单位复球面的面积因子。 [数学证明 · 一行一列的坐标分解](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FHaarColumnChart.lean#l27-skewofreal_skewcolumnequiv)

最后计算的两个标量积分都来自 Gaussian 归一化的倒数幂公式。 [数学证明 · 用 Gamma 积分计算倒数幂积分](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean#l75-lintegral_inv_add_rpow)

### L13 lintegral_cayleyDensity_skewColumnEquiv

设 $N\ge1$，固定剩余实坐标块 $\eta$。对行列坐标 $(t,w)\in\mathbb R\times\mathbb C^{N-1}$，写 $B=I-S(\eta)/2$。用上面的分块形式，

$$
D=I-S/2=
\begin{pmatrix}
1-it/2&w^*/2\\
-w/2&B
\end{pmatrix}.
$$

$B$ 的 Hermitian 部分为 $I$，故可逆。取 Schur 补，有

$$
\det D=\det B\left(1-\frac{it}{2}+\frac14w^*B^{-1}w\right).
$$

因 $B+B^*=2I$，

$$
\frac{B^{-1}+B^{-*}}{2}= B^{-*}B^{-1}.
$$

因此括号的实部是 $1+\|B^{-1}w/2\|^2$。 [Lean 源码 · 用分块行列式化为一列的标量因子](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FSphereFibreIntegral.lean&view=source&end=33#L26)

令 $z=B^{-1}w/2$，并令 $s=t/2-\Im(w^*B^{-1}w)/4$。固定 $w$ 后 $dt=2\,ds$，复向量换元给出 $dw=2^{2(N-1)}|\det B|^2\,dz$。所以密度 $|\det D|^{-2N}$ 的行列积分变成

$$
|\det B|^{-2(N-1)}\,2^{2N-1}
\int_{\mathbb C^{N-1}}\int_{\mathbb R}
\bigl((1+\|z\|^2)^2+s^2\bigr)^{-N}\,ds\,dz .
$$

所有被积函数非负，可按这一顺序作换元和 Tonelli 展开。 [Lean 源码 · 先在线性复坐标换元，再积实轴上的幂](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FSphereFibreIntegral.lean&view=source&end=25#L16)

对固定 $z$，用 $s=(1+\|z\|^2)v$。实轴积分为

$$
(1+\|z\|^2)^{1-2N}\frac{\sqrt\pi\,\Gamma(N-\tfrac12)}{\Gamma(N)}.
$$

复向量上的径向 Beta 积分为

$$
\int_{\mathbb C^{N-1}}(1+\|z\|^2)^{1-2N}\,dz
=\pi^{N-1}\frac{\Gamma(N)}{\Gamma(2N-1)} .
$$

当 $N=1$，复向量空间为零维，第二式的两边均为一。由 Gamma 倍增公式，乘上 $2^{2N-1}$ 后，两个积分的乘积化为 $2\pi^N/\Gamma(N)=2\pi^N/(N-1)!$。因此纤维积分是这个球面面积乘 $|\det B|^{-2(N-1)}$，后者正是低一阶的 Cayley 密度。按定理同除以球面面积与给定 $a>0$，得到所要求的归一化等式。 [Lean 源码 · 以径向积分和 Gamma 倍增公式化简常数](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FSphereFibreIntegral.lean&view=source&end=35#L20)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FSphereFibreIntegral.lean&view=source&end=35#L13)
