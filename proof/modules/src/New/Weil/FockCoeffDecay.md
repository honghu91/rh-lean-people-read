# 齐次 Fock 向量的 Heisenberg 系数衰减

### L13 norm_realInner_realHeisOp_le

设 $v=v_P$ 由 $D=\#\iota>0$ 个变量的 $d$ 次齐次多项式给出，$A\ge d+D$ 且 $A>0$。给定 $n\ge0$、酉群元 $\sigma$ 和非零位移 $y$，要证

$$
|\langle v,\rho(y)\omega(\sigma)v\rangle|
\le \|\sigma\|^{D+2n}\bigl(4(A+n)\bigr)^n
 \|y\|^{-2n}\|v\|_2^2 .
$$

此处 $\|\sigma\|$ 是欧氏空间的算子范数。用 Weil 作用的积分模型，系数的绝对值至多 $\|\sigma\|^D\int |v(x)v(\sigma x+y)|\,dx$。其中乘子范数给 $\|\sigma\|^D$，Heisenberg 的相位范数为 $1$，而 $\sigma$ 的线性作用和位移都保测度。 [Lean 源码 · 积分模型与乘子界](/?file=src%2FNew%2FWeil%2FFockCoeffDecay.lean&view=source&end=26#L17) · [线性作用保持 Haar 测度](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockAction.lean#l25-unitary_smul_eq_mulvec "从这组定义或引理的第一条中文小节开始")

令 $c=\sqrt{1+n/A}$，$z=\sigma x+y$，$Q=\|x\|^2+\|z\|^2$。多项式齐次且真空是高斯，故

$$
|v(x)v(z)|
=c^{2d}|v(c^{-1}x)v(c^{-1}z)|
\exp\left(-\frac{nQ}{2(A+n)}\right).
$$

用 $2ab\le a^2+b^2$ 代换两个缩放后取值的乘积，再用 $(1+n/A)^{d+D}\le e^n$ 及 $e^{u-1}\ge u$，其中 $u=Q/[2(A+n)]$。所得逐点上界为

$$
\frac{|v(c^{-1}x)|^2+|v(c^{-1}z)|^2}{2c^{2D}}
\left(\frac{2(A+n)}{Q}\right)^n .
$$

[Lean 源码 · 齐次性、高斯缩放和指数不等式](/?file=src%2FNew%2FWeil%2FFockCoeffDecay.lean&view=source&end=33#L27)

由于 $\|\sigma\|\ge1$，三角不等式给 $\|y\|^2\le2\|\sigma\|^2Q$。这样最后的括号可用 $\bigl(4(A+n)\|\sigma\|^2/\|y\|^2\bigr)^n$ 统一控制。又因为测度保持和复维数 $D$ 的缩放，分子中两个平方的积分各为 $c^{2D}\|v\|_2^2$。约去这个因子并乘回 $\|\sigma\|^D$，得到目标界。 [Lean 源码 · 三角不等式给位移衰减](/?file=src%2FNew%2FWeil%2FFockCoeffDecay.lean&view=source&end=35#L34) · [Lean 源码 · 换元抵消尺度](/?file=src%2FNew%2FWeil%2FFockCoeffDecay.lean&view=source&end=26#L23)

[Lean 源码](/?file=src%2FNew%2FWeil%2FFockCoeffDecay.lean&view=source&end=35#L13)
