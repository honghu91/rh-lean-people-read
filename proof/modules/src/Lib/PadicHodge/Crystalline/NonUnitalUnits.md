# 陪集求和、半线性下降与单位群

### L14 sum_out_mul

$G$ 的元素 $a$ 通过左乘置换右 $H$-陪集。$a q_{\mathrm{out}}$ 与置换后陪集的选定代表相差一次右 $H$ 乘法，所以 $f$ 在两者上相等。沿该置换重编号有限和即得。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FNonUnitalUnits.lean&view=source&end=17#L14)

### L22 mem_span_fixed

令 $\Gamma_U=j^{-1}(U)$，其在 $\Gamma$ 中指数有限。记 $A^U$ 为 $U$ 的不动子域。对 $a\in A^U$，$ay$ 受 $\Gamma_U$ 固定，因为作用半线性且 $y$ 受固定。因此
$$
v(a)=\sum_{q\in\Gamma/\Gamma_U}\tau(q_{\mathrm{out}})(ay)
=\sum_q (j(q_{\mathrm{out}})\cdot a)\,\tau(q_{\mathrm{out}})y
$$
受 $\Gamma$ 固定，第一式用 L14 左平移即可验证。各系数函数 $a\mapsto j(q_{\mathrm{out}})\cdot a$ 是彼此不同的乘法同态。如果两个相同，$j(r_{\mathrm{out}})^{-1}j(q_{\mathrm{out}})$ 逐点固定 $A^U$，由假设属于 $U$，于是 $q=r$。由乘法同态的线性独立性，这些系数函数在各 $a$ 上的取值向量张成 $A^{\Gamma/\Gamma_U}$。选出单位陪集坐标向量的一个线性组合，将同样的线性组合用于 $v(a)$，得到 $\tau(1)y=y$，故在固定向量的 $A$-张成中。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FNonUnitalUnits.lean&view=source&end=34#L22)

### L38 unitsMapNonUnital

先定义幺半群映射 $x\mapsto1+f(x-1)$。它把 $1$ 送到 $1$。用 $xy-1=(x-1)+(y-1)+(x-1)(y-1)$ 及 $f$ 的加法乘法性，得到乘积的像等于像的乘积，这个展开在非交换环中也成立。于是它把可逆元送到可逆元，限制后得到单位群同态。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FNonUnitalUnits.lean&view=source&end=39#L38)

### L42 exists_GL_col_mem_of_span

由张成假设，`Module.Basis.ofSpan` 从 $s$ 中选一个基。将其指标沿标准坐标基重编号为 $n$，并以这些基向量作列。列线性无关，所以方阵由 `Matrix.linearIndependent_col_iff_isUnit` 可逆，而每一列都在 $s$ 中。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FNonUnitalUnits.lean&view=source&end=45#L42)
