# 陪集求和、半线性下降与单位群

### L14 sum_out_mul

设 $G/H$ 有限，$f$ 在右乘 $H$ 时不变。$G$ 的任一元素 $a$ 通过左乘置换左陪集。$a q_{\mathrm{out}}$ 与置换后陪集的选定代表相差一个右乘的 $H$ 元素，所以 $f$ 在两者上相等。沿该置换重编号有限和即得。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FNonUnitalUnits.lean&view=source&end=17#L14)

### L22 mem_span_fixed

令 $G$ 以域自同构作用在域 $A$ 上，$\Gamma$ 通过 $j:\Gamma\to G$ 在 $A$ 向量空间上半线性作用，记此作用为 $\tau$。取有限指数子群 $U\le G$，并假设逐点固定 $A^U$ 的元素均在 $U$ 中。令 $\Gamma_U=j^{-1}(U)$。映射 $j$ 诱导 $\Gamma/\Gamma_U\hookrightarrow G/U$，所以 $\Gamma_U$ 的指数有限。设 $y$ 受 $\Gamma_U$ 固定。对 $a\in A^U$，由半线性知 $ay$ 也受 $\Gamma_U$ 固定。于是
$$
v(a)=\sum_{q\in\Gamma/\Gamma_U}\tau(q_{\mathrm{out}})(ay)
=\sum_q (j(q_{\mathrm{out}})\cdot a)\,\tau(q_{\mathrm{out}})y
$$
受 $\Gamma$ 固定，因为 L14 应用于函数 $g\mapsto\tau(g)(ay)$。各系数函数 $a\mapsto j(q_{\mathrm{out}})\cdot a$ 是彼此不同的乘法同态。若两个函数相等，$j(r_{\mathrm{out}})^{-1}j(q_{\mathrm{out}})$ 逐点固定 $A^U$，由假设属于 $U$，于是 $q=r$。这些乘法同态在 $A$ 上线性独立。若它们的取值向量未张成坐标空间 $A^{\Gamma/\Gamma_U}$，就有非零线性泛函消去所有取值向量，给出矛盾的线性关系。因此单位陪集的坐标向量是取值向量的线性组合。将同样的组合用于 $v(a)$，只留下单位陪集代表对 $y$ 的作用，即 $y$，故 $y$ 在固定向量的 $A$-张成中。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FNonUnitalUnits.lean&view=source&end=34#L22)

### L38 unitsMapNonUnital

先定义幺半群映射 $x\mapsto1+f(x-1)$。它把 $1$ 送到 $1$。用 $xy-1=(x-1)+(y-1)+(x-1)(y-1)$ 及 $f$ 的加法乘法性，得到乘积的像等于像的乘积，这个展开在非交换环中也成立。于是它把可逆元送到可逆元，限制后得到单位群同态。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FNonUnitalUnits.lean&view=source&end=39#L38)

### L42 exists_GL_col_mem_of_span

由张成假设，`Module.Basis.ofSpan` 从 $s$ 中选一个基。将其指标沿标准坐标基重编号为 $n$，并以这些基向量作列。列线性无关，所以方阵由 `Matrix.linearIndependent_col_iff_isUnit` 可逆，而每一列都在 $s$ 中。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FNonUnitalUnits.lean&view=source&end=45#L42)
