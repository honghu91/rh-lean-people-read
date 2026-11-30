# 逐次逼近与单元素的幂整除

### L13 类型类实例 L13

若两个序列在 `shiftDiff` 下同像，令 $z$ 为两者之差，则 $z_j=\pi z_{j+1}$。对 $k$ 归纳可得 $z_j=\pi^k z_{j+k}$，所以对每个 $j$，$z_j$ 属于全部 $\pi^kN$。由 $\pi$ 进分离性其交为零，逐坐标即得两序列相等。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FSuccessiveApprox.lean&view=source&end=15#L13)

### L17 类型类实例 L17

给定序列 $y$。对每个 $j$ 和模 $\pi^kN$，取有限和 $\sum_{i<k}\pi^i y_{j+i}$。这些剩余类彼此相容，由 $\pi$ 进完备性给出 $N$ 中元素 $x_j$。相邻两个剩余类的差在每一级满足 $x_j-\pi x_{j+1}\equiv y_j$，因为除首项外相消，余下的边界项是 $\pi^k$ 的倍数。完备性包含分离性，故等式在 $N$ 中成立。这给出 `shiftDiff` 的一个原像。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FSuccessiveApprox.lean&view=source&end=21#L17)

### L26 mem_range_of_approx

对每个 $x$ 选 $n(x)$ 和 $y(x)$，使 $g(x)=f(n(x))+\pi'g(y(x))$。从起点 $x$ 迭代 $y$，得序列 $x_j=y^j(x)$。由 $N$ 上的满射性，选 $u_j$ 使 $u_j-\pi u_{j+1}=n(x_j)$。把此式应用 $f$，由其加法性及与标量的相容性，$f(u_j)-\pi'f(u_{j+1})=f(n(x_j))$。另一方面，$g(x_j)-\pi'g(x_{j+1})$ 也等于同一项。由 $M$ 上的单射性，两个序列 $f(u_j)$ 与 $g(x_j)$ 相等，取 $j=0$ 即得 $f(u_0)=g(x)$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FSuccessiveApprox.lean&view=source&end=31#L26)

### L33 exists_eq_pow_mul_of_not_forall_dvd

假设某次幂 $\pi^n$ 不整除 $x$。由 `FiniteMultiplicity.not_iff_forall` 这就是 $\pi$ 在 $x$ 中的重数有限。应用 `exists_eq_pow_mul_and_not_dvd`，将 $x$ 写为 $\pi^m c$，且 $c$ 不再被 $\pi$ 整除。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FSuccessiveApprox.lean&view=source&end=34#L33)
