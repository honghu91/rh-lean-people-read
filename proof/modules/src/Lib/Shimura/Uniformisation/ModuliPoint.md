# 阿代尔挠类与 Shimura 模点的坐标

### L23 torsionClass_eq_iff

`torsionClass` 是模整数阿代尔向量子模的商映射。由 `eq_iff_sub_mem`，两类相等恰当且仅当差在子模中，也就是逐坐标属于 $\widehat{\mathcal O}_E$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FModuliPoint.lean&view=source&end=24#L23)

### L26 torsionClass_eq_zero

在 L23 中把第二个向量取为零。差就是原向量，因此零类判据为每一坐标都整。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FModuliPoint.lean&view=source&end=27#L26)

### L29 torsionClass_induction

每个类都有商映射下的代表向量。对类作商归纳，直接把题设关于全部代表的命题用于此向量。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FModuliPoint.lean&view=source&end=30#L29)

### L34 exists_nsmul_adelicTorsion_eq_zero

由 L29 取向量代表 $x$。用 `exists_forall_mul_mem_Ô` 取同一非零自然数 $m$，使有限多个坐标的 $mx_i$ 均为整阿代尔。商映射保持自然数倍，再用 L26 得到 $m$ 倍的类为零。 [有限多个阿代尔坐标可同时清除分母](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l99-exists_forall_mul_mem_%C3%B4) · [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FModuliPoint.lean&view=source&end=35#L34)

### L37 isOpen_preimage_torsionClass

商的核是有限个 $\widehat{\mathcal O}_E$ 的积，各因子由 `isOpen_Ô` 开，故核开。对应的商拓扑离散，或者等价地说各陪集都是开的，所以任意类集合的逆像开。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FModuliPoint.lean&view=source&end=38#L37)

### L40 torsionClass_mulVec_eq_zero

假设 $h$ 的各项整。零类条件由 L26 给出各 $x_i$ 都整。整阿代尔环在乘法和有限加法下封闭，因此各坐标 $(hx)_i=\sum_j h_{ij}x_j$ 都整。再用 L26，乘后的挠类仍为零。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FModuliPoint.lean&view=source&end=41#L40)

### L45 RealVectors

按 $n$ 个坐标及 $E$ 的无穷位分别记录复数，得到函数空间 $\prod_i\prod_{v\mid\infty}\mathbb C$，作为这里的实向量空间。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FModuliPoint.lean&view=source#L45)

### L49 ModuliPoint

模点记录有限阿代尔框架 $x$、复矩阵 $\ell$ 及 $\nu$ 个实向量 $P_i$，连同 $\ell$ 是反射及 $(x,\ell)$ 满足签名条件的证明。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FModuliPoint.lean&view=source&end=52#L49)

### L56 cmEmbedding

取 CM 型指定的各个复嵌入 $\Phi_v$ 的乘积环同态，送 $e\in E$ 到 $(\Phi_v(e))_v$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FModuliPoint.lean&view=source#L56)

### L60 realVecAction

把矩阵系数逐项经 CM 型嵌入，随后对各无穷位上的列向量作矩阵乘法。这给出在 $v$ 处为 $w_v\mapsto\Phi_v(\beta)w_v$ 的线性作用。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FModuliPoint.lean&view=source#L60)

### L65 toRealVectors

对 $E^n$ 的每个坐标施以 L56 的底加法同态。坐标分别保持加法，故这给出到 `RealVectors` 的加法映射。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FModuliPoint.lean&view=source#L65)

### L69 frameCoords

先逐坐标沿 $E\to\mathbb A_f(E)$ 嵌入，再左乘 $g^{-1}$。矩阵乘法在有限阿代尔上是线性的，限制标量并复合即得该 $E$ 线性坐标映射。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FModuliPoint.lean&view=source&end=70#L69)

### L74 frameTorsionClass

将 L69 限制成 $\mathcal O_E$ 线性，之后取 L23 的商，故 $y$ 的像是 $g^{-1}y$ 的挠类。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FModuliPoint.lean&view=source&end=75#L74)

### L80 classLattice

先沿 `frameTorsionClass` 拉回加法子群 $S$，得到所有 $g^{-1}y$ 的挠类落在 $S$ 的 $y\in E^n$。再沿 CM 嵌入及 $Q$ 的复合取其像。所得加法子群可视为 $\mathbb Z$ 子模。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FModuliPoint.lean&view=source&end=82#L80)

### L86 frameLattice

在 L80 中取 $S=0$ 和 $Q$ 为恒等。由 L26，挠类为零恰好是 $g^{-1}y$ 整。因此所得是 $E^n\cap g\widehat{\mathcal O}_E^n$ 经 CM 嵌入的加法子群。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FModuliPoint.lean&view=source#L86)

### L95 IsPeriodMap

在无穷位 $v_0$ 用 $i\ell$ 作用，在其余无穷位用 $i$ 作用。要求对任一向量，先作这个实线性变换再用 $Q$，等于先用 $Q$ 再在目标空间乘 $i$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FModuliPoint.lean&view=source#L95)

### L99 ModuliPoint.act

新框架取 $xg$，反射不变，第 $i$ 个向量变为 $\operatorname{cmEmbedding}(\alpha_i)P_i$。因 $g\in\operatorname{GU}^+$，它也是酉相似变换。用 `IsSignedFrame.mul` 取左边的有理矩阵为 $1$，得到新框架仍有同一签名。原来的反射性证明可以沿用。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FModuliPoint.lean&view=source&end=101#L99)

### L105 ModuliPoint.IsLevelIso

令 $z$ 为有理可逆矩阵。它给出从 $a$ 到 $b$ 的层同构，要求 $b.x^{-1}\iota(z)a.x\in K$，且在指定无穷位 $v_0$，$z$ 的像将 $a$ 的反射共轭到 $b$ 的反射。对每个标记点，$z$ 作用于 $a.P_i$ 后与 $b.P_i$ 之差必须落在由 $b.x$ 定义的格中。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FModuliPoint.lean&view=source&end=109#L105)
