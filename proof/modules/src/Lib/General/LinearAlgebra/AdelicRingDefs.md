# 矩阵广义逆、整格和酉水平

### L18 exists_generalized_inverse

将 $f$ 的陪域限制到像空间 $\operatorname{im}f$ 后得到满射。由 `exists_rightInverse_of_surjective` 取线性右逆 $g:\operatorname{im}f\to M$，再用 `exists_extend` 将 $g$ 延为 $s:N\to M$。对每个 $x$，$s(fx)=g(fx)$，右逆等式便给 $f(s(fx))=fx$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source&end=21#L18)

### L24 Filling.exists_mul_eq_of_col_mem_range

对 $y$ 的每一列 $b$，从该列属于 $\operatorname{im}x$ 选取 $s_b$ 使 $xs_b=y_b$。以这些 $s_b$ 为列组成 $s$，用 `Matrix.ext_col` 逐列得到 $xs=y$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source&end=25#L24)

### L29 exists_mul_add_mul_eq

取 $x$ 的线性映射的广义逆，以 $b$ 为其矩阵，则 $xbx=x$。因为 $x(1-bx)=0$，矩阵 $1-bx$ 的各列在 $\ker x$ 中。由假设，它们均在 $\operatorname{im}y$ 中。逐列取原像得到 $e$ 满足 $ye=1-bx$，故 $ye+bx=1$。 [线性映射的广义逆](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean#l18-exists_generalized_inverse) · [逐列选取原像](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean#l24-fillingexists_mul_eq_of_col_mem_range) · [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source&end=32#L29)

### L37 exists_mulVec_eq_of_annihilator

令 $U_s,U_{s'}$ 为分别支撑在 $s,s'$ 上的坐标子空间。考虑 $W=P'U_{s'}+(-P)U_s$。由 `exists_le_ker_of_notMem`，若 $PX-P'Y\notin W$，就有消去 $W$ 但不消去 $PX-P'Y$ 的线性泛函。有限坐标上的每个泛函都由一个行向量的点积给出（`dotProductEquiv`）。消去 $W$ 等价于分别消去 $P$ 在 $s$ 中的列和 $P'$ 在 $s'$ 中的列，故假设迫使它消去 $PX-P'Y$，矛盾。因此可写 $PX-P'Y=P'u-Pv$，其中 $u\in U_{s'}$、$v\in U_s$。取 $x=X+v$、$y=Y+u$。代入得 $Px=P'y$，相应支撑之外的坐标因修正向量为零而保持原值。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source&end=43#L37)

### L49 intVectors

取 $A^n$ 中坐标全属于 $R'$ 的向量。零向量在其中，逐坐标相加后仍在其中，且 $R'$ 的标量乘法逐坐标由其子环乘法给出，故该集合构成 $R'$ 子模。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source&end=50#L49)

### L53 IsIntMatrix

矩阵关于 $R$ 整，指每个矩阵元都属于 $R$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source#L53)

### L56 submoduleIndex

取两个子模的底层加法子群，用相对指数定义 $[M':M'\cap M]$。按 `relIndex` 的约定，指数无限时取 $0$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source&end=57#L56)

### L61 IsIntMatrix.add

矩阵和的 $(i,j)$ 项是两个原矩阵元之和。用 $R$ 对加法封闭逐项得结论。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source#L61)

### L63 IsIntMatrix.sub

矩阵差的 $(i,j)$ 项是两个原矩阵元之差。用 $R$ 对减法封闭。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source#L63)

### L65 IsIntMatrix.smul

标量乘法的 $(i,j)$ 项是 $aM_{ij}$，两个因子都在 $R$，故各项都在 $R$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source#L65)

### L67 IsIntMatrix.isInt_transpose

转置的 $(i,j)$ 项是原矩阵的 $(j,i)$ 项，仍在 $R$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source#L67)

### L69 IsIntMatrix.one

单位矩阵的对角项为 $1$，其他项为 $0$，两者都在 $R$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source#L69)

### L71 Filling.mem_span_unit_iff

若 $x=rg$ 且 $r\in R$，则 $g^{-1}x=r$。反过来，取 $r=g^{-1}x\in R$ 即有 $x=rg$。这正是单生成子模 $R\cdot g$ 的成员条件。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source#L71)

### L73 IsIntMatrix.mulVec

矩阵向量积的第 $i$ 项是 $\sum_j M_{ij}v_j$。逐项乘积属于 $R$，有限和也属于 $R$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source&end=74#L73)

### L76 IsIntMatrix.mul

矩阵积的 $(i,j)$ 项是 $\sum_a M_{ia}N_{aj}$。每项是 $R$ 中两个元素的积，有限和仍在 $R$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source&end=77#L76)

### L80 IsStarStable

该类要求子环在对合下封闭，即 $a\in R$ 蕴含 $\operatorname{star}(a)\in R$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source#L80)

### L86 IsAdelic

在对子环的对合稳定性之外，要求 $R$ 在 $A$ 中既开又紧，以及 $R\subseteq A$ 满足 `IsValuationPair`。另外要有 $i,\tau\in R$ 满足 $(-i)i=1$、$\bar i=-i$、$\tau+\bar\tau=1$，并有 $c\in R$ 满足 $\bar c c=-1$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source&end=90#L86)

### L94 denomIndex

将 $R'$ 的加法子群沿左乘 $a$ 拉回，再取这个拉回在 $R'$ 中的相对指数，得到 $[R':\{r\in R':ar\in R'\}]$，无限时按相对指数约定取 $0$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source#L94)

### L97 colLattice

在限制标量后的矩阵线性映射下取整坐标子模的像，即取各列的 $R'$ 线性组合。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source#L97)

### L100 preimageLattice

在同一个限制标量的线性映射下取整坐标子模的原像，即取所有满足 $Mv\in (R')^m$ 的 $v\in A^n$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source#L100)

### L104 unitaryLevel

将关于 $R'\cdot g$ 的同余子群限制到 $U(J)$。其中的元素 $k$ 必须属于 $\mathrm{GL}_n(R')$，而 L71 逐项说明 $k-1$ 在 $R'\cdot g$ 中的同余条件等价于 $g^{-1}(k-1)$ 的全部矩阵元属于 $R'$。 [同余子群的定义](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean#l168-congruencegl) · [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source&end=106#L104)

### L109 IsUnimodular

要求 $T^\dagger=T$，且存在 $\mathrm{GL}_n(R')$ 的元素，其在 $A$ 上的底层矩阵为 $T$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source#L109)

### L112 IsHermUnit

此类给出两个证据，即 $J^\dagger=J$ 和 $J$ 在矩阵环中可逆。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean&view=source#L112)
