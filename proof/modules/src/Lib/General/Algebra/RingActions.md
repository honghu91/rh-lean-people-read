# 完备化与局部化上的环作用

### L18 adicMap

因为 $f(I)\subseteq J$，对每个 $n$ 有 $f(I^n)\subseteq J^n$，故 $f$ 诱导 $R/I^n\to S/J^n$。先取完备化元素的第 $n$ 个分量，再用该商环映射。降到较低层与施以 $f$ 交换，因为两种复合在原环代表元上相同。由 `liftRingHom` 将这些相容层映射合成完备化上的环同态。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FRingActions.lean&view=source&end=20#L18)

### L22 evalₐ_adicMap

展开 `adicMap` 并应用 `liftRingHom` 的分量公式。取第 $n$ 层就是先取源元素第 $n$ 层，再施以 $f$ 诱导的第 $n$ 层商环映射。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FRingActions.lean&view=source&end=23#L22)

### L25 adicMap_algebraMap

由 `ext_evalₐ` 逐层比较。原环元素 $x$ 的第 $n$ 个分量是 $x\bmod I^n$。由 L22，其像为 $f(x)\bmod J^n$，也就是右边的第 $n$ 个分量。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FRingActions.lean&view=source#L25)

### L31 actionOfHoms

由 $f(1)=1$ 与 $f(ab)=f(a)\circ f(b)$，$f$ 给出到环自同态复合幺半群的同态，其中每个 $f(m)$ 是环自映射。用这些自映射求值定义 $m\cdot b=f(m)(b)$，环同态和幺半群同态的法则给出所需作用。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FRingActions.lean&view=source&end=32#L31)

### L34 smul_natCast'

每个作用算子是保单位的环自映射，因而固定 $1$ 的每个自然数倍。也可直接应用 `smul_algebraMap` 到自然数的标量像。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FRingActions.lean&view=source#L34)

### L38 extendAction

在每个 $i(a)$ 上验证 $f(1)(i(a))=i(a)$，以及 $f(m_1m_2)(i(a))=f(m_1)(f(m_2)(i(a)))$。两式由与 $R$ 上作用的相容性及其单位元、乘法法则得到。自映射由其在 $i(R)$ 上的值决定，因此上述两式成立于整个 $B$。用 L31 给出作用。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FRingActions.lean&view=source&end=39#L38)

### L43 locAction

每个 $m$ 对 $x$ 的像在 $R[1/x]$ 中可逆，故 `Away.lift` 把 $R$ 上的作用唯一延拓为局部化上的环自映射。它与 $R\to R[1/x]$ 相容，且 `ringHom_ext` 给出所需的唯一性。应用 L38。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FRingActions.lean&view=source&end=45#L43)

### L47 类型类实例 L47

设 $p$ 为素数。对每个 $m\in M$ 的作用自同态 $R\to R$ 应用 `WittVector.map`。Witt 向量映射保持恒等与复合，故满足 L31 的条件，在 $p$ 典型 Witt 向量环上给出作用。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FRingActions.lean&view=source&end=48#L47)

### L52 类型类实例 L52

当标量环和模均取 $R$ 时，标量乘法就是环乘法。$M$ 的作用算子保持乘法，因此满足 `SMulDistribClass` 的标量乘法相容律。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FRingActions.lean&view=source#L52)

### L54 smul_algebraMap_eq_algebraMap_smul

把 `SMulDistribClass` 的分配律用到 $a$ 和 $1\in R$，并用 $m\cdot1=1$。因 $a\cdot1$ 是 $a$ 的代数映射像，便得到所述交换式。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FRingActions.lean&view=source&end=55#L54)

### L57 smulDistribClass_of_tower

对 $a\in A,\ x\in R$，先把 $a\cdot x$ 写成 $a$ 在 $R$ 中的像与 $x$ 的乘积。标量塔把该像写成经 $B$ 的复合。按假设把 $m$ 穿过 $B\to R$，再用 L54 把它穿过 $A\to B$。因此作用于 $a\cdot x$ 的结果是 $(m\cdot a)\cdot(m\cdot x)$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FRingActions.lean&view=source&end=59#L57)

### L62 evalₐ_eq_zero

`pow_smul_top_eq_ker_eval` 把第 $n$ 层求值的核识别为主理想 $(\pi)$ 的 $n$ 次幂作用在整个完备化上的像。该像由 $\pi^n$ 生成，故求值为零等价于被 $\pi^n$ 整除。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FRingActions.lean&view=source&end=63#L62)

### L65 exists_approx

取 $y\in R$ 为 $x$ 的第 $n$ 层分量的任一代表元。$x-y$ 在第 $n$ 层为零，由 L62 被 $\pi^n$ 整除。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FRingActions.lean&view=source#L65)

### L69 pow_dvd_iff

对原环元素 $y$，它在完备化中被 $\pi^n$ 整除，当且仅当第 $n$ 层为零，见 L62。该分量是 $y\bmod(\pi)^n$，其为零当且仅当 $y\in(\pi^n)$，即原环中的整除条件。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FRingActions.lean&view=source&end=70#L69)

### L72 eq_zero_of_forall_pow_dvd

由 L62，给定的各阶整除使 $x$ 的每个分量都是零。用 `ext_evalₐ`，$x$ 等于完备化中的零。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FRingActions.lean&view=source#L72)

### L74 isAdicComplete

`isAdicComplete_self` 说明完备化对原理想在完备化中的延拓是完备的。此处原理想由 $\pi$ 生成，延拓就是由 $\pi$ 的像生成的理想。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FRingActions.lean&view=source&end=75#L74)

### L79 isSMulRegular_completion

设完备化中的 $\widehat x$ 满足 $n\widehat x=0$。对任意 $k$，取其第 $k+1$ 层的原模代表元 $x_{k+1}$。零等式给出 $n x_{k+1}=n^{k+1}y$，其中 $y\in X$。在 $X$ 中由乘 $n$ 的单射性消去 $n$，得 $x_{k+1}=n^k y$。因此 $\widehat x$ 的第 $k$ 层为零，且所有 $k$ 都如此，所以 $\widehat x=0$。源码通过 $n:X\simeq nX$ 及 `ofPowSMul_injective` 实现同一层级移位。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FRingActions.lean&view=source&end=83#L79)
