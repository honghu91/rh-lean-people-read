# 绝对整闭环与进完备性的基本引理

### L12 frobPow

在 $B$ 中 $p=0$ 且 $p$ 素。映射 $x\mapsto x^{p^f}$ 保持 $1$ 和乘法。`add_pow_prime_pow_eq` 给出 $(x+y)^{p^f}=x^{p^f}+y^{p^f}$，且零映到零，故它是环自同态。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source&end=13#L12)

### L17 IsAIC

`IsAIC A` 要求任意首一多项式 $P\in A[X]$ 若自然次数正，就有 $x\in A$ 满足 $P(x)=0$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source#L17)

### L21 类型类实例 L21

代数闭域中，正次数多项式的求值函数满射，见 `IsAlgClosed.eval_surjective`。取其在 $0$ 的原像就得到所需的根。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source#L21)

### L25 IsAIC.isAlgClosed

对域 $K$，`IsAlgClosed.of_exists_root` 允许用首一不可约多项式有根来验证代数闭性。此类多项式有正次数，故 `IsAIC` 给出根。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source#L25)

### L27 IsAIC.exists_eval₂_eq_zero

若 $A$ 是零环，任何求值都为零。其余情形中，首一保证沿 $f$ 映系数后自然次数保持，且像仍首一。对 $P.\mathrm{map}(f)$ 用 `IsAIC` 取根，借助 `eval_map` 把等式写成 $P.\mathrm{eval}_2(f,x)=0$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source&end=28#L27)

### L30 IsAIC.of_isIntegrallyClosedIn

给定 $B$ 上首一正次数多项式，用 `exists_eval₂_eq_zero` 在 $A$ 中求出根。该元素满足由首一多项式给出的整性关系，故由 $B$ 在 $A$ 中整闭，它来自 $B$ 中某元素。代回并利用 $B\to A$ 的单射性，所得元素在 $B$ 中就是原多项式的根。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source&end=32#L30)

### L34 IsAIC.exists_root_of_coeffs_subset_range

由系数都在 $f$ 的像中及 `lifts_and_natDegree_eq_and_monic`，把 $P$ 提升为 $A$ 上同次首一多项式。用 `IsAIC` 取其根，再把根沿 $f$ 映射，由 `IsRoot.map` 得到 $P$ 的根。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source&end=36#L34)

### L38 IsAIC.exists_pow_eq

零环情形任取元素。其他情形，$n\ne0$ 使 $X^n-a$ 为正次数首一多项式。对它取根得到 $x^n=a$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source&end=39#L38)

### L43 IsAIC.exists_pow_sub_mul_eq

设 $A$ 非零且绝对整闭，$n>1$。$cX+b$ 的次数严格小于 $X^n$。因此 $X^n-cX-b$ 是 $n$ 次首一多项式。取根并移项，得到 $x^n-cx=b$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source&end=45#L43)

### L47 IsAIC.of_surjective

对于 $B$ 上首一正次数多项式，满射性使全部系数都落在 $f$ 的像内，由 `exists_root_of_coeffs_subset_range` 取根。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source&end=48#L47)

### L52 IsAIC.of_isLocalization

设 $P$ 是局部化 $B$ 上的首一正次数多项式。用 `scaleRoots_commonDenom_mem_lifts` 选择一个来自 $S$ 的公共分母 $s$，使根按其像缩放后的多项式的系数落在 $A$ 的像内。缩放保持首一性和次数，故由 `exists_root_of_coeffs_subset_range` 得一个根 $y$。$s$ 在 $B$ 中可逆，写 $y=sx$。缩放多项式在 $sx$ 的值为 $s^{\deg P}P(x)$，消去单位因子得到 $P(x)=0$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source&end=56#L52)

### L62 IsAIC.exists_root_map_eq

对首一多项式 $P$ 的次数归纳。因 $B$ 为非零整环，$A$ 非零，次数零的首一多项式是 $1$，其像无根。正次数时，先由 `IsAIC` 取根 $a\in A$，分解 $P=(X-a)Q$，其中 $Q$ 首一且次数较小。若 $x$ 是像多项式在 $B$ 中的根，则 $(x-f(a))Q.\mathrm{eval}_2(f,x)=0$。由整环性质，或 $x=f(a)$ 并已得到见证，或 $x$ 是 $Q$ 的像的根。后一情形用归纳假设将 $x$ 写作 $f(a')$，其中 $Q(a')=0$，于是 $P(a')=0$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source&end=65#L62)

### L69 IsAIC.mem_range_of_isIntegralElem

元素 $x$ 整于 $A$ 意味着它在 $B$ 中满足某个来自 $A$ 的首一多项式。应用 `exists_root_map_eq`，得到 $x$ 等于 $A$ 中一个根的像。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source&end=70#L69)

### L75 ThePrime

`ThePrime p` 将 $p$ 为素数的 `Fact` 作为可在上下文中推断的结构，且以 $p$ 为输出参数。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source#L75)

### L79 PadicField

`PadicField F p` 给赋范域 $F$ 赋予与范数相容的 $\mathbb Q_p$ 代数结构，其中 $p$ 已固定为素数。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source#L79)

### L82 PadicIso

`PadicIso ℓ` 指定环同构 $\iota_\ell:\mathbb C\simeq\overline{\mathbb Q}_\ell$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source#L82)

### L87 PadicPlace

`PadicPlace p` 指定环同态 $\iota_p:\mathbb C\to\mathbb C_p$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source#L87)

### L94 类型类实例 L94

$\mathbb C_p$ 具有来自 $\mathbb Q_p$ 的标准赋范代数结构，将该结构作为 `PadicField` 的父结构。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source#L94)

### L96 类型类实例 L96

$\overline{\mathbb Q}_p$ 具有把 $\mathbb Q_p$ 的范数延伸到代数闭包的标准赋范代数结构，因而满足 `PadicField`。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source#L96)

### L98 norm_p_eq_inv

由 `norm_algebraMap'`，自然数 $p$ 在 $F$ 中的范数等于其在 $\mathbb Q_p$ 中的范数，再用 `norm_p` 得 $p^{-1}$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source#L98)

### L100 norm_p_lt_one

由 `norm_p_eq_inv`，所求范数是 $p^{-1}$，且 $p$ 素蕴含 $p>1$，故该值小于 $1$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source#L100)

### L102 Nat.Coprime.norm_natCast_eq_one

将 $n$ 在 $F$ 中的范数用 `norm_algebraMap'` 化为 $\mathbb Q_p$ 中的范数。$p$ 与 $n$ 互素，由 `norm_natCast_eq_one_iff` 得该范数为 $1$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source&end=103#L102)

### L107 pow_dvd_of_map

假设 $T(\pi a)=\varpi T(a)$ 对每个 $a$ 成立，$\varpi$ 是非零因子，且 $\varpi\mid T(a)$ 蕴含 $\pi\mid a$。对 $n$ 归纳。$n=0$ 时 $1\mid x$。若 $\varpi^{n+1}\mid T(x)$，则 $\varpi\mid T(x)$，所以可写 $x=\pi y$，从而 $T(x)=\varpi T(y)$。因 $\varpi$ 是非零因子，可从整除等式消去它，得 $\varpi^n\mid T(y)$。归纳假设给出 $\pi^n\mid y$，于是 $\pi^{n+1}\mid x$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source&end=110#L107)

### L112 smodEq_span_pow_iff_dvd

模子模同余等价于 $x-y$ 属于该子模。$(\pi)^n$ 作用在全空间上就是理想 $(\pi)^n=(\pi^n)$，故成员关系正是 $\pi^n\mid x-y$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source&end=113#L112)

### L115 eq_of_forall_pow_dvd_sub

由 `smodEq_span_pow_iff_dvd`，$x,y$ 模 $(\pi)^n$ 在所有 $n$ 上同余。$(\pi)$ 进 Hausdorff 性的 `IsHausdorff.eq_iff_smodEq` 给出 $x=y$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source&end=116#L115)

### L118 isUnit_of_dvd_sub

由完备性，$(\pi)$ 在 Jacobson 根中。因 $\pi\mid x-y$，$x-y$ 属于该根。取单位 $y$ 的逆，可知 $1+(x-y)y^{-1}$ 为单位。它等于 $xy^{-1}$，再乘单位 $y$ 得 $x$ 是单位。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source&end=119#L118)

### L122 isAdicComplete_over_base

$S$ 上的理想 $(p)$ 沿代数映射扩张为 $R$ 上的 $(p)$。`IsAdicComplete.map_algebraMap_iff` 识别两个理想诱导的完备性，故所给 $R$ 上结论也给出 $S$ 模意义下的结论。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source&end=123#L122)

### L126 shiftDiff

`shiftDiff` 将序列 $(x_j)$ 送到以 $x_j-\pi x_{j+1}$ 为第 $j$ 项的序列，乘 $\pi$ 指 $R$ 对 $N$ 的标量作用。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source#L126)

### L131 isPrecomplete_of_shiftDiff_surjective

设 $I=(x,y)$，$f_n$ 为题中逐级同余的 Cauchy 序列。由于 $I^{2n}\subseteq(x^n)+(y^n)$，可选 $u_n,v_n$ 使
$$
f_{2n}-f_{2n+2}=x^n u_n+y^n v_n.
$$
上述理想包含由 `sup_pow_add_le_pow_sup_pow` 给出，也可按每个生成单项式至少含 $n$ 个 $x$ 或至少含 $n$ 个 $y$ 看出。由两个差分映射满射，解 $U_n-xU_{n+1}=u_n$ 和 $V_n-yV_{n+1}=v_n$。代入即见
$$
f_{2n}-x^nU_n-y^nV_n
$$
在相邻 $n$ 上相等，因而恒为某个 $L$。由 $L-f_{2n}\in I^n$ 及 $f_{2n}-f_n\in I^n$，有 $L\equiv f_n\pmod{I^n}$。这给出所需预完备性。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source&end=139#L131)

### L141 ringHom_ext_of_approx

固定 $a$ 和 $n$，取假设中的 $b$，使 $F(b)=G(b)$ 且 $a-b$ 可被 $p^n$ 整除。由于环同态保持整数常数、乘法和减法，$p^n$ 整除 $F(a)-F(b)$ 及 $G(a)-G(b)$。相减并代入 $F(b)=G(b)$ 得 $p^n\mid F(a)-G(a)$。对所有 $n$ 使用 `eq_of_forall_pow_dvd_sub` 得 $F(a)=G(a)$，再用环同态外延性。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FAdicRingHomExt.lean&view=source&end=144#L141)
