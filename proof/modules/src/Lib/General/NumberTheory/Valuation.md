# 代数闭包上的截断赋值及归一化长度

### L13 apply_eq_self_of_mem_inertiaGroup

在 $p$ 处，惯性元素保持整数环并在剩余域上作用为恒等，即指数 $1$ 的 Frobenius。由单位根上的 Frobenius 公式，若单位根的阶整除 $f$ 且 $p\nmid f$，则其像为 $\zeta\mapsto\zeta^1=\zeta$。 [Frobenius 在单位根上的作用](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FFrobeniusOnRoots.lean#l17-apply_eq_pow_of_isfrob) · [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FValuation.lean&view=source&end=14#L13)

### L16 类型类实例 L16

素数 $p>1$ 且 $f>0$，因此 $p^f>1$，自然数 $p^f-1$ 非零。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FValuation.lean&view=source#L16)

### L18 not_dvd_pow_sub_one

因 $f>0$，$p^f$ 模 $p$ 等于零，且 $p^f>1$，故其自然数前驱 $p^f-1$ 模 $p$ 等于 $-1$。于是 $p$ 不整除它。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FValuation.lean&view=source#L18)

### L22 ellVal_le_add_iff

记 $v$ 为截断的 $\ell$ 进赋值，$c\ge0$，且 $\lVert y\rVert\le1$。若 $y=0$，所求两边都成立。若 $y\ne0$ 而 $x=0$，左边比较无穷大与有限值，右边比较正数与零，两边都不成立。若二者均非零，则 $v(y)=-\log_\ell\lVert y\rVert\ge0$。设 $b=c-\log_\ell\lVert y\rVert\ge0$。左边等价于 $\max(0,-\log_\ell\lVert x\rVert)\le b$，也即 $-\log_\ell\lVert x\rVert\le b$。因 $\ell>1$，指数化后等价于 $\ell^{-b}\le\lVert x\rVert$。代入 $\ell^{-b}=\ell^{-c}\lVert y\rVert$ 即得结论。 [截断赋值的定义](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean#l26-ellval) · [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FValuation.lean&view=source&end=24#L22)

### L26 ellVal_le_iff

在 L22 中取 $y=1$，此时 $\lVert y\rVert=1$ 且 $v(y)=0$，得到所述等价。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FValuation.lean&view=source&end=27#L26)

### L29 dvd_iff_ellVal_le

赋值环的整除判据把 $x\mid y$ 等价于 $\lVert y\rVert\le\lVert x\rVert$。因 $y$ 为整数，$\lVert y\rVert\le1$，在 L22 取 $c=0$ 将这个范数不等式改写为 $v(x)\le v(y)$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FValuation.lean&view=source&end=31#L29)

### L33 ellVal_le_ellVal

若 $y=0$，$v(y)=\infty$。其余情形中，假设也使 $x\ne0$。$-\log_\ell$ 在正实数上递减，取与 $0$ 的最大值保持所得不等式，故 $v(x)\le v(y)$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FValuation.lean&view=source#L33)

### L35 ellVal_mul_le

若有因子为零，两侧均为无穷大。对非零因子，乘法范数使 $-\log_\ell$ 的值相加。用 $\max(0,a+b)\le\max(0,a)+\max(0,b)$，得到截断赋值的不等式。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FValuation.lean&view=source#L35)

### L39 ellVal_pow

当 $k=0$ 时，两边均为零。当 $k>0$ 且 $y=0$ 时，两边均为无穷大。其余情形中，对数将 $k$ 次幂变为乘以 $k$，而取非负部与乘自然数 $k$ 交换，故 $v(y^k)=k\,v(y)$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FValuation.lean&view=source#L39)

### L41 ellVal_natCast

非零自然数 $f$ 在 $\overline{\mathbb Q}_\ell$ 中的范数与在 $\mathbb Q_\ell$ 中的一致，由 `PadicAlgCl.norm_extends`。后者是 $\ell^{-v_\ell(f)}$，其中 $v_\ell(f)=\operatorname{padicValNat}(\ell,f)\ge0$。取负对数后直接得到该自然数的像。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FValuation.lean&view=source&end=43#L41)

### L45 ellVal_ell

$\ell$ 的范数为 $\ell^{-1}$，故 $-\log_\ell\lVert\ell\rVert=1$。取到扩充非负实数的像仍为 $1$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FValuation.lean&view=source#L45)

### L49 CoeffRing.isUnit_iff_norm_eq_one

一个元素是单位当且仅当它整除 $1$，用 `dvd_iff_norm_le` 换成 $\lVert x\rVert\ge1$。又 $x$ 在整数环中，$\lVert x\rVert\le1$，两者合为等号。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FValuation.lean&view=source&end=50#L49)

### L54 CoeffRing.normLength

取离散赋值环 $O$ 的素元 $\varpi$，令每一单位长度的权重为 $v(\varpi)=-\log_\ell\lVert\varpi\rVert$。在自然数长度上定义 $n\mapsto nv(\varpi)$，它保持零与加法，并经 `ENatMap` 延拓到含无穷大的长度。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FValuation.lean&view=source&end=55#L54)

### L57 CoeffRing.normLength_addVal

若 $x=0$，加法阶与 $\ell$ 进赋值都为无穷大，且素元权重为正，故等式成立。若 $x\ne0$，用 `eq_unit_mul_pow_irreducible` 写成 $x=u\varpi^n$，加法阶就是 $n$。由 L49，$u$ 的范数为 $1$，所以 $\lVert x\rVert=\lVert\varpi\rVert^n$，负对数等于 $n v(\varpi)$，即归一化长度。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FValuation.lean&view=source&end=60#L57)

### L62 CoeffRing.normLength_natCast_mul

在扩充自然数中，乘自然数 $k$ 等于 $k$ 次相加。`normLength` 是加法同态，因而保持这一倍数。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FValuation.lean&view=source&end=63#L62)

### L65 CoeffRing.normLength_mono

若 $a\le b$，在扩充自然数中写 $b=a+d$。归一化后是原值加上非负的 $\operatorname{normLength}(d)$，故保持次序。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FValuation.lean&view=source#L65)

### L67 CoeffRing.eventually_primitiveRoot

设 $k>0$。由 `HasEnoughRootsOfUnity.prim`，在代数闭包中选本原 $k$ 次单位根 $\zeta$。它有有限阶，故 $\lVert\zeta\rVert=1$。足够大的系数环都含 $\zeta$。将其视为系数环内元素，嵌入的单射性传递 $\zeta^k=1$ 以及满足 $\zeta^j=1$ 的指数条件，故其仍为本原 $k$ 次单位根。 [整元素最终属于系数环](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FStableLattice.lean#l72-coeffringeventually_mem) · [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FValuation.lean&view=source&end=69#L67)

### L71 CoeffRing.类型类实例 L71

系数环已有离散赋值环、特征零和有限自由 $\mathbb Z_\ell$ 代数结构。非零理想在其加法拓扑中为开，由 `isOpen_iff`。对开加法子群用 `AddSubgroup.quotient_finite_of_isOpen`，得到相应商环有限，补齐 `PadicIntegerRing` 的条件。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FValuation.lean&view=source&end=72#L71)
