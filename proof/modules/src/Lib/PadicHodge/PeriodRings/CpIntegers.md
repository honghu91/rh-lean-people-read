# 倾斜、Fontaine 映射与复 p 进整数

### L20 tiltMap

$f$ 保持整数 $p$，所以诱导 $R/p\to R'/p$。该同态与取 $p$ 次幂交换，故通过 Perfection.map 逐分量作用在两个 Frobenius 逆极限上。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source#L20)

### L22 coeff_tiltMap

第 $n$ 分量是 $y\bmod p$。由 tiltMap 的定义，它映到 $f(y)\bmod p$，这正是 $\mathrm{tiltMap}(f)(x)$ 的第 $n$ 分量。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source&end=23#L22)

### L25 tiltMap_id

恒等同态诱导的商映射在 $R/p$ 上仍为恒等（Quotient.factor_eq）。逐分量应用该映射不改变 $x$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source#L25)

### L27 tiltMap_comp

用 Perfection.ext 逐分量比较。若第 $n$ 分量以 $y\in R$ 表示，则两条路径得到的分量都由 $g(f(y))$ 在 $R''/p$ 中表示。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source&end=29#L27)

### L33 witt_hom_ext

对任意 Witt 向量 $w$ 与 $n$，用其前 $n+1$ 个系数构造有限近似 $\sum_{i=0}^n p^i[F^{-i}(w_i)]$，其中 $F$ 是底环 Frobenius，方括号为 Teichmüller 提升。由 WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff，误差被 $p^{n+1}$ 整除。两同态同意近似中的各项，且保持 $p$，所以它们在 $w$ 上的差被每个 $p^n$ 整除。目标的 $p$ 进分离性使该差为零（ringHom_ext_of_approx）。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source&end=36#L33)

### L40 untilt_tiltMap

令 $x_n=F^{-n}(x)$，其中 $F$ 是倾斜上的取 $p$ 次幂同构。$x_n^\sharp$ 提升 $x$ 的第 $n$ 分量，且 $(x_n^\sharp)^{p^n}=x^\sharp$。由 coeff_tiltMap，$f(x_n^\sharp)$ 提升像的第 $n$ 分量，其 $p^n$ 次幂等于 $f(x^\sharp)$。这些提升满足 teichmuller_spec 的刻画，故像的 untilt 等于 $f(x^\sharp)$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source&end=41#L40)

### L43 fontaineTheta_map_tiltMap

把两边视为从倾斜的 Witt 环到 $R'$ 的环同态。Witt 向量的映射保持 Teichmüller 代表元，而 Fontaine 映射 $\theta$ 在这样的代表元上取其 untilt。因 untilt 与倾斜态射相容，两同态在每个代表元上相等，再由 Witt 同态的外延性得到等式。 [untilt 与倾斜态射相容](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean#l40-untilt_tiltmap) · [Witt 环同态的外延性](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean#l33-witt_hom_ext) · [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source&end=45#L43)

### L49 untilt_dvd_iff

设 $R$ 是 $p$-进完备的整闭整环，且 $p$ 非单位。乘法完美化的同构把倾斜元素 $x,y$ 识别为 $R$ 中满足 $x_{n+1}^p=x_n$、$y_{n+1}^p=y_n$ 的序列，untilt 即取第零项。若 $x_0\mid y_0$，则 $x_n^{p^n}\mid y_n^{p^n}$。若所有 $x_n$ 非零，则 $(y_n/x_n)^{p^n}$ 属于 $R$，故 $y_n/x_n$ 在 $R$ 上整，由整闭性得 $y_n=x_n e_n$，其中 $e_n\in R$。相邻两项的幂关系允许消去 $x_n$，得 $e_{n+1}^p=e_n$，所以 $(e_n)$ 给出所需倾斜商。若某个 $x_n$ 为零，由幂相容性和整环性可知所有 $x_n$ 为零，继而所有 $y_n$ 为零，商可取 $1$。反向由 untilt 保持乘法得到。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source&end=56#L49)

### L58 untilt_surjective_of_isAIC

从任意 $r\in R$ 开始，逐次任选一个 $p$ 次根。绝对整闭性保证每次都可选，所得兼容序列在模 $p$ 后给出倾斜元素。由 teichmuller₀_mapMonoidHom_idealQuotientMk，它的 untilt 是第零项 $r$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source&end=60#L58)

### L62 fontaineTheta_surjective_of_isAIC

对任意 $r\in R$，由 untilt 满射取 $x$ 使 $x^\sharp=r$。其 Teichmüller 代表元 $[x]$ 经 Fontaine 映射得到 $x^\sharp$，故 Fontaine 映射满射。 [绝对整闭环上的 untilt 满射](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean#l58-untilt_surjective_of_isaic) · [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source&end=63#L62)

### L68 类型类实例 L68

因为 $p$ 在 $R$ 中非单位，$R/p$ 非平凡，取第零分量的环同态使倾斜也非平凡。由 untilt_dvd_iff 对 $0\mid x$ 的刻画，且 $0^\sharp=0$，有 $x^\sharp=0$ 当且仅当 $x=0$。若 $xy=0$，取 untilt 后有 $x^\sharp y^\sharp=0$，在整环 $R$ 中至少一因子为零，故倾斜无零因子。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source&end=69#L68)

### L71 类型类实例 L71

赋值环 $R$ 中 $x^\sharp$ 和 $y^\sharp$ 的整除关系可比。由 untilt_dvd_iff 把可比性传回倾斜，再用 iff_dvd_total 得赋值环结构。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source#L71)

### L74 Gp

定义 $G_p$ 为 $\overline{\mathbb Q}_p$ 在 $\mathbb Q_p$ 上的代数自同构群。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source#L74)

### L77 OC

取 $\mathbb C_p$ 的赋值整数子环的元素类型。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source#L77)

### L80 intQpBar

取 $\overline{\mathbb Q}_p$ 上给定赋值的 valuationSubring，即赋值至多为 $1$ 的元素构成的子环。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source#L80)

### L82 mem_OC

整数环成员条件是赋值至多为 $1$。由 norm_eq_norm 及 Valuation.norm_def 将该条件识别为 $\|x\|\le1$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source#L82)

### L84 valuation_intQpBar_le_iff

原赋值与其 valuationSubring 恢复的赋值等价（isEquiv_valuation_valuationSubring），因此二者给出相同的元素比较。原赋值的比较正是这里的范数比较。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source&end=85#L84)

### L87 valuation_intQpBar_lt_one_iff

在 valuation_intQpBar_le_iff 中比较 $1$ 和 $z$，两侧取否并用线性序，得到严格小于的等价。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source&end=88#L87)

### L90 类型类实例 L90

谱范数在代数自同构下不变（spectralNorm_eq_of_equiv）。对每个 $g$，其作用加性且保持范数，故由 AddMonoidHomClass.isometry_of_norm 保持距离。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source&end=91#L90)

### L93 类型类实例 L93

固定 $g$ 的作用是等距映射，因而一致连续。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source&end=94#L93)

### L96 类型类实例 L96

作用在稠密的 $\overline{\mathbb Q}_p$ 上等距。将其延拓到完备化时仍等距（Isometry.completion_map）。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source#L96)

### L98 smul_coe_Cp

由完备化上的作用定义，对原空间中元素作用后再嵌入，等于先嵌入再在 $\mathbb C_p$ 中作用。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source#L98)

### L101 类型类实例 L101

每个 $g$ 在 $\mathbb C_p$ 上的作用都是 $1$-Lipschitz。在稠密子集 $\overline{\mathbb Q}_p$ 上，每个元素的 Galois 轨道映射局部常值，嵌入完备化后仍连续。固定 $(g_0,x_0)$，选代数元 $y$ 逼近 $x_0$。对邻近的 $(g,x)$，等距性和三角不等式给出 $d(gx,g_0x_0)\le d(x,y)+d(gy,g_0y)+d(y,x_0)$。先令逼近误差足够小，再取 $x$ 充分靠近 $x_0$ 且 $g$ 充分靠近 $g_0$，即可令三项之和任意小。这给出联合连续性。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source&end=103#L101)

### L105 completionAction

对每个 $g$，用 mapRingHom 连续延拓其在 $\overline{\mathbb Q}_p$ 上的环同态。延拓就是已定义的完备化作用，保 $1$ 与保乘法来自延拓环同态的公理，从而给该作用赋予乘法半环作用结构。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source&end=107#L105)

### L109 norm_smul_Cp

将等距性用在 $x$ 与 $0$ 上。作用固定 $0$，故保持到 $0$ 的距离，即保持范数。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source#L109)

### L111 类型类实例 L111

对 $a\in\mathbb Z_p$，把其标量作用视作底层 $p$ 进数 $a$ 的连续标量乘法；固定此标量时已有一致连续性。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source#L111)

### L115 OC.dvd_iff_norm_le

赋值环中 $x\mid y$ 等价于 $y$ 的赋值不超过 $x$ 的赋值（PadicComplexInt.integers.dvd_iff_le）。用范数的定义把此比较写为 $\|y\|\le\|x\|$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source&end=116#L115)

### L118 类型类实例 L118

Galois 作用保持范数，因此保持由 $\|x\|\le1$ 刻画的整数子环。把 $\mathbb C_p$ 上的乘法半环作用限制到该不变子环。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source&end=119#L118)

### L121 OC.coe_smul

整数子环上的作用定义为取底层元素的作用，并附上它仍属子环的证明。因此忘去成员证明后恰得 $g\cdot x$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source#L121)

### L125 cyclotomicGp

对 $G_p$ 在 $\overline{\mathbb Q}_p$ 上的作用取已有的 p 进分圆特征 cycChar，由它在各阶 $p$ 幂单位根上的作用给出特征值。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source#L125)

### L127 类型类实例 L127

单位必须整除 $1$。但 $\|p\|<1=\|1\|$，由 OC.dvd_iff_norm_le，$p$ 不整除 $1$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source#L127)

### L129 OC.exists_dvd_pow

若 $s$ 非单位，整除判据与 $\|s\|\le1$ 给出 $\|s\|<1$。由 $t\ne0$ 有 $\|t\|>0$。用 exists_pow_lt_of_lt_one 取 $n$ 使 $\|s\|^n<\|t\|$，再用 OC.dvd_iff_norm_le 得 $t\mid s^n$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source&end=130#L129)

### L132 类型类实例 L132

$p$ 在 $\mathbb C_p$ 中非零，其各次幂都可逆。对任意 $z\in\mathbb C_p$，由 $p>1$ 取 $n$ 使 $\|z\|<p^n$。因 $\|p\|=p^{-1}$，有 $zp^n$ 的范数至多为 $1$，故它在 $O_C$ 中，给出分式表示。若两个整数元在目标中相同，则由包含映射单射它们本已相同，局部化的等同条件可取乘数 $1$。这些是 Away 的局部化判据。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source&end=133#L132)

### L135 类型类实例 L135

对任意 $n$，由 OC.dvd_iff_norm_le，理想 $(p)^n=(p^n)$ 正是以 $0$ 为心、半径 $\|p\|^n$ 的闭球。因 $0<\|p\|<1$，这些球构成零点的邻域基，所以赋值拓扑等于 $p$ 进拓扑。整数环在完备域 $\mathbb C_p$ 中是闭子集，因此完备，并由 IsAdic.isAdicComplete_iff 得 $p$ 进完备性。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source&end=139#L135)

### L141 类型类实例 L141

$\mathbb C_p$ 代数闭，而其赋值整数环在该域中整闭。任一首一正次数多项式先在 $\mathbb C_p$ 中取根，根对 $O_C$ 整，由整闭性属于 $O_C$。这是 IsAIC.of_isIntegrallyClosedIn。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean&view=source#L141)
