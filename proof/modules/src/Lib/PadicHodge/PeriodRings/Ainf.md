# 倾斜、Witt 向量与 Fontaine 映射

### L16 mk_complex_eq_mk_padicAlgCl

$\mathbb C$ 的势为连续统。$\overline{\mathbb Q}_p$ 是非零 $\mathbb Q_p$ 向量空间，故由 continuum_le_cardinal_of_module，其势至少为连续统。另一方面代数扩张的势至多为 $\max(|\mathbb Q_p|,\aleph_0)$。$\mathbb Q_p$ 由有理数列的商构造，故其势至多为 $|\mathbb Q^{\mathbb N}|$，即连续统。两界给出等势。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=18#L16)

### L24 FrobGal

FrobGal 是乘法记号的 $(\mathbb N,+)$ 与 $G_p$ 的直积幺半群。元素 $(n,g)$ 在配备 Frobenius 的周期环上对应先施加 $g$ 再施加 $\varphi^n$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source#L24)

### L28 OFlat

OFlat 取 $\mathcal O_C/p$ 沿 $p$ 次幂映射的逆极限 PreTilt。交换环、特征 $p$、完美性、整环及赋值环结构均沿该类型的既有实例继承。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=29#L28)

### L32 Ainf

$A_{\inf}$ 是 $\mathcal O^\flat$ 上的 $p$ 典型 Witt 向量环，即 WittVector $p$ OFlat。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source#L32)

### L35 CFlat

$C^\flat$ 是整环 $\mathcal O^\flat$ 的分式域。由 FractionRing 的既有实例取得域结构、$\mathcal O^\flat$ 代数结构、分式域性质、忠实标量作用及特征 $p$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=36#L35)

### L39 WittCFlat

WittCFlat 是 $C^\flat$ 上的 $p$ 典型 Witt 向量环。由 WittVector 的实例，它是交换整环。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source#L39)

### L43 theta

theta 取 Witt 向量上的 Fontaine 同态 fontaineTheta，源为 $A_{\inf}$，目标为 $\mathbb C_p$ 的整数环 $\mathcal O_C$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source#L43)

### L45 theta_teichmuller

将 fontaineTheta_teichmuller 用于 $x\in\mathcal O^\flat$。该引理给出 $\theta([x])=x^\sharp$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=46#L45)

### L48 类型类实例 L48

在把加法幺半群 $G$ 用乘法记号书写后，$p$ 次幂就是 $p$ 倍。由于 $p>0$，在 $\mathbb Q_{\ge0}$ 标量环中非零，标量乘 $p$ 双射（逆为乘 $1/p$）。用此双射构造 PerfectRing 实例。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=49#L48)

### L53 exists_tilt_lift_of_character

对有理数 $s$ 取其正分母 $d$。$ds$ 是整数，而 $a(1)=1$，故 $a(s)^d=1$。所以 $a(s)$ 是单位根，范数为 $1$，可将 $a$ 的值限制到 $\mathcal O_C$。$\mathbb Q$ 上除以 $p$ 给出相容根，故通过 liftMonoidHom 和约化诱导映射得到到 $\mathcal O^\flat$ 的乘法同态 $\chi$，其第 $n$ 分量为 $a(s/p^n)$ 的模 $p$ 像。由 teichmuller₀_mapMonoidHom_idealQuotientMk，去倾斜映射在此根列的值为 $a(s)$，因为所选提升的 $p^n$ 次幂都是 $a(s)$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=56#L53)

### L60 epsPow

$\mathbb C$ 与 $\overline{\mathbb Q}_p$ 都是特征零代数闭域，且势等于连续统。由 IsAlgClosed.ringEquiv_of_equiv_of_charZero 选一个环同构。将 $s\mapsto\exp(2\pi\mathrm{i}s)$ 经此同构及 $\overline{\mathbb Q}_p\hookrightarrow\mathbb C_p$ 映入 $\mathbb C_p$。指数的加法公式给出乘法同态，$s=1$ 时值为一，故对其应用 exists_tilt_lift_of_character，取所得提升为 epsPow。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=63#L60)

### L67 isPrimitiveRoot_untilt_epsPow

由 epsPow 的选择性质，$(\mathrm{epsPow}(s))^\sharp$ 是 $\exp(2\pi\mathrm{i}s)$ 在所选域同构及包含映射下的像。isPrimitiveRoot_exp_rat 给出原复根的阶为约分后分母。两个映射都单射，故由 map_of_injective 保持原始根的阶。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=69#L67)

### L73 epsRoot

epsRoot 定义为 $\mathrm{epsPow}(1/p)$。其去倾斜的像是原始 $p$ 次单位根（isPrimitiveRoot_untilt_epsPow）。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source#L73)

### L77 epsTilt

epsTilt 定义为 $\mathrm{epsRoot}^p$，对应由 $\mathrm{epsPow}(1)$ 给出的相容根列。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source#L77)

### L79 epsPow_one

$p$ 为非零自然数，故 $p$ 倍的 $1/p$ 等于 $1$。在有理数的乘法记号中把它写成 $p$ 次幂，再用 epsPow 保持乘法，得到 $\mathrm{epsPow}(1)=\mathrm{epsRoot}^p$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=80#L79)

### L83 untilt_epsTilt

由 epsPow_one 将 epsTilt 换成 $\mathrm{epsPow}(1)$。它的去倾斜的像是原始一次单位根，故等于 $1$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=84#L83)

### L87 tau

$\tau$ 定义为 $\mathrm{epsRoot}$ 的 Teichmüller 提升减 $1$，即 $[\varepsilon^{1/p}]-1$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source#L87)

### L90 mu

$\mu$ 定义为 $\mathrm{epsTilt}$ 的 Teichmüller 提升减 $1$，即 $[\varepsilon]-1$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source#L90)

### L93 xi

$\xi$ 定义为 $\sum_{i=0}^{p-1}[\varepsilon^{1/p}]^i$，求和在 $A_{\inf}$ 中。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source#L93)

### L96 xi_mul_tau

令 $v=[\varepsilon^{1/p}]$。geom_sum_mul 给出 $\bigl(\sum_{i=0}^{p-1}v^i\bigr)(v-1)=v^p-1$。Teichmüller 提升保持幂，故右边为 $[\varepsilon]-1=\mu$，左边为 $\xi\tau$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source#L96)

### L100 OFlat.isAIC

用下标记 $\mathcal O^\flat$ 到 $\mathcal O_C/p$ 的坐标及系数逐项约化。先证辅助结论。给定坐标号 $n$、$w\in\mathcal O^\flat$ 和备用元 $b$，对模 $p$ 环上的任一首一次数 $d$ 多项式 $g$，存在 $a\in\mathcal O^\flat$ 使
$g(w_n)\mid ((w-a)_n)^d$，
且 $d=0$ 时可取 $a=b$，$d>0$ 时 $g(a_n)=0$。对 $d$ 归纳。零次时 $g=1$。后继步中，$\mathcal O_C$ 的绝对整闭性质传到商环，且各坐标投影满射，因为该商上 Frobenius 满射。故可写 $g=(X-b'_n)q$，其中 $b'\in\mathcal O^\flat$、$q$ 首一次数 $d$。对 $q$ 用归纳，以 $b'$ 作备用元，得到 $a' \in\mathcal O^\flat$。$b'_n$ 是 $g$ 的根，$a'_n$ 也是，因为它是 $q$ 的根或 $a'=b'$。在赋值环 $\mathcal O^\flat$ 中，$w-b'$ 与 $w-a'$ 互有一个整除另一个。选择差为较大倍数的那个根的提升为 $a$。于是 $w_n-b'_n$ 整除 $(w-a)_n$，而 $q(w_n)$ 整除 $((w-a)_n)^d$，两者相乘给出所需整除。

现设 $f$ 首一且次数 $d>0$。从 $a_0=0$ 出发，在坐标 $j$ 用辅助结论构造 $a_{j+1}$，使 $f_j((a_{j+1})_j)=0$，且 $f_j((a_j)_j)\mid((a_j-a_{j+1})_j)^d$。定义候选根的坐标 $x_n=(a_{n+d+1})_n$。为验证相容性，令 $j=n+d+1$。因 $a_j$ 在坐标 $j-1$ 已为根，把坐标 $j$ 的整除取 $p$ 次幂，得到 $((a_j-a_{j+1})_{j-1})^d=0$。由 $p^d\ge d$，再下降 $d$ 个坐标得 $(a_j-a_{j+1})_n=0$。因此 $x_{n+1}^p=(a_{j+1})_n=(a_j)_n=x_n$。最后 $a_{n+d+1}$ 在坐标 $n+d$ 是 $f_{n+d}$ 的根，下降至 $n$ 给出 $f_n(x_n)=0$。各坐标皆为零，故 $f(x)=0$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=115#L100)

### L122 frobEnd

令 $\varphi$ 为 FrobGal 作用中 $(1,1_{G_p})$ 所给的环自同态。通过 MulSemiringAction.toRingHom 将该作用写成环自同态，得到 frobEnd。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source#L122)

### L125 类型类实例 L125

先经 $\mathbb Z_p\simeq W(\mathbb F_p)$，再将 $\mathbb F_p=\mathbb Z/p$ 到 $R$ 的标准环映射逐 Witt 向量提升。该复合的环同态给出 $\mathbb Z_p$ 代数结构。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=126#L125)

### L129 类型类实例 L129

对结构映射 $A\to S$ 应用 WittVector.map，得到保幺环同态 $W(A)\to W(S)$。由 RingHom.toAlgebra 定义其代数结构。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=130#L129)

### L133 actOFlat

对 $(n,g)$，令其在 $\mathcal O^\flat$ 上为 $g$ 在倾斜上的诱导环映射再接第 $n$ 次 Frobenius。倾斜映射尊重复合，环同态与取 $p$ 次幂交换，且 $n+n'$ 次 Frobenius 是两次迭代的复合。配合两因子的单位作用，这给出 actionOfHoms 的单位与乘法条件。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=136#L133)

### L138 类型类实例 L138

沿 $g\mapsto(0,g)$ 的幺半群嵌入，将 FrobGal 的环作用限制到 $G_p$，即所需实例。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=139#L138)

### L141 FrobGal.smulCommClass_gal

给定任一 $g\in G_p$，把 FrobGal 标量交换条件应用于 $(0,g)$ 便得到其作用与 $N$ 的标量交换，即 SMul.comp.smulCommClass。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=142#L141)

### L144 FrobGal.smul_def

直积中 $(n,g)=(1,1_{G_p})^n(0,g)$。由 smul_iterate_apply 和作用的乘法律，第一因子的作用是 frobEnd 的 $n$ 次迭代，第二因子作用为 $g$，故得等式。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=145#L144)

### L147 smul_frobEnd

在直积中 $(0,g)$ 和 $(1,1_{G_p})$ 交换。把两种复合作用合并为对应乘积的作用，即得到 $g\varphi(x)=\varphi(gx)$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source#L147)

### L151 OFlat.untiltRoot

由完美性，Frobenius 自同构可逆。先对 $x$ 施加逆 Frobenius $n$ 次，即取唯一的 $p^n$ 次根，再用 untilt 得到 $\mathcal O_C$ 中的元素。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source#L151)

### L153 OFlat.mk_untiltRoot

在相容根列中，逆 Frobenius 将坐标向后移一格。untilt 的模 $p$ 约化是第零坐标。对逆 Frobenius 移 $n$ 格后求此零坐标，所得正是 $x$ 第 $n$ 坐标。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source#L153)

### L157 wittVector_map_algebraMap

$f$ 与 $\mathbb F_p\to R$ 复合后为 $\mathbb F_p\to S$ 的标准映射（ext_zmod）。对这一等式应用 WittVector.map 的函子性，并预复合 $\mathbb Z_p\simeq W(\mathbb F_p)$，即得 $\mathbb Z_p$ 代数映射的相容式。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=158#L157)

### L160 类型类实例 L160

每个 $m$ 对 $W(R)$ 的作用是 $m$ 在 $R$ 上的环映射经 WittVector.map 提升。由 wittVector_map_algebraMap，该映射保持 $\mathbb Z_p$ 的结构映射，故是 $\mathbb Z_p$ 代数同态，因而保持 $\mathbb Z_p$ 标量乘法。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=161#L160)

### L163 类型类实例 L163

将 $a\in\mathbb Z_p$ 在 $S$ 上的标量作用写为其在 $A_{\inf}$ 中的像乘作用。$M$ 在 $S$ 上与 $A_{\inf}$ 的作用分配相容，且在 $A_{\inf}$ 中与 $\mathbb Z_p$ 标量交换，因此固定该结构常量，得到在 $S$ 上的交换律。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=165#L163)

### L167 类型类实例 L167

$W(R)\to W(S)$ 保持 $\mathbb Z_p$ 的结构映射（wittVector_map_algebraMap），所以是 $\mathbb Z_p$ 代数同态。应用 IsScalarTower.of_algHom 得相容的标量塔。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=168#L167)

### L170 OFlat.frobEnd_apply

frobEnd 取 FrobGal 的 $(1,1_{G_p})$ 作用。按 actOFlat 展开，Galois 单位先固定 $x$，Frobenius 的一次迭代即 $x^p$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source#L170)

### L174 类型类实例 L174

在已给的 FrobGal 作用与 $S$ 标量的分配等式中，取直积的第二因子 $(0,g)$。这就是限制后 $G_p$ 的分配等式。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=175#L174)

### L177 frobEnd_algebraMap

代数结构映射与 FrobGal 作用相容。对给出 frobEnd 的元素 $(1,1_{G_p})$ 应用 smul_algebraMap_eq_algebraMap_smul，即得等式。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=178#L177)

### L180 类型类实例 L180

由 IsFractionRing.mulSemiringAction，将 $\mathcal O^\flat$ 上的 $G$ 作用延拓到分式域。每个群元素的作用可逆，故保持非零分母，分式 $a/b$ 送至 $g(a)/g(b)$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source#L180)

### L182 派生实例 L182

$W(C^\flat)$ 的 $\mathbb Z_p$-代数映射由 $\mathbb Z_p\simeq W(\mathbb F_p)$ 和 $\mathbb F_p\to C^\flat$ 的 Witt 向量映射给出。由 $O^\flat\to C^\flat$ 得到来自 $A_{\inf}=W(O^\flat)$ 的代数映射。两条通向 $W(C^\flat)$ 的 $\mathbb Z_p$-映射因 Witt 向量函子保持复合而相等，故构成标量塔。已经延到 $C^\flat$ 的 $G$ 作用再逐 Witt 坐标提升，函子性保证乘法、加法和作用律。每个系数环自同态固定 $\mathbb F_p$ 的像，故提升后固定 $\mathbb Z_p$ 的像，亦即该作用与 $\mathbb Z_p$ 标量乘法交换。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=183#L182)

### L185 类型类实例 L185

结构映射 $A_{\inf}\to W(C^\flat)$ 逐 Witt 坐标由 $\mathcal O^\flat\to C^\flat$ 给出。后者与 $G$ 作用相容，故逐坐标得到映入前后作用相同。用 smulDistribClass_of_tower 得标量分配实例。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source&end=186#L185)

### L188 类型类实例 L188

剩余类映射 $\mathcal O^\flat\to\kappa(\mathcal O^\flat)$ 保幺，目标是非平凡域，且源的特征为素数 $p$。由 CharP.of_ringHom_of_ne_zero，目标特征同为 $p$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source#L188)

### L190 类型类实例 L190

由 OFlat.isAIC，$\mathcal O^\flat$ 上的正次数首一多项式有根。该性质沿非零因子的局部化传到分式域（IsAIC.of_isLocalization），再由 IsAIC.isAlgClosed 得 $C^\flat$ 代数闭。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAinf.lean&view=source#L190)
