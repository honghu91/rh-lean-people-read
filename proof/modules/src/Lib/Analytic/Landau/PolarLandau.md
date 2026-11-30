# 极性条件、对数导数与 Landau 引理

记 $\chi$ 为模 $N$ 的狄利克雷特征标，$\chi_d(n)=(n/d)$ 为素数模 $d$ 的二次特征标，$\widetilde L(s,\chi)$ 为整化的 $L$ 函数。下文证明 $s$ 的解析性质时取 $N\ge1$。 [整化函数的定义](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean#l31-entirel)

## 二次扭转

### L20 quadTwist_apply

**命题。** 对任意整数 $n$，$\operatorname{quadTwist}(\chi,d)(n)=\chi(n)(n/d)$。

**证明。** 定义先将 $\chi$ 和模 $d$ 的二次特征标提升到模 $Nd$，再逐点相乘。在模 $Nd$ 的单位上，两个提升的值分别为原特征标在模 $N$、模 $d$ 的值。如果 $n$ 在模 $Nd$ 下不是单位，则在模 $N$ 或模 $d$ 至少一处不是单位，两边都为零。模 $d$ 的二次特征标在整数 $n$ 上正是 Legendre 符号。 [二次扭转的提升乘积定义](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean#l26-quadtwist) · [Lean 源码 · 逐整数的等式](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=22#L18)

### L26 quadTwist_ne_one

**命题。** 若 $d$ 为奇素数且 $(d,N)=1$，二次扭转为非主特征标。

**证明。** 取模 $d$ 的一个二次非剩余 $u$。由中国剩余定理，存在 $n$ 同时满足 $n\equiv1\pmod N$ 和 $n\equiv u\pmod d$。它在模 $Nd$ 下为单位。在该单位上，扭转的值为 $1\cdot(-1)=-1$，而主特征标取 $1$。 [Lean 源码 · 选择非剩余并用中国剩余定理](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=29#L24)

## Laplace 变换

### L34 IsPolar

**定义。** `IsPolar(E,r)` 要求实函数 $E$ 可测，并有常数 $C$ 和复亚纯函数 $\Phi$ 满足

$$
|E(v)|\le Ce^v\quad(v\ge0),\qquad
\Phi(s)=\int_0^\infty E(v)e^{(1-s)v}\,dv\quad(\operatorname{Re}s>2).
$$

函数 $(s-1)\Phi(s)$ 须在闭半平面 $\operatorname{Re}s\ge1$ 的每点附近解析。此外，对每个 $\operatorname{Re}\rho>0$，去心极限 $\lim_{s\to\rho}(s-\rho)\Phi(s)$ 须存在且等于 $r(\rho)$。因此在开右半平面内极点至多一阶，$r$ 就是留数。由于乘积在 $s=1$ 的取值为零，其解析性还保证 $\Phi$ 在 $1$ 处可作全纯延拓。 [Lean 源码 · 完整定义](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=36#L31)

### L40 integrableOn_laplace_of_abs_le

**命题。** 若 $E$ 可测且 $|E(v)|\le Ce^v$ 对 $v\ge0$ 成立，则 $E(v)e^{(1-s)v}$ 在 $v>0$ 上绝对可积，只要 $\operatorname{Re}s>2$。

**证明。** 指数的复模给出 $|E(v)e^{(1-s)v}|\le C e^{-(\operatorname{Re}s-2)v}$。指数衰减率为正，右边的积分为 $C/(\operatorname{Re}s-2)$。应用可测函数的可积控制准则。 [Lean 源码 · 指数可积的控制](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=43#L40)

### L47 laplace_pow

**命题。** 若 $k\ge0$ 为整数、$\operatorname{Re}s>0$，则 $\int_0^\infty t^k e^{-st}\,dt=k!/s^{k+1}$。

**证明。** 从 $\int_0^\infty e^{-st}\,dt=1/s$ 出发。对固定的 $s$ 取一个小邻域，其中实部都大于某个 $c>0$，各次求导的被积函数由 $t^k e^{-ct}$ 控制。对等式两侧求 $k$ 次导数并乘 $(-1)^k$，左边变成所求的积分，右边变成 $k!/s^{k+1}$。 [Lean 源码 · Laplace 变换的高阶导数](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=50#L45)

## 整化函数和留数

### L52 analyticAt_entireL

**命题。** $\widetilde L(s,\chi)$ 在每个复数 $s$ 处解析。

**证明。** 按 $\chi$ 是否为主特征标分类。主特征标情形由 Mathlib 的 `differentiable_LFunctionTrivChar₁` 给出整化后在整个复平面的可微性。非主情形由 `differentiable_LFunction` 给出普通 $L$ 函数的可微性。开集上的复可微函数解析。 [Lean 源码 · 按特征标分类](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=53#L52) · [Mathlib 源码 · 整化主特征标的可微性](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/LSeries/DirichletContinuation.lean#L341-L358) · [Mathlib 源码 · 非主特征标的可微性](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/LSeries/DirichletContinuation.lean#L97-L101)

### L55 entireL_ne_zero

**命题。** 若 $\operatorname{Re}s\ge1$，则 $\widetilde L(s,\chi)\ne0$。

**证明。** 对非主特征标，直接应用 Mathlib 的 `LFunction_ne_zero_of_one_le_re`。对主特征标且 $s\ne1$，同一定理给出 $L(s,\chi)\ne0$，乘上 $s-1$ 仍非零。对主特征标且 $s=1$，应用 `LFunctionTrivChar₁_apply_one_ne_zero`，它正是整化函数在该点的非零性。 [Lean 源码 · 三种取值](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=56#L55) · [Mathlib 源码 · 闭半平面的非零性](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/LSeries/Nonvanishing.lean#L394-L402) · [Mathlib 源码 · 整化在 1 处非零](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/LSeries/DirichletContinuation.lean#L339-L345)

### L58 LSeriesHasSum_mul_vonMangoldt

**命题。** 在 $\operatorname{Re}s>1$，

$$
\sum_{n\ge1}\frac{\chi(n)\Lambda(n)}{n^s}
=\frac{\mathbf1_{\chi=1}}{s-1}
-\frac{\widetilde L'(s,\chi)}{\widetilde L(s,\chi)}.
$$

**证明。** 范数由 $\Lambda(n)n^{-\operatorname{Re}s}\le(\log n)n^{-\operatorname{Re}s}$ 控制，故级数绝对收敛。用现成的 von Mangoldt 级数恒等式，左边等于 $-L'(s,\chi)/L(s,\chi)$。若 $\chi$ 非主，$\widetilde L=L$。若 $\chi$ 为主，$\widetilde L=(s-1)L$，取对数导数多出 $1/(s-1)$，移项即得。所有分母在该开半平面内均非零。 [Lean 源码 · von Mangoldt 级数与整化修正](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=62#L58)

### L64 tendsto_sub_mul_logDeriv_entireL

**命题。** 设 $m$ 是 $\widetilde L(\,\cdot\,,\chi)$ 在 $\rho$ 的零点阶数。则 $m=0$ 等价于 $\widetilde L(\rho,\chi)\ne0$，且

$$
\lim_{s\to\rho,\ s\ne\rho}(s-\rho)
\frac{\widetilde L'(s,\chi)}{\widetilde L(s,\chi)}=m.
$$

**证明。** 因函数在 $1$ 处非零，它不恒等于零。在 $\rho$ 的邻域写 $\widetilde L(s,\chi)=(s-\rho)^m g(s)$，其中 $g$ 解析且 $g(\rho)\ne0$。代入 $s=\rho$ 得到阶数零的等价条件。在去心邻域取对数导数，乘 $s-\rho$ 后为 $m+(s-\rho)g'(s)/g(s)$。后一项趋于零。 [Lean 源码 · 局部因式分解与取极限](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=73#L64)

### L78 summable_taylor_of_removable

**命题。** 设 $g(s)=(s-a)\Psi(s)$ 在以 $z$ 为中心的开圆盘上解析，圆盘包含 $a$ 和 $\sigma$，且 $a\ne z$。则 $\Psi$ 在 $z$ 处的泰勒级数在 $\sigma$ 可求和。

**证明。** 由乘积定义知 $g(a)=0$。因此 $g(s)/(s-a)$ 在 $a$ 处解析延拓为一个在全圆盘上解析的函数 $h$。对 $s\ne a$ 有 $h(s)=\Psi(s)$，所以二者在 $z$ 的所有导数相同。将全纯函数在开圆盘内的泰勒收敛定理用于 $h$ 和点 $\sigma$，即可得到 $\sum_{k\ge0}\Psi^{(k)}(z)(\sigma-z)^k/k!$ 的绝对收敛性。 [Lean 源码 · 差商延拓与泰勒级数](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=82#L75)

### L88 IsPolar.landau

从非负密度、收敛横坐标到留数消失的完整证明见正文。 [自然语言证明](/proof/grh#landau-%E5%BC%95%E7%90%86%E7%9A%84%E8%AF%81%E6%98%8E) · [Lean 源码](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=136#L88)
