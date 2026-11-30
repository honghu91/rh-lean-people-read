# 高斯 theta 级数的 Mellin 变换和反演

## 核、级数和积分的定义

### L16 gaussianMonomial

对 $j\in\{0,1\}$，取 $g_j(t)=t^j e^{-\pi t^2}$。$j=0$ 为偶高斯核，$j=1$ 为乘上一次项后的奇核。 [Lean 源码 · 定义两种高斯核](/?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean&view=source&end=16#L15)

### L19 gaussianTheta

对复数系数列 $c$，将正整数 $n$ 对应的核值 $g_j(nt)$ 乘上 $c(n)$ 后求和，得到 $\Theta_c(t)=\sum_{n\ge1}c(n)g_j(nt)$。 [Lean 源码 · 按正整数求和](/?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean&view=source&end=19#L18)

### L23 thetaTailIntegral

对给定的截断点 $r$，记 $I_r(c)=\int_{t>r}|\Theta_c(t)|\,dt/\sqrt t$，即取 theta 级数的模后用 $t^{-1/2}$ 加权得到的尾积分。 [Lean 源码 · 尾积分的区间与权](/?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean&view=source&end=23#L21)

### L27 gaussianMellin

定义 $\Gamma_j(s)=\mathcal M g_j(s)=\int_0^\infty g_j(t)t^{s-1}\,dt$，其中 $t^{s-1}=\exp((s-1)\log t)$。下文将用换元将它写成通常的 Gamma 函数。 [Lean 源码 · 高斯核的 Mellin 变换](/?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean&view=source&end=27#L25)

## 绝对收敛和解析性

### L33 mellin_differentiableOn_and_bounded

**命题。** 若 $f$ 几乎处处强可测，且 $|f(t)|\le D e^{-t}$ 对 $t>0$ 成立，则 $\mathcal M f$ 在 $\operatorname{Re}s>0$ 全纯，且在 $\tfrac12\le\operatorname{Re}s\le2$ 上一致有界。

**证明。** 在右半平面的任一紧邻域，令 $0<a\le\operatorname{Re}s\le b$。在 $0<t\le1$ 上，$|f(t)t^{s-1}|\le D t^{a-1}e^{-t}$，而在 $t\ge1$ 上可用 $D t^{b-1}e^{-t}$。乘上任意有限次幂的 $|\log t|$ 后仍可积。由支配下的积分求导，$\mathcal M f$ 全纯。取 $a=\tfrac12$、$b=2$，无求导时两个控制量的积分之和就是一致界。 [Lean 源码 · Mellin 变换的可微性和端点指数控制](/?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean&view=source&end=43#L31)

### L45 norm_gaussianMonomial_le

对 $t\ge0$，由 $j\le1$ 得 $t^j\le1+t\le e^t$。由 $\pi>3$ 与 $3t-3t^2=\tfrac34-3(t-\tfrac12)^2$，有 $|g_j(t)|\le e^{t-3t^2}\le e^{3/4}e^{-2t}\le3e^{-2t}$。 [Lean 源码 · 配平方与指数估计](/?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean&view=source&end=48#L45)

### L52 summable_and_norm_gaussianTheta_le

若 $t>0$ 且 $|c(n)|\le1$，则 theta 级数由几何级数 $\sum_{n\ge1}3e^{-2nt}$ 绝对控制。其和为 $3e^{-t}/(e^t-e^{-t})\le3e^{-t}/t$，因为 $e^t\ge1+t$ 且 $e^{-t}\le1$。这给出绝对收敛及 $|\Theta_c(t)|\le3e^{-t}/t$。 [Lean 源码 · 几何级数控制](/?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean&view=source&end=59#L50)

### L62 gaussianMellin_eq

设 $\operatorname{Re}s>0$。在 $\Gamma_j(s)=\int_0^\infty t^{s+j-1}e^{-\pi t^2}\,dt$ 中取 $u=\pi t^2$，变换后被积函数为 $\tfrac12\pi^{-(s+j)/2}u^{(s+j)/2-1}e^{-u}$。按 Gamma 函数的积分定义，

$$
\Gamma_j(s)=\frac12\pi^{-(s+j)/2}\Gamma\left(\frac{s+j}{2}\right).
$$

[Lean 源码 · 高斯积分与实 Gamma 因子](/?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean&view=source&end=65#L61)

### L69 mellin_gaussianTheta

设 $|c(n)|\le1$、$\sigma=\operatorname{Re}s>1$。取 $u=nt$，第 $n$ 项的绝对值积分至多为 $n^{-\sigma}\int_0^\infty u^{\sigma-1}|g_j(u)|\,du$，对 $n$ 求和有限。因此可将和移到积分外。在每一项作同样的换元，得到 $\mathcal M\Theta_c(s)=\Gamma_j(s)\sum_{n\ge1}c(n)n^{-s}$。 [Lean 源码 · 绝对收敛、换元与 Dirichlet 级数](/?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean&view=source&end=78#L67)

### L99 gaussianMellin_differentiableOn_and_bdd

由 $|g_j(t)|\le3e^{-2t}\le3e^{-t}$ 和 $g_j$ 的连续性，把 Mellin 变换引理用于 $f=g_j$ 即得 $\Gamma_j$ 在 $\operatorname{Re}s>0$ 全纯，且在 $\tfrac12\le\operatorname{Re}s\le2$ 上一致有界。 [使用的引理](#l33-mellin_differentiableon_and_bounded) · [Lean 源码 · 代入高斯函数](/?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean&view=source&end=101#L99)

### L105 exists_pos_le_norm_gaussianMellin

设 $K$ 为 $\operatorname{Re}s>0$ 内的紧集。由 Gamma 积分公式及 $\Gamma$ 在实部为正时非零，$|\Gamma_j|$ 在 $K$ 上连续且处处为正。若 $K$ 非空，它在 $K$ 上取得正的最小值；空集上任取正下界。 [公式](#l62-gaussianmellin_eq) · [Lean 源码 · 紧性与 Gamma 函数非零](/?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean&view=source&end=108#L103)

## Poisson 求和与特征标的 theta 级数

### L83 two_mul_gaussianTheta

设 $\Phi$ 定义在 $\mathbb Z/q\mathbb Z$ 上，$\Phi(0)=0$ 且 $\Phi(-a)=(-1)^j\Phi(a)$。若 $\sum_{n\in\mathbb Z}\Phi(n)g_j(nt)$ 收敛到 $S$，在这无条件收敛的和中把 $n$ 与 $-n$ 配对。因 $g_j(-x)=(-1)^jg_j(x)$，每对相加得到两倍的正整数项。零项为零，故 $S=2\Theta_\Phi(t)$。 [Lean 源码 · 整数和的正负配对](/?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean&view=source&end=86#L80)

### L90 poisson_summation_gaussianMonomial

设 $t>0$、$a\in\mathbb R$。两边均由高斯衰减而绝对收敛，并满足

$$
\sum_{n\in\mathbb Z} e^{2\pi ian}g_j(n/t)
= i^j t\sum_{n\in\mathbb Z}g_j((n+a)t).
$$

当 $j=0$，对 $x\mapsto e^{-\pi t^2 x^2}$ 作 Poisson 求和。其傅里叶变换为 $t^{-1}e^{-\pi (x/t)^2}$，平移 $a$ 在 Fourier 系数中给出 $e^{2\pi ian}$。当 $j=1$，对 $j=0$ 的等式关于 $a$ 求导。高斯衰减使原级数及导数在 $a$ 的每个紧区间上一致收敛。左边求导得到 $2\pi i t$ 乘以所求左边，右边得到 $-2\pi t^2\sum_n g_1((n+a)t)$，相除即得。Lean 分别引用偶核和奇核的现成函数方程。 [Lean 源码 · Poisson 核与偶、奇函数方程](/?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean&view=source&end=97#L88)

以下设 $q\ge1$，$\chi$ 是模 $q$ 的非主特征标，$\chi(-1)=(-1)^j$。定义归一化的逆离散傅里叶变换

$$
\phi(n)=\frac1q\sum_{a\bmod q}\chi(a)e^{2\pi ian/q}.
$$

### L118 gaussianTheta_poisson_summation

**命题。** 对 $t>0$，$t\,|\Theta_\chi(t)|=|\Theta_\phi(1/(qt))|$。

**证明。** 将 $\sum_{m\in\mathbb Z}\chi(m)g_j(mt)$ 按剩余类 $m=a+qn$ 分组。对每个 $a$ 把 Poisson 公式用于参数 $qt$ 和平移 $a/q$，再乘以 $\chi(a)$、对 $a$ 求和并除以 $q$。结果为

$$
\sum_{n\in\mathbb Z}\phi(n)g_j(n/(qt))
= i^j t\sum_{m\in\mathbb Z}\chi(m)g_j(mt).
$$

非主性给出 $\sum_a\chi(a)=0$，所以 $\phi(0)=0$。在 $\phi(-n)$ 中把 $a$ 换成 $-a$，得到 $\phi(-n)=(-1)^j\phi(n)$。$\chi$ 也在零点取零并有同样奇偶性。将两边换成两倍的正整数和，再取绝对值即得。 [Lean 源码 · 按剩余类求和及变换后的奇偶性](/?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean&view=source&end=133#L114)

### L139 norm_gaussianTheta_functional_equation

若 $\chi$ 还是本原特征标，Gauss 和公式给出 $\phi(n)=q^{-1}\tau(\chi)\overline{\chi(n)}$，且 $|\tau(\chi)|=\sqrt q$。因为 $g_j$ 取实值，代入 theta 级数得到 $|\Theta_\phi(u)|=q^{-1/2}|\Theta_\chi(u)|$。结合上一条，在 $t>0$ 得

$$
\sqrt q\,t\,|\Theta_\chi(t)|=|\Theta_\chi(1/(qt))|.
$$

[Lean 源码 · Gauss 和公式和 theta 函数方程](/?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean&view=source&end=143#L135) · [本原特征标 Gauss 和的证明](/proof/notes?file=src%2FLib%2FAnalytic%2FPolyaVinogradov%2FPolyaVinogradov.lean#l21-norm_gausssum_of_isprimitive)

### L147 norm_gaussianTheta_char_le

若 $t\ge1$，直接用 $|\Theta_\chi(t)|\le3e^{-t}/t\le3qe^{1-t}$。若 $0<t\le1$，由定义有 $|\phi(n)|\le q^{-1}\sum_a|\chi(a)|\le1$。以 $u=1/(qt)$ 应用高斯级数界和 Poisson 公式，

$$
t|\Theta_\chi(t)|=|\Theta_\phi(u)|\le 3e^{-u}/u\le3qt.
$$

除以 $t$，并用 $e^{1-t}\ge1$，也得到 $|\Theta_\chi(t)|\le3qe^{1-t}$。 [Lean 源码 · 按 $t$ 与 $1$ 的大小分情况](/?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean&view=source&end=154#L145)

### L158 mellin_gaussianTheta_char

由上一条及 Mellin 变换引理，$\mathcal M\Theta_\chi$ 在 $\operatorname{Re}s>0$ 全纯。因 $\chi$ 非主，$\Gamma_j(s)L(s,\chi)$ 也在该半平面全纯。逐项变换给出两函数在 $\operatorname{Re}s>1$ 相等；右半平面连通，由恒等定理，两函数在 $\operatorname{Re}s>0$ 上相等。 [Lean 源码 · Mellin 逐项公式及全纯恒等定理](/?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean&view=source&end=164#L156) · [Mathlib 源码 · 非主 $L$ 函数的可微性](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/LSeries/DirichletContinuation.lean#L97-L101)

### L168 thetaTailIntegral_zero_le_two_mul

再设 $\chi$ 本原、$T>0$ 且 $q\le T^2$。由 theta 函数方程，在 $0<t<1/T$ 作换元 $u=1/(qt)$。因为 $|dt|=du/(qu^2)$，

$$
\frac{|\Theta_\chi(t)|}{\sqrt t}\,|dt|
=\frac{|\Theta_\chi(u)|}{\sqrt q\,t^{3/2}}\frac{du}{qu^2}
=\frac{|\Theta_\chi(u)|}{\sqrt u}\,du .
$$

于是从 $0$ 到 $1/T$ 的积分等于从 $T/q$ 到无穷的积分。$T/q\ge1/T$，故这一段至多为 $I_{1/T}(\chi)$。两个尾积分均因指数衰减而有限。加上原积分的 $t>1/T$ 部分，即 $I_0(\chi)\le2I_{1/T}(\chi)$。 [Lean 源码 · 小尺度换元及区间包含](/?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean&view=source&end=178#L166)
