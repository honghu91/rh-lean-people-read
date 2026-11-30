# 素数余项及其积分变换

以下 $d$ 是素数，$\chi_d$ 为其 Legendre 特征标，$\Lambda$ 为 von Mangoldt 函数。使用特征标平均时取 $M\ge1$。

## 定义与基本界

### L25 lambdaClass

设 $\lambda_{d,M}(n)=\mathbf1_{n\equiv1\ (M)}\Lambda(n)(1-\chi_d(n))$。同余指标、von Mangoldt 权重和二次特征标因子分别控制剩余类、素数幂及分裂条件。 [Lean 源码 · 取值定义](/?file=src%2FNew%2FEndgame%2FPrimeError.lean&view=source&end=25#L23)

### L29 lambdaSum

对非负整数 $r$ 和实数 $y>0$，记 $S_r(y)=y^{-r}\sum_{1\le n\le y}\lambda_{d,M}(n)n^{r-1}$。求和上界取 $\lfloor y\rfloor$。特别地，$S_0$ 是以 $1/n$ 为权的和，$S_1$ 是以 $1/y$ 为统一权的和。 [Lean 源码 · `lambdaSum`](/?file=src%2FNew%2FEndgame%2FPrimeError.lean&view=source&end=29#L27)

### L33 logDerivMean

若 $\xi_d$ 为 $\xi$ 的二次扭转，记

$$
G_{d,M}(s)=\frac{1}{\varphi(M)}
\left[\sum_{\xi\bmod M}
\left(\frac{\widetilde L'(s,\xi_d)}{\widetilde L(s,\xi_d)}
-\frac{\widetilde L'(s,\xi)}{\widetilde L(s,\xi)}\right)-1\right].
$$

这就是下文扣除常数、并表达积分变换所用的函数。 [Lean 源码 · `logDerivMean`](/?file=src%2FNew%2FEndgame%2FPrimeError.lean&view=source&end=34#L31)

### L38 primeError

对 $x>0$ 令 $\kappa_{d,M}=\operatorname{Re}G_{d,M}(1)$。余项的定义为 $R_{d,M}(x)=S_0(x)-S_1(x)-\log x/\varphi(M)-\kappa_{d,M}$。前两项合在一起就是权核 $1/n-1/x$ 的平滑素数幂和。 [Lean 源码 · `primeError`](/?file=src%2FNew%2FEndgame%2FPrimeError.lean&view=source&end=39#L36)

### L41 lambdaClass_nonneg_and_abs_le

**命题。** 对每个非负整数 $n$，$0\le\lambda_{d,M}(n)$ 且 $|\lambda_{d,M}(n)|\le2n$。

**证明。** 若同余指标为零，所求量为零。其余情形下 $1-\chi_d(n)\in\{0,1,2\}$，且 $\Lambda(n)\ge0$。对 $n\ge1$，$\Lambda(n)\le\log n\le n$。$n=0$ 时 von Mangoldt 函数取零。合并即得。 [Lean 源码 · 非负性与绝对值界](/?file=src%2FNew%2FEndgame%2FPrimeError.lean&view=source&end=43#L41)

### L45 abs_lambdaSum_exp_le

**命题。** 对每个非负整数 $r$ 和实数 $v$，$|S_r(e^v)|\le2e^v$。

**证明。** 令 $y=e^v>0$。每项满足 $|\lambda_{d,M}(n)/n|\le2$，且 $n^r/y^r\le1$，因为 $1\le n\le y$。因此标准化后每项绝对值至多为 $2$。项数至多为 $\lfloor y\rfloor\le y$，结论成立。 [Lean 源码 · 逐项界与项数](/?file=src%2FNew%2FEndgame%2FPrimeError.lean&view=source&end=48#L45)

## 常数和正部核

### L52 re_logDerivMean_one

**命题。** $\operatorname{Re}G_{d,1}(1)=-1-\mathrm{chowlaSelbergConst}(d)$。

**证明。** 模 $1$ 只有主特征标，整化函数为在 $1$ 全纯延拓的 $\zeta_1(s)=(s-1)\zeta(s)$。由 $\zeta(s)=1/(s-1)+\gamma+O(s-1)$ 得 $\zeta_1(1)=1$、$\zeta'_1(1)=\gamma$，故其对数导数在 $1$ 的实部为 $\gamma$。模 $1$ 的二次扭转正是 `chowlaSelbergConst` 定义里用的特征标。将 $G_{d,1}$ 的唯一一项展开，得到

$$
\operatorname{Re}G_{d,1}(1)
=\operatorname{Re}\frac{\widetilde L'(1,\chi_d)}{\widetilde L(1,\chi_d)}
-\gamma-1.
$$

代入 `chowlaSelbergConst` 的定义即可。 [常数的定义](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean#l35-chowlaselbergconst) · [Lean 源码 · 在模 1 展开平均](/?file=src%2FNew%2FEndgame%2FPrimeError.lean&view=source&end=54#L50)

### L60 primeError_eq_sum

**命题。** 若 $A$ 为整数且 $0<z\le A$，则

$$
R_{d,M}(z)+\frac{\log z}{\varphi(M)}+\kappa_{d,M}
=\frac1A\sum_{1\le n\le A}\lambda_{d,M}(n)(A/n-A/z)_+ .
$$

**证明。** 对 $n\le z$，核 $A/n-A/z$ 非负，除以 $A$ 就是 $1/n-1/z$。对 $z<n\le A$，正部为零。将和式按这两段拆开，再代入 $S_0(z)-S_1(z)$ 的定义即得。 [Lean 源码 · 正部按截断点分段](/?file=src%2FNew%2FEndgame%2FPrimeError.lean&view=source&end=64#L58)

## 极性条件

### L69 isPolar_primeError

完整证明见正文的积分变换一节，其中写出特征标展开、平滑核的积分、$s=1$ 的可去性以及零点重数给出的留数公式。 [自然语言证明](/proof/grh#%E7%A7%AF%E5%88%86%E5%8F%98%E6%8D%A2%E4%B8%8E%E9%9B%B6%E7%82%B9%E9%87%8D%E6%95%B0) · [Lean 源码](/?file=src%2FNew%2FEndgame%2FPrimeError.lean&view=source&end=111#L69)
