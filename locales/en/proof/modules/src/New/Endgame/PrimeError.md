# The prime-counting remainder and its integral transform

Here $d$ is a prime, $\chi_d$ is its Legendre character, and $\Lambda$ is the von Mangoldt function. We take $M\ge1$ when averaging over characters.

## Definitions and basic bounds

### L25 lambdaClass

Set $\lambda_{d,M}(n)=\mathbf1_{n\equiv1\ (M)}\Lambda(n)(1-\chi_d(n))$. The congruence indicator selects the residue class, the von Mangoldt weight restricts the support to prime powers, and the quadratic character factor accounts for splitting. [Lean source · Pointwise definition](/?file=src%2FNew%2FEndgame%2FPrimeError.lean&view=source&end=25#L23)

### L29 lambdaSum

For a nonnegative integer $r$ and a real $y>0$, write $S_r(y)=y^{-r}\sum_{1\le n\le y}\lambda_{d,M}(n)n^{r-1}$. The upper summation limit is $\lfloor y\rfloor$. In particular, $S_0$ uses the weight $1/n$, and $S_1$ uses the constant weight $1/y$. [Lean source · `lambdaSum`](/?file=src%2FNew%2FEndgame%2FPrimeError.lean&view=source&end=29#L27)

### L33 logDerivMean

When $\xi_d$ is the quadratic twist of $\xi$, define

$$
G_{d,M}(s)=\frac{1}{\varphi(M)}
\left[\sum_{\xi\bmod M}
\left(\frac{\widetilde L'(s,\xi_d)}{\widetilde L(s,\xi_d)}
-\frac{\widetilde L'(s,\xi)}{\widetilde L(s,\xi)}\right)-1\right].
$$

This function determines the constant to subtract below and expresses the integral transform. [Lean source · `logDerivMean`](/?file=src%2FNew%2FEndgame%2FPrimeError.lean&view=source&end=34#L31)

### L38 primeError

For $x>0$, put $\kappa_{d,M}=\operatorname{Re}G_{d,M}(1)$. Define the remainder by $R_{d,M}(x)=S_0(x)-S_1(x)-\log x/\varphi(M)-\kappa_{d,M}$. The first two terms combine into a smoothed sum over prime powers with kernel $1/n-1/x$. [Lean source · `primeError`](/?file=src%2FNew%2FEndgame%2FPrimeError.lean&view=source&end=39#L36)

### L41 lambdaClass_nonneg_and_abs_le

**Proposition.** For every nonnegative integer $n$, one has $0\le\lambda_{d,M}(n)$ and $|\lambda_{d,M}(n)|\le2n$.

**Proof.** If the congruence indicator is zero, the weight vanishes. In the remaining cases $1-\chi_d(n)\in\{0,1,2\}$ and $\Lambda(n)\ge0$. For $n\ge1$ we have $\Lambda(n)\le\log n\le n$. At $n=0$ the von Mangoldt function vanishes. Together these facts give both bounds. [Lean source · Nonnegativity and the absolute value bound](/?file=src%2FNew%2FEndgame%2FPrimeError.lean&view=source&end=43#L41)

### L45 abs_lambdaSum_exp_le

**Proposition.** For every nonnegative integer $r$ and real $v$, one has $|S_r(e^v)|\le2e^v$.

**Proof.** Set $y=e^v>0$. Each summand satisfies $|\lambda_{d,M}(n)/n|\le2$ and $n^r/y^r\le1$, since $1\le n\le y$. Each normalized summand thus has absolute value at most $2$. There are at most $\lfloor y\rfloor\le y$ summands, giving the bound. [Lean source · Bounding the terms and counting them](/?file=src%2FNew%2FEndgame%2FPrimeError.lean&view=source&end=48#L45)

## The constant and the positive-part kernel

### L52 re_logDerivMean_one

**Proposition.** $\operatorname{Re}G_{d,1}(1)=-1-\mathrm{chowlaSelbergConst}(d)$.

**Proof.** The principal character is the only character modulo $1$. Its entire normalization is $\zeta_1(s)=(s-1)\zeta(s)$, extended holomorphically at $1$. The expansion $\zeta(s)=1/(s-1)+\gamma+O(s-1)$ gives $\zeta_1(1)=1$ and $\zeta'_1(1)=\gamma$, so the real part of its logarithmic derivative at $1$ is $\gamma$. The quadratic twist at modulus $1$ is precisely the character used to define `chowlaSelbergConst`. Expanding the only summand of $G_{d,1}$ gives

$$
\operatorname{Re}G_{d,1}(1)
=\operatorname{Re}\frac{\widetilde L'(1,\chi_d)}{\widetilde L(1,\chi_d)}
-\gamma-1.
$$

Substitute the definition of `chowlaSelbergConst` to obtain the claim. [Definition of the constant](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean#l35-chowlaselbergconst) · [Lean source · Expanding the average at modulus 1](/?file=src%2FNew%2FEndgame%2FPrimeError.lean&view=source&end=54#L50)

### L60 primeError_eq_sum

**Proposition.** If $A$ is an integer and $0<z\le A$, then

$$
R_{d,M}(z)+\frac{\log z}{\varphi(M)}+\kappa_{d,M}
=\frac1A\sum_{1\le n\le A}\lambda_{d,M}(n)(A/n-A/z)_+ .
$$

**Proof.** For $n\le z$, the kernel $A/n-A/z$ is nonnegative and dividing it by $A$ gives $1/n-1/z$. For $z<n\le A$, the positive part vanishes. Split the sum into these two ranges and substitute the definition of $S_0(z)-S_1(z)$. [Lean source · Splitting the positive part at the cutoff](/?file=src%2FNew%2FEndgame%2FPrimeError.lean&view=source&end=64#L58)

## Polarity conditions

### L69 isPolar_primeError

The complete proof is in the integral-transform section of the main text. It expands the character average, integrates the smoothing kernel, removes the singularity at $s=1$, and obtains the residue formula from the zero multiplicities. [Natural-language proof](/proof/grh#%E7%A7%AF%E5%88%86%E5%8F%98%E6%8D%A2%E4%B8%8E%E9%9B%B6%E7%82%B9%E9%87%8D%E6%95%B0) · [Lean source](/?file=src%2FNew%2FEndgame%2FPrimeError.lean&view=source&end=111#L69)
