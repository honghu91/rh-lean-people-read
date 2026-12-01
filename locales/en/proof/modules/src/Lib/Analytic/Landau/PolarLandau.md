# Polarity conditions, logarithmic derivatives, and Landau's lemma

Write $\chi$ for a Dirichlet character modulo $N$, $\chi_d(n)=(n/d)$ for the quadratic character modulo the prime $d$, and $\widetilde L(s,\chi)$ for the entire normalization of the $L$-function. We take $N\ge1$ when proving analytic properties in $s$. [Definition of the entire normalization](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean#l31-entirel)

## Quadratic twists

### L20 quadTwist_apply

**Proposition.** For every integer $n$, $\operatorname{quadTwist}(\chi,d)(n)=\chi(n)(n/d)$.

**Proof.** The definition first lifts $\chi$ and the quadratic character modulo $d$ to modulus $Nd$, then multiplies them pointwise. At a unit modulo $Nd$, the lifts take the values of the original characters modulo $N$ and $d$, respectively. If $n$ fails to be a unit modulo $Nd$, it fails to be a unit modulo $N$ or $d$, and both sides vanish. The value of the quadratic character modulo $d$ at an integer $n$ is the Legendre symbol. [Definition of the twist as a product of lifts](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean#l26-quadtwist) · [Lean source · Pointwise identity on the integers](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=22#L18)

### L26 quadTwist_ne_one

**Proposition.** If $d$ is an odd prime and $(d,N)=1$, the quadratic twist is nonprincipal.

**Proof.** Choose a quadratic nonresidue $u$ modulo $d$. The Chinese remainder theorem gives an $n$ satisfying $n\equiv1\pmod N$ and $n\equiv u\pmod d$. It is a unit modulo $Nd$. At this unit the twist takes the value $1\cdot(-1)=-1$, while the principal character takes the value $1$. [Lean source · Choosing a nonresidue and applying the Chinese remainder theorem](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=29#L24)

## Laplace transforms

### L34 IsPolar

**Definition.** `IsPolar(E,r)` requires the real-valued function $E$ to be measurable and a constant $C$ and a complex meromorphic function $\Phi$ to satisfy

$$
|E(v)|\le Ce^v\quad(v\ge0),\qquad
\Phi(s)=\int_0^\infty E(v)e^{(1-s)v}\,dv\quad(\operatorname{Re}s>2).
$$

The function $(s-1)\Phi(s)$ must be analytic in a neighborhood of each point of the closed half-plane $\operatorname{Re}s\ge1$. At each point with $\operatorname{Re}\rho>0$, the punctured limit $\lim_{s\to\rho}(s-\rho)\Phi(s)$ must exist and equal $r(\rho)$. Thus any poles in the open right half-plane are at most simple, and $r$ gives the residues. The product vanishes at $s=1$, so analyticity of the product also gives a holomorphic extension of $\Phi$ at $1$. [Lean source · Full definition](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=36#L31)

### L40 integrableOn_laplace_of_abs_le

**Proposition.** If $E$ is measurable and $|E(v)|\le Ce^v$ for $v\ge0$, then $E(v)e^{(1-s)v}$ is absolutely integrable on $v>0$ whenever $\operatorname{Re}s>2$.

**Proof.** Taking the complex modulus gives $|E(v)e^{(1-s)v}|\le C e^{-(\operatorname{Re}s-2)v}$. The exponential decay rate is positive, so the right-hand side has integral $C/(\operatorname{Re}s-2)$. Apply the integrable majorant criterion to the measurable integrand. [Lean source · Domination by an integrable exponential](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=43#L40)

### L47 laplace_pow

**Proposition.** If $k\ge0$ is an integer and $\operatorname{Re}s>0$, then $\int_0^\infty t^k e^{-st}\,dt=k!/s^{k+1}$.

**Proof.** Start from $\int_0^\infty e^{-st}\,dt=1/s$. For a fixed $s$ choose a small neighborhood in which the real part is greater than some $c>0$. In this neighborhood, $t^k e^{-ct}$ dominates the integrand at the highest derivative order. Lower derivative orders have integrable majorants of the same form. Differentiate both sides $k$ times and multiply by $(-1)^k$. The left side becomes the desired integral and the right side becomes $k!/s^{k+1}$. [Lean source · Higher derivatives of the Laplace transform](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=50#L45)

## Entire normalization and residues

### L52 analyticAt_entireL

**Proposition.** $\widetilde L(s,\chi)$ is analytic at every complex $s$.

**Proof.** Distinguish the cases according to whether $\chi$ is principal. In the principal case, Mathlib's `differentiable_LFunctionTrivChar₁` gives differentiability of the entire normalization on the whole complex plane. In the nonprincipal case, `differentiable_LFunction` gives differentiability of the ordinary $L$-function. A complex-differentiable function on an open set is analytic. [Lean source · Splitting into cases by character](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=53#L52) · [Mathlib source · Differentiability of the entire normalization for the principal character](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/LSeries/DirichletContinuation.lean#L341-L358) · [Mathlib source · Differentiability for nonprincipal characters](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/LSeries/DirichletContinuation.lean#L97-L101)

### L55 entireL_ne_zero

**Proposition.** If $\operatorname{Re}s\ge1$, then $\widetilde L(s,\chi)\ne0$.

**Proof.** For a nonprincipal character, apply Mathlib's `LFunction_ne_zero_of_one_le_re` directly. For a principal character and $s\ne1$, the same theorem gives $L(s,\chi)\ne0$, and multiplying by $s-1$ preserves nonvanishing. For a principal character and $s=1$, apply `LFunctionTrivChar₁_apply_one_ne_zero`, which gives nonvanishing of the entire normalization at that point. [Lean source · The three cases](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=56#L55) · [Mathlib source · Nonvanishing in the closed half-plane](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/LSeries/Nonvanishing.lean#L394-L402) · [Mathlib source · Nonvanishing of the entire normalization at 1](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/LSeries/DirichletContinuation.lean#L339-L345)

### L58 LSeriesHasSum_mul_vonMangoldt

**Proposition.** For $\operatorname{Re}s>1$,

$$
\sum_{n\ge1}\frac{\chi(n)\Lambda(n)}{n^s}
=\frac{\mathbf1_{\chi=1}}{s-1}
-\frac{\widetilde L'(s,\chi)}{\widetilde L(s,\chi)}.
$$

**Proof.** The absolute values are bounded by $\Lambda(n)n^{-\operatorname{Re}s}\le(\log n)n^{-\operatorname{Re}s}$, so the series converges absolutely. The von Mangoldt series identity identifies the left-hand side with $-L'(s,\chi)/L(s,\chi)$. If $\chi$ is nonprincipal, then $\widetilde L=L$. If $\chi$ is principal, then $\widetilde L=(s-1)L$. The logarithmic derivative gains a term $1/(s-1)$, which gives the claim after rearranging. All denominators are nonzero in the indicated open half-plane. [Lean source · The von Mangoldt series and the correction for the entire normalization](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=62#L58)

### L64 tendsto_sub_mul_logDeriv_entireL

**Proposition.** Let $m$ be the order of vanishing of $\widetilde L(\,\cdot\,,\chi)$ at $\rho$. Then $m=0$ if and only if $\widetilde L(\rho,\chi)\ne0$, and

$$
\lim_{s\to\rho,\ s\ne\rho}(s-\rho)
\frac{\widetilde L'(s,\chi)}{\widetilde L(s,\chi)}=m.
$$

**Proof.** Nonvanishing at $1$ shows that the function is nonzero as an entire function. In a neighborhood of $\rho$ write $\widetilde L(s,\chi)=(s-\rho)^m g(s)$ with $g$ analytic and $g(\rho)\ne0$. Evaluating at $s=\rho$ gives the equivalence with order zero. In the punctured neighborhood, multiply the logarithmic derivative by $s-\rho$ to obtain $m+(s-\rho)g'(s)/g(s)$. The second term tends to zero. [Lean source · Local factorization and passage to the limit](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=73#L64)

### L78 summable_taylor_of_removable

**Proposition.** Suppose $g(s)=(s-a)\Psi(s)$ is analytic in an open disc centered at $z$ that contains $a$ and $\sigma$, with $a\ne z$. The Taylor series of $\Psi$ at $z$ converges at $\sigma$.

**Proof.** The definition of the product gives $g(a)=0$. Thus $g(s)/(s-a)$ extends at $a$ to a function $h$ analytic on the whole disc. For $s\ne a$, one has $h(s)=\Psi(s)$, so all derivatives of the two functions at $z$ agree. Taylor convergence for a holomorphic function on its open disc, applied to $h$ at the point $\sigma$, gives absolute convergence of $\sum_{k\ge0}\Psi^{(k)}(z)(\sigma-z)^k/k!$. [Lean source · Extension of the divided difference and the Taylor series](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=82#L75)

### L88 IsPolar.landau

The main text gives the complete proof, from constructing a nonnegative density and identifying the abscissa of convergence to showing that the residues vanish. [Natural-language proof](/proof/grh#landau-%E5%BC%95%E7%90%86%E7%9A%84%E8%AF%81%E6%98%8E) · [Lean source](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=136#L88)
