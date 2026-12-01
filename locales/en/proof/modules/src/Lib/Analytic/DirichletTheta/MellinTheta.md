# Mellin transforms and inversion formulas for Gaussian theta series

## Kernels, series, and integrals

### L16 gaussianMonomial

For $j\in\{0,1\}$, put $g_j(t)=t^j e^{-\pi t^2}$. The case $j=0$ gives the even Gaussian kernel. The case $j=1$ gives the odd kernel by multiplication by the linear factor. [Lean source · The two Gaussian kernels](/?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean&view=source&end=16#L15)

### L19 gaussianTheta

For a sequence $c$ of complex coefficients, multiply the kernel value $g_j(nt)$ for each positive integer $n$ by $c(n)$ and sum to obtain $\Theta_c(t)=\sum_{n\ge1}c(n)g_j(nt)$. [Lean source · Sum over the positive integers](/?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean&view=source&end=19#L18)

### L23 thetaTailIntegral

At a cutoff $r$, write $I_r(c)=\int_{t>r}|\Theta_c(t)|\,dt/\sqrt t$ for the tail integral of the absolute value of the theta series with weight $t^{-1/2}$. [Lean source · Domain and weight of the tail integral](/?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean&view=source&end=23#L21)

### L27 gaussianMellin

Define $\Gamma_j(s)=\mathcal M g_j(s)=\int_0^\infty g_j(t)t^{s-1}\,dt$, with $t^{s-1}=\exp((s-1)\log t)$. A change of variables below expresses this in terms of the usual gamma function. [Lean source · Mellin transform of the Gaussian kernel](/?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean&view=source&end=27#L25)

## Absolute convergence and analyticity

### L33 mellin_differentiableOn_and_bounded

**Proposition.** Suppose $f$ is almost everywhere strongly measurable and $|f(t)|\le D e^{-t}$ for $t>0$. Its Mellin transform $\mathcal M f$ is holomorphic for $\operatorname{Re}s>0$ and uniformly bounded on $\tfrac12\le\operatorname{Re}s\le2$.

**Proof.** On a compact neighborhood in the right half-plane, take bounds $0<a\le\operatorname{Re}s\le b$. For $0<t\le1$ we have $|f(t)t^{s-1}|\le D t^{a-1}e^{-t}$, and for $t\ge1$ we use $D t^{b-1}e^{-t}$. These bounds are integrable even after multiplication by any fixed nonnegative integer power of $|\log t|$. Differentiation under the integral using these majorants gives holomorphy of $\mathcal M f$. With $a=\tfrac12$ and $b=2$, the sum of the integrals of the two undifferentiated majorants is a uniform bound. [Lean source · Differentiability of the Mellin transform and bounds using the endpoint exponents](/?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean&view=source&end=43#L31)

### L45 norm_gaussianMonomial_le

For $t\ge0$, the condition $j\le1$ gives $t^j\le1+t\le e^t$. Since $\pi>3$ and $3t-3t^2=\tfrac34-3(t-\tfrac12)^2$, we have $|g_j(t)|\le e^{t-3t^2}\le e^{3/4}e^{-2t}\le3e^{-2t}$. [Lean source · Complete the square and bound the exponential](/?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean&view=source&end=48#L45)

### L52 summable_and_norm_gaussianTheta_le

If $t>0$ and $|c(n)|\le1$, the series of absolute values is bounded by the geometric series $\sum_{n\ge1}3e^{-2nt}$. Its sum is $3e^{-t}/(e^t-e^{-t})\le3e^{-t}/t$, since $e^t\ge1+t$ and $e^{-t}\le1$. This proves absolute convergence and the bound $|\Theta_c(t)|\le3e^{-t}/t$. [Lean source · Geometric series bound](/?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean&view=source&end=59#L50)

### L62 gaussianMellin_eq

Assume $\operatorname{Re}s>0$. Substitute $u=\pi t^2$ in $\Gamma_j(s)=\int_0^\infty t^{s+j-1}e^{-\pi t^2}\,dt$. The transformed integrand is $\tfrac12\pi^{-(s+j)/2}u^{(s+j)/2-1}e^{-u}$. The integral definition of the gamma function gives

$$
\Gamma_j(s)=\frac12\pi^{-(s+j)/2}\Gamma\left(\frac{s+j}{2}\right).
$$

[Lean source · Gaussian integral and the real gamma factor](/?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean&view=source&end=65#L61)

### L69 mellin_gaussianTheta

Suppose $|c(n)|\le1$ and $\sigma=\operatorname{Re}s>1$. Substitute $u=nt$. The integral of the absolute value of term $n$ is bounded by $n^{-\sigma}\int_0^\infty u^{\sigma-1}|g_j(u)|\,du$, and the sum of these bounds over $n$ is finite. This justifies interchanging the sum and integral. The same substitution in each term gives $\mathcal M\Theta_c(s)=\Gamma_j(s)\sum_{n\ge1}c(n)n^{-s}$. [Lean source · Absolute convergence, substitution, and the Dirichlet series](/?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean&view=source&end=78#L67)

### L99 gaussianMellin_differentiableOn_and_bdd

By $|g_j(t)|\le3e^{-2t}\le3e^{-t}$ and continuity of $g_j$, apply the Mellin transform lemma to $f=g_j$. Thus $\Gamma_j$ is holomorphic for $\operatorname{Re}s>0$ and uniformly bounded on $\tfrac12\le\operatorname{Re}s\le2$. [Mellin transform lemma](#l33-mellin_differentiableon_and_bounded) · [Lean source · Apply the lemma to the Gaussian kernel](/?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean&view=source&end=101#L99)

### L105 exists_pos_le_norm_gaussianMellin

Let $K$ be a compact subset of $\operatorname{Re}s>0$. By the gamma integral formula and nonvanishing of $\Gamma$ for positive real part, $|\Gamma_j|$ is continuous and strictly positive on $K$. If $K$ is nonempty, the function attains a positive minimum on $K$. For the empty set, any positive lower bound works. [Formula for the gamma factor](#l62-gaussianmellin_eq) · [Lean source · Compactness and nonvanishing of the gamma function](/?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean&view=source&end=108#L103)

## Poisson summation and character theta series

### L83 two_mul_gaussianTheta

Let $\Phi$ be defined on $\mathbb Z/q\mathbb Z$ and satisfy $\Phi(0)=0$ and $\Phi(-a)=(-1)^j\Phi(a)$. Suppose the sum $\sum_{n\in\mathbb Z}\Phi(n)g_j(nt)$ converges unconditionally to $S$. Pair $n$ with $-n$ in this sum. By $g_j(-x)=(-1)^jg_j(x)$, each pair gives twice the positive-index term. The zero-index term vanishes, so $S=2\Theta_\Phi(t)$. [Lean source · Pair positive and negative indices](/?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean&view=source&end=86#L80)

### L90 poisson_summation_gaussianMonomial

Assume $t>0$ and $a\in\mathbb R$. The Gaussian decay gives absolute convergence on both sides of the identity

$$
\sum_{n\in\mathbb Z} e^{2\pi ian}g_j(n/t)
= i^j t\sum_{n\in\mathbb Z}g_j((n+a)t).
$$

For $j=0$, apply Poisson summation to $x\mapsto e^{-\pi t^2 x^2}$. Its Fourier transform is $t^{-1}e^{-\pi (x/t)^2}$, and translation by $a$ gives the factor $e^{2\pi ian}$ in the Fourier coefficients. For $j=1$, differentiate the identity for $j=0$ with respect to $a$. Gaussian decay gives uniform convergence of the series and its derivative on each compact interval in $a$. On the left the derivative is $2\pi i t$ times the desired left-hand side, and on the right it is $-2\pi t^2\sum_n g_1((n+a)t)$. Dividing gives the claim. The Lean proof uses the functional equations for the even and odd kernels, respectively. [Lean source · Poisson summation for the even and odd kernels](/?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean&view=source&end=97#L88)

For the rest of the section let $q\ge1$ and let $\chi$ be a nonprincipal character modulo $q$ satisfying $\chi(-1)=(-1)^j$. Define the normalized inverse discrete Fourier transform by

$$
\phi(n)=\frac1q\sum_{a\bmod q}\chi(a)e^{2\pi ian/q}.
$$

### L118 gaussianTheta_poisson_summation

**Proposition.** For $t>0$ we have $t\,|\Theta_\chi(t)|=|\Theta_\phi(1/(qt))|$.

**Proof.** Group $\sum_{m\in\mathbb Z}\chi(m)g_j(mt)$ by the residue classes $m=a+qn$. For each $a$, apply the Poisson formula with parameter $qt$ and translation $a/q$. Multiply by $\chi(a)$, sum over $a$, and divide by $q$. This gives

$$
\sum_{n\in\mathbb Z}\phi(n)g_j(n/(qt))
= i^j t\sum_{m\in\mathbb Z}\chi(m)g_j(mt).
$$

Nonprincipality gives $\sum_a\chi(a)=0$, so $\phi(0)=0$. In the expression for $\phi(-n)$, replace $a$ by $-a$ to obtain $\phi(-n)=(-1)^j\phi(n)$. The character $\chi$ likewise vanishes at zero and has the same parity. Replace each side by twice the corresponding sum over positive integers and take absolute values. [Lean source · Sum by residue class and verify the transformed parity](/?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean&view=source&end=133#L114)

### L139 norm_gaussianTheta_functional_equation

If $\chi$ is also primitive, the Gauss sum formula gives $\phi(n)=q^{-1}\tau(\chi)\overline{\chi(n)}$ with $|\tau(\chi)|=\sqrt q$. Since $g_j$ is real-valued, substituting into the theta series gives $|\Theta_\phi(u)|=q^{-1/2}|\Theta_\chi(u)|$. Combining this with the preceding formula gives, for $t>0$,

$$
\sqrt q\,t\,|\Theta_\chi(t)|=|\Theta_\chi(1/(qt))|.
$$

[Lean source · Gauss sum formula and the theta functional equation](/?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean&view=source&end=143#L135) · [Proof of the Gauss sum formula for a primitive character](/proof/notes?file=src%2FLib%2FAnalytic%2FPolyaVinogradov%2FPolyaVinogradov.lean#l21-norm_gausssum_of_isprimitive)

### L147 norm_gaussianTheta_char_le

If $t\ge1$, apply $|\Theta_\chi(t)|\le3e^{-t}/t\le3qe^{1-t}$ directly. If $0<t\le1$, the definition gives $|\phi(n)|\le q^{-1}\sum_a|\chi(a)|\le1$. With $u=1/(qt)$, use the Gaussian series bound and the Poisson formula to obtain

$$
t|\Theta_\chi(t)|=|\Theta_\phi(u)|\le 3e^{-u}/u\le3qt.
$$

Divide by $t$ and use $e^{1-t}\ge1$ to obtain $|\Theta_\chi(t)|\le3qe^{1-t}$ in this case as well. [Lean source · Separate the cases according to the order of $t$ and $1$](/?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean&view=source&end=154#L145)

### L158 mellin_gaussianTheta_char

By the preceding bound and the Mellin transform lemma, $\mathcal M\Theta_\chi$ is holomorphic for $\operatorname{Re}s>0$. Since $\chi$ is nonprincipal, $\Gamma_j(s)L(s,\chi)$ is also holomorphic there. The termwise transform shows equality for $\operatorname{Re}s>1$. The right half-plane is connected, so the identity theorem gives equality for $\operatorname{Re}s>0$. [Lean source · Termwise Mellin transform and the holomorphic identity theorem](/?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean&view=source&end=164#L156) · [Mathlib source · Differentiability of a nonprincipal $L$-function](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/LSeries/DirichletContinuation.lean#L97-L101)

### L168 thetaTailIntegral_zero_le_two_mul

Assume also that $\chi$ is primitive, $T>0$, and $q\le T^2$. On $0<t<1/T$, substitute $u=1/(qt)$ and use the theta functional equation. Since $|dt|=du/(qu^2)$, the differential transforms as follows.

$$
\frac{|\Theta_\chi(t)|}{\sqrt t}\,|dt|
=\frac{|\Theta_\chi(u)|}{\sqrt q\,t^{3/2}}\frac{du}{qu^2}
=\frac{|\Theta_\chi(u)|}{\sqrt u}\,du .
$$

The integral from $0$ to $1/T$ therefore equals the integral from $T/q$ to infinity. Since $T/q\ge1/T$, this part is bounded by $I_{1/T}(\chi)$. Both tail integrals converge by exponential decay. Including the original part on $t>1/T$ gives $I_0(\chi)\le2I_{1/T}(\chi)$. [Lean source · Change variables at small scale and compare the integration regions](/?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean&view=source&end=178#L166)
