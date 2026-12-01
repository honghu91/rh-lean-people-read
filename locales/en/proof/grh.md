# Proof Notes on the Generalized Riemann Hypothesis

## Preface

These notes follow the order of the argument for `New.grh` and its corollaries in the Lean 4 project `grh-compact`. Claude prepared this compact version by rewriting Levent Alpöge's Lean proof using the original method. Each section identifies the lemmas it uses and shows how the conclusions follow. The linked lemmas give the underlying constructions in arithmetic geometry and analysis. The links refer to Lean source revision `72fead102f663d5c7a407964a13dc0cf9d977207`.

### About the author

Bin.Wang, who compiled these notes, holds a degree in Mathematics and Applied Mathematics and received a second prize in the CMC.

I hope these notes make a modest contribution to mathematics. The proofs in the notes have yet to undergo human review and are provided for reference only.

## Theorem and proof overview

**Theorem (Right half-plane nonvanishing).** Let $q\ge1$ and let $\chi$ be a Dirichlet character modulo $q$. If $\operatorname{Re}s>\tfrac12$, then $L(s,\chi)\ne0$, with the pole at $s=1$ excluded for the principal character. [Definition of the proposition](/proof/notes?file=src%2FStatements.lean#l6-dirichletlnonvanishingrightofhalf) · [Proof of right half-plane nonvanishing](#%E8%AF%81%E6%98%8E%E5%8F%B3%E5%8D%8A%E5%B9%B3%E9%9D%A2%E6%97%A0%E9%9B%B6%E7%82%B9)

**Corollary.** All zeros of Dirichlet $L$-functions in the critical strip $0<\operatorname{Re}s<1$ lie on the line $\operatorname{Re}s=\tfrac12$. The nontrivial zeros of the Riemann $\zeta$ function also lie on this line. [Statements and proofs of the five entry-point theorems](/proof/notes?file=src%2FMain.lean#l4-riemannhypothesis "Starts at the first subsection for these definitions or lemmas")

The proof starts from the smoothed prime-counting remainder $R_{d,M}(x)$. The main inequality in arithmetic geometry and a long-window lemma together give an upper bound for the remainder. Quadratic twists and Landau's lemma turn this bound into a nonvanishing result. The exponent $8\varepsilon-\tfrac12=\beta-1$ connects the two parts.

## The weighted prime-counting remainder

Let $M\ge1$ and let $d$ be a prime satisfying $d\equiv7\pmod 8$ and $(d,M)=1$. Write $\varphi$ for Euler's totient function, $\Lambda$ for the von Mangoldt function, and $\chi_d(n)=(n/d)$ for the Legendre symbol. For a character $\xi$ modulo $M$, write $\xi_d=\xi\chi_d$ for its quadratic twist modulo $Md$. This twist is nonprincipal because the Chinese remainder theorem allows us to choose an integer satisfying both $n\equiv1\pmod M$ and $\chi_d(n)=-1$. [Pointwise formula for the quadratic twist](/proof/notes?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean#l20-quadtwist_apply) · [Proof that the quadratic twist is nonprincipal](/proof/notes?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean#l26-quadtwist_ne_one)

Write $\widetilde L(s,\xi)$ for the ordinary $L$-function when the character is nonprincipal, and for the entire extension of $(s-1)L(s,\xi)$ when the character is principal. This removes the simple pole for a principal character. The function $\widetilde L$ is nonzero throughout $\operatorname{Re}s\ge1$. Set

$$
G_{d,M}(s)=\frac{1}{\varphi(M)}
\left(\sum_{\xi\bmod M}
\left[\frac{\widetilde L'(s,\xi_d)}{\widetilde L(s,\xi_d)}
      -\frac{\widetilde L'(s,\xi)}{\widetilde L(s,\xi)}\right]-1\right),
\qquad \kappa_{d,M}=\operatorname{Re}G_{d,M}(1).
$$

[Definition of the entire normalization of the $L$-function](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean#l31-entirel) · [Proof of nonvanishing for real part at least 1](/proof/notes?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean#l55-entirel_ne_zero) · [Definition of the average $G_{d,M}$ of logarithmic derivatives](/proof/notes?file=src%2FNew%2FEndgame%2FPrimeError.lean#l33-logderivmean)

**Definition.** Put $\lambda_{d,M}(n)=\mathbf 1_{n\equiv1\ (M)}\Lambda(n)(1-\chi_d(n))$. For $x>0$, define

$$
R_{d,M}(x)=\sum_{n\le x}\lambda_{d,M}(n)
\left(\frac1n-\frac1x\right)
-\frac{\log x}{\varphi(M)}-\kappa_{d,M}.
$$

Only prime powers have nonzero $\Lambda$ weight. The kernel $1/n-1/x$ vanishes at the cutoff $n=x$. For any integer $A\ge z>0$, write $u_+=\max(u,0)$. Then

$$
R_{d,M}(z)+\frac{\log z}{\varphi(M)}+\kappa_{d,M}
=\frac1A\sum_{n=1}^{A}\lambda_{d,M}(n)(A/n-A/z)_+ .
$$

For $n\le z$ the summands on both sides agree, and for $n>z$ the positive part vanishes. [Definition of the prime-counting remainder](/proof/notes?file=src%2FNew%2FEndgame%2FPrimeError.lean#l38-primeerror) · [Finite-sum formula for the remainder and its proof](/proof/notes?file=src%2FNew%2FEndgame%2FPrimeError.lean#l60-primeerror_eq_sum)

## Integral transforms and zero multiplicities

**Lemma (Integral transform of the remainder).** Let $M\ge1$ and let $d$ be a prime coprime to $M$ that satisfies $d\equiv7\pmod 8$. Put $E(v)=R_{d,M}(e^v)$ and define, on $\operatorname{Re}s>2$,

$$
\Phi_{d,M}(s)=\int_0^\infty E(v)e^{(1-s)v}\,dv .
$$

The transform extends meromorphically and is analytic on $\operatorname{Re}s\ge1$. For $\operatorname{Re}\rho>0$ with $\rho\ne1$, let $m_\xi(\rho)$ be the multiplicity of $\rho$ as a zero of $\widetilde L(s,\xi)$, with value $0$ at nonzeros. Then

$$
\operatorname{Res}_{s=\rho}\Phi_{d,M}(s)
=\frac{\sum_{\xi\bmod M}\bigl(m_\xi(\rho)-m_{\xi_d}(\rho)\bigr)}
{\varphi(M)\rho(1-\rho)} .
$$

**Proof.** Expand $\mathbf 1_{n\equiv1\ (M)}$ by character orthogonality. The paired Dirichlet series for each $\xi$ has coefficient $\Lambda(n)(\xi(n)-\xi_d(n))$. By the von Mangoldt identity its sum is $-L'/L(s,\xi)+L'/L(s,\xi_d)$. The twist $\xi_d$ is nonprincipal, so passing to the entire normalization adds the term $1/(\varphi(M)(s-1))$ from the principal character on the $\xi$ side alone. Including the constant in the definition of $G_{d,M}$ gives, for $\operatorname{Re}s>2$,

$$
\sum_{n\ge1}\frac{\lambda_{d,M}(n)}{n^s}
=G_{d,M}(s)+\frac{s}{\varphi(M)(s-1)}.
$$

[Lean source · Character orthogonality and the weighted series](/?file=src%2FNew%2FEndgame%2FPrimeError.lean&view=source&end=102#L99) · [Proof of the logarithmic derivative formula for the entire normalization](/proof/notes?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean#l58-lserieshassum_mul_vonmangoldt)

In the transform, integrate each summand over $v\ge\log n$. The smoothing kernel gives the integral

$$
\int_{\log n}^{\infty}\left(\frac1n-e^{-v}\right)e^{(1-s)v}\,dv
=n^{-s}\left(\frac1{s-1}-\frac1s\right)=\frac{n^{-s}}{s(s-1)}.
$$

The bounds $\lambda_{d,M}(n)\le2n$ and $\operatorname{Re}s>2$ give absolute convergence. Subtract the transforms of $\log x/\varphi(M)$ and the constant, which are $1/(\varphi(M)(s-1)^2)$ and $\kappa_{d,M}/(s-1)$, respectively. This gives

$$
\Phi_{d,M}(s)=\frac{G_{d,M}(s)/s-\kappa_{d,M}}{s-1}.
$$

[Lean source · Summation and integration in the transform](/?file=src%2FNew%2FEndgame%2FPrimeError.lean&view=source&end=111#L90) · [Proof of the exponential moment formula](/proof/notes?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean#l47-laplace_pow)

The function $G_{d,M}$ is analytic in a neighborhood of every point with $\operatorname{Re}s\ge1$. The transform is real for real $s>2$, so $G_{d,M}$ is real there. Its imaginary part restricted to the real axis is real analytic and therefore vanishes on the whole interval $[1,\infty)$. Thus $G_{d,M}(1)=\kappa_{d,M}$ and the singularity of $\Phi_{d,M}$ at $1$ is removable. [Lean source · Real-analytic continuation and removability](/?file=src%2FNew%2FEndgame%2FPrimeError.lean&view=source&end=83#L72)

Suppose $F(s)=(s-\rho)^m g(s)$ with $g(\rho)\ne0$. Then $F'/F=m/(s-\rho)+g'/g$. Hence each logarithmic derivative in $G_{d,M}$ has at most a simple pole, with residue equal to the multiplicity of the corresponding zero. Multiply by $1/(\rho(\rho-1))$ and change the signs of both the difference of multiplicities and the denominator to obtain the stated formula. [Lean source · `isPolar_primeError`](/?file=src%2FNew%2FEndgame%2FPrimeError.lean&view=source&end=111#L66) · [Residue formula for the logarithmic derivative and its proof](/proof/notes?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean#l64-tendsto_sub_mul_logderiv_entirel)

The analytic conditions used below are called `IsPolar` in Lean. They require $E$ to be measurable and satisfy $|E(v)|\le C e^v$, with a meromorphic continuation $\Phi$ of the transform whose poles at $\operatorname{Re}\rho>0$ are at most simple. They also require $(s-1)\Phi(s)$ to be analytic at every point with $\operatorname{Re}s\ge1$. This product is zero at $s=1$, so the singularity of $\Phi$ at $1$ is removable and the transform has a holomorphic representative at every point of the closed half-plane. For the $E$ above, the finite cutoff sum is measurable in $v$, and $\lambda_{d,M}(n)\le2n$ implies $|S_0(e^v)|,|S_1(e^v)|\le2e^v$, where $S_r(x)=x^{-r}\sum_{1\le n\le x}\lambda_{d,M}(n)n^{r-1}$. For $v\ge0$, the other two terms are bounded by $v/\varphi(M)\le e^v$ and $|\kappa_{d,M}|\le|\kappa_{d,M}|e^v$, so we can take $C=|\kappa_{d,M}|+5$. The formulas above give the analytic conditions and the residues, with zero residue at $1$. [Definition of the polarity conditions](/proof/notes?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean#l34-ispolar) · [Lean source · Measurability and the growth constant](/?file=src%2FNew%2FEndgame%2FPrimeError.lean&view=source&end=89#L72) · [Growth bounds for the individual terms](/proof/notes?file=src%2FNew%2FEndgame%2FPrimeError.lean#l45-abs_lambdasum_exp_le)

## The second scale in a long window

[Lean source · IsPolar.eventually_moment_le](/?file=src%2FNew%2FEndgame%2FOneSidedCriterion.lean&view=source&end=67#L41) · [Lean source · IsPolar.exists_window_sub_mul_le](/?file=src%2FNew%2FEndgame%2FOneSidedCriterion.lean&view=source&end=99#L73)

We first give an analytic lemma for the two error terms. Here $E'$ denotes a second function.

**Moment estimate.** Suppose $E$ satisfies the analytic conditions of the preceding section. For every $R>3$ sufficiently close to $3$, there is a threshold depending only on $E,R$. For $t$ above this threshold, the following bound holds for every integer $k\ge0$, and all the integrals converge absolutely.

$$
|E(v)|\le t e^v\quad(v\ge0),\qquad
\left|\int_0^\infty v^k e^{-3v}E(v)\,dv\right|\le\frac{k!\,t}{R^k}.
$$

**Proof.** In each compact neighborhood in $\operatorname{Re}s>2$, the derivatives of the integrand are dominated by $Cv^k e^{-cv}$, where $c>0$ is a lower bound for $\operatorname{Re}s-2$ in the neighborhood. This justifies taking the successive derivatives under the integral. At $s=4$, the weighted moment is $(-1)^k\Phi^{(k)}(4)$. The closed disc of center $4$ and radius $3$ lies in the open region of analyticity of the transform. By compactness the disc can be enlarged slightly. Choose the radius $R$ strictly inside the enlarged disc, where the Taylor series is absolutely convergent. Taking $t$ to dominate both the growth constant and $\sum_k|\Phi^{(k)}(4)|R^k/k!$ gives the estimate. [Lean source · Enlarging the disc and differentiating under the integral](/?file=src%2FNew%2FEndgame%2FOneSidedCriterion.lean&view=source&end=60#L41) · [Lean source · Deriving a uniform moment bound from the Taylor coefficients](/?file=src%2FNew%2FEndgame%2FOneSidedCriterion.lean&view=source&end=67#L61)

**Long-window lemma.** Suppose $E,E'$ both satisfy the analytic conditions of the preceding section. For all sufficiently large $t$ and each $0\le c\le e^t$, there exists $u\in[t,t^2]$ such that $E(u)-cE'(u)\le e^{-t}$.

**Proof.** Choose a common $3<R<4$ and put $k=\lceil t^2/9\rceil$. If the conclusion fails, $E(v)-cE'(v)-e^{-t}$ is positive on $[t,t^2]$. Define

$$
F(v)=e^{7t-Rv}+e^{2t-t^2-v}
+e^{-3v}\bigl(E(v)-cE'(v)-e^{-t}\bigr).
$$

Outside the window, the negative part of the last term is at most $(t+tc+1)e^{-2v}\le e^{2t-2v}$, since $c\le e^t$ and $t+te^t+1\le e^{2t}$ for sufficiently large $t$. For $0<v<t$ we have $7t-Rv\ge2t-2v$. For $v>t^2$ we have $2t-t^2-v\ge2t-2v$. Inside the window all three terms are nonnegative, so $\int_0^\infty v^k F(v)\,dv\ge0$. The terms are integrable by exponential decay and the moment estimate. [Lean source · Constructing a nonnegative function and treating the complement of the window](/?file=src%2FNew%2FEndgame%2FOneSidedCriterion.lean&view=source&end=99#L80)

The identity $\int_0^\infty v^k e^{-av}\,dv=k!/a^{k+1}$ and the moment estimate also give an upper bound for the integral

$$
k!\left(\frac{e^{7t}}{R^{k+1}}+e^{2t-t^2}
+\frac{t+tc}{R^k}-\frac{e^{-t}}{3^{k+1}}\right).
$$

Divide the first three terms in parentheses by $e^{-t}/3^{k+1}$. The ratio for the first term is $e^{8t}(3/R)^{k+1}$, and the ratio for the third is at most $3e^{3t}(3/R)^k$. Both tend to zero since $R>3$ and $k\sim t^2/9$. The ratio for the second term is $e^{3t-t^2}3^{k+1}$, which also tends to zero since $(\log3)/9<1$. The three bounds are uniform in $c$, so the integral is negative for all sufficiently large $t$, a contradiction. [Lean source · Comparing the three positive terms with the negative term](/?file=src%2FNew%2FEndgame%2FOneSidedCriterion.lean&view=source&end=96#L89)

## The main inequality in arithmetic geometry

### Parameters and the remainder identity

In this part fix $18480\mid M$, $M>0$, and a prime $d\equiv M/2-1\pmod M$. Take $0<\varepsilon<1/100$. For sufficiently large $x$ one can construct data $D$ satisfying the scale and integrality conditions. Here $x$ is the main scale, $x_1$ is the second scale, $m$ is the number of successive lifts, and $A>0$ is the integral cutoff. Write $T$ for the number of top places, $W$ for the number of thick places, and $f$ for the number of infinite places of the relevant number field. The construction gives

$$
\log x_1=x^{\varepsilon/6}\ge(10^6\log x)^2,\qquad
\log b=x^\varepsilon,\qquad
W\ge\frac{T}{\log b},\qquad
m\ge\sqrt{x},\qquad f=T\varphi(M).
$$

This selects the initial data. For arbitrary admissible data the defining condition on the second scale is

$$
10^6\log x\le\log x_1,\qquad
10^6\log x_1\le\log b,\qquad
6\log\log x_1\le\log\log b.
$$

The remainder identity and the main inequality below hold for all admissible data. [Definition of admissible data](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l22-data)

To establish existence, use the prime-window lemma to find more primes that split in the imaginary quadratic field $K=\mathbb Q(\sqrt{-d})$ than the class number of that field. For each such prime, take a pair of prime ideals whose product is principal. The pigeonhole principle gives two distinct pairs whose first factors have the same ideal class. The first factor of one pair and the second factor of the other then have a principal product. A Behrend-type construction gives the set of thick places with sufficiently large cardinality and the required exclusion relations among the places. [Proof of the choice of auxiliary primes in a long window](/proof/notes?file=src%2FLib%2FAnalytic%2FPrimes%2FAuxiliaryPrimes.lean#l69-exists_prime_modeq_one_log_mem) · [Definition of the fixed parameters](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l23-parameters) · [Proof of the construction of data for the main inequality](/proof/notes?file=src%2FNew%2FData%2FDataExist.lean#l49-exists_data) · [Lean source · Existence of the data](/?file=src%2FNew%2FData%2FDataExist.lean&view=source&end=108#L47) · [Counting infinite places](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l168-parameterscard_infiniteplace_e "Starts at the first subsection for these definitions or lemmas")

**Remainder identity.** For arbitrary admissible data, abbreviate $R_M=R_{d,M}$ and $R_1=R_{d,1}$. Let $A_\tau=\operatorname{Ask}(A,\tau)$ be the local prime sum at the top place $\tau$, let $A_{\rm main}$ be the common main term at the top places, and put $r=\sum_{\tau\ {\rm top\ position}}(A_\tau-A_{\rm main})$. Then

$$
r=A\left[W\bigl(R_M(x)-R_M(x_1)\bigr)+T R_1(x_1)\right].
$$

**Proof.** Reduce elements of the group of infinite places to unit classes modulo $M$. The top places all lie in the class $1$, and all thick places lie in the class $-1$. Fix $n$ and set $\eta_n=\operatorname{placeOfInt}(-n)$. If $n$ is coprime to $N_1$, multiplication by $\eta_n$ maps the top places bijectively onto the places in class $-n$. It therefore meets all $W$ thick places exactly when $n\equiv1\pmod M$, and meets none otherwise. If $n$ is not coprime to $N_1$, then $\eta_n$ is the identity place by definition, so no top place is sent to the class $-1$. Since the only prime factors of $N_1/M$ are $2,3$, which already divide $M$, this case also rules out $n$ being congruent to $1$ modulo $M$. [Definition of the top places](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l127-datatops) · [Congruence class of the thick places](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l34-dataplaceclass_of_thick) · [Reduction modulo the lower level of the place indexed by an integer](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l217-parametersplaceclass_placeofint_eq_neg_one)

Let $K_z(n)=(A/n-A/z)_+$. The nominal weight is $A/x$ at a thick place and $A/x_1$ at any other infinite place. Thus the $n$th summand of $A_\tau$ is $\lambda_{d,1}(n)K_x(n)$ or $\lambda_{d,1}(n)K_{x_1}(n)$, according to whether $\eta_n\tau$ is a thick place. Sum over the top places and use the preceding count to obtain

$$
\sum_{\tau\ {\rm top\ position}} A_\tau
=T\sum_{n=1}^A\lambda_{d,1}(n)K_{x_1}(n)
+W\sum_{n=1}^A\lambda_{d,M}(n)\bigl(K_x(n)-K_{x_1}(n)\bigr).
$$

The scale conditions give $0<x\le x_1\le b\le A$, so the finite-sum formula for the remainder applies at $x,x_1$. The constants for modulus $M$ cancel in the difference, giving

$$
\sum_\tau A_\tau
=A\left[W(R_M(x)-R_M(x_1))+T R_1(x_1)
+W\frac{\log x-\log x_1}{\varphi(M)}
+T(\log x_1+\kappa_{d,1})\right].
$$

[Definition of the nominal weight](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l134-datanominalweight) · [Definition of the local prime sum](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l138-dataprimesum) · [Finite-sum formula for the remainder and its proof](/proof/notes?file=src%2FNew%2FEndgame%2FPrimeError.lean#l60-primeerror_eq_sum)

Let $\overline{\log w}$ be the average of the logarithms of the nominal weights over all $f$ infinite places. Taking the average over the $W$ thick places and the $f-W$ other places gives

$$
\overline{\log w}=\log A-\log x_1-\frac Wf(\log x-\log x_1).
$$

Substitute this into $A_{\rm main}=A(\log A-1-\ell_d-\overline{\log w})$, where $\ell_d=\mathrm{chowlaSelbergConst}(d)$. Using $f=T\varphi(M)$ and $\kappa_{d,1}=-1-\ell_d$ then gives

$$
T A_{\rm main}
=A\left[W\frac{\log x-\log x_1}{\varphi(M)}
+T(\log x_1+\kappa_{d,1})\right].
$$

Subtract this expression from $\sum_{\tau\ {\rm top\ position}} A_\tau$ to obtain the remainder identity. [Definition of the common main term](/proof/notes?file=src%2FNew%2FEndgame%2FShortAndEnough.lean#l36-datamainask) · [Counting infinite places and proof](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l168-parameterscard_infiniteplace_e) · [Computing the constant for modulus 1](/proof/notes?file=src%2FNew%2FEndgame%2FPrimeError.lean#l52-re_logderivmean_one) · [Lean source · `Data.remainder_eq`](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=112#L86)

### Constructing short vectors

[Lean source · Data.short_forms](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=168#L138)

Fix the data $D$ above. Let $\mathcal C$ be the space of algebraic forms on the definite unitary group, called the column space, and put $d_{\mathcal C}=\dim_{\mathbb C}\mathcal C$. Let $\mathcal R$ be the target space of cusp forms on the indefinite unitary group, called the row space, and put $D_0=\dim_{\mathbb C}\mathcal R>0$. For a twist $\vartheta$, $\Theta_\vartheta$ is the composite of $m$ theta lifts on the row space, with $\Theta_1$ denoting the trivial twist. Write $\mathscr U$ for the cost of a single direction and $k=D.k$ for the source rank. Define

$$
H=mk\mathscr U,\qquad
\mathcal B=fA(\log b)^3,\qquad
\ell=(\log b)\mathcal B,\qquad h=H-mr+\ell .
$$

[Lean source · Row and column spaces and lifts](/?file=src%2FNew%2FMain.lean&view=source&end=39#L27) · [Definition of the chain of lifts $\Theta$](/proof/notes?file=src%2FNew%2FRows%2FRowVolume.lean#l27-data%CE%B8) · [Main height](/proof/notes?file=src%2FNew%2FEndgame%2FShortAndEnough.lean#l32-datamainheight) · [Budget and cost per direction](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l143-databudget "Starts at the first subsection for these definitions or lemmas")

**Short forms lemma.** There is a single positive rational $q_*$ for which the scaled projected Poincaré map $B_s$ satisfies both conclusions. The ramified column space has an everywhere integral spanning set $S$. For each $\phi\in S$, translate $s$, and complex automorphism $\sigma$, one has $\|\Theta_1 B_s\phi\|_\sigma^2\le e^h$. If the row vectors come from integral ramified columns under a finite set $J$ of translates, the logarithm of the index needed to make their twisted lifts integral is at most $|J|d_{\mathcal C}\mathcal B$. Here $\|\cdot\|_\sigma^2$ is the squared norm computed after applying $\sigma$ to the values of the form. [Lean source · `Data.short_forms`](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=145#L123)

#### Short integral generators for the ramified columns

Separate arguments establish the spanning property of the short integral columns and the dimension bounds for the ramification operators. [Proof for the short integral columns](/proof/notes?file=src%2FNew%2FColumns%2FChainValuation.lean#l105-span_isshort_eq_top) · [Auxiliary lemmas for short forms](/proof/notes?file=src%2FNew%2FEndgame%2FShortAndEnough.lean)

First choose generators for the entire column space that are everywhere integral and have bounded complex norms. The stabilizer of each double coset is trivial, so the forms can be constructed with support on one double coset at a time. For a representative $g$, use the short-basis lemma to choose $Y_g\in \mathrm{GL}_k(E)$ whose columns belong to the lattice for $g$, with matrix entries uniformly bounded at every embedding. Send Weyl evaluation vectors at roots of unity into the lattice through this basis and the weight representation. Extend them to forms supported on the single double coset. The evaluation vectors span the weight representation, and $Y_g$ is invertible, so these forms span $\mathcal C$. The lattice condition gives integrality at finite places. Bounds on the matrix entries, determinant, and degree of the weight give norm bounds under all complex automorphisms. [Constructing a short basis of a lattice](/proof/notes?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean#l101-spaceexists_short_basis_stdspace) · [Proof of the construction of short forms on double cosets](/proof/notes?file=src%2FNew%2FColumns%2FChainValuation.lean#l105-span_isshort_eq_top)

Let $z_w$ be the chosen central translate at a place over the level prime. The ramified column space $\mathcal C_{\rm ram}$ is the image of $\prod_{w\mid\pi}(1-z_w)$. The translate $z_w$ preserves local integrality and the uniform pointwise norm bound. If the original squared norm is at most $U$, applying one factor $1-z_w$ changes the upper bound to $4U$ by the triangle inequality. Choose generators for the whole column space with threshold $e^{\mathcal B}/4^f$. Applying the $f$ operators then gives a set $S$ of short integral vectors spanning $\mathcal C_{\rm ram}$, with Weyl squared norm at most $e^{\mathcal B}$ for each conjugate value. The scale conditions in the source ensure that the initial threshold is large enough to apply the short-basis estimate. [Shortness and the bound after subtraction](/proof/notes?file=src%2FNew%2FColumns%2FChainValuation.lean#l91-isshort "Starts at the first subsection for these definitions or lemmas") · [Definition of ramified columns](/proof/notes?file=src%2FNew%2FColumns%2FChainValuation.lean#l202-dataramifiedcolumns) · [Proof that short integral vectors span the ramified column space](/proof/notes?file=src%2FNew%2FColumns%2FChainValuation.lean#l251-dataspan_short_ramifiedcolumns)

#### Row height and the choice of level prime

[Lean source · Data.heightPerRow_le](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=70#L48)

The target $\lambda$ is determined by the nominal weights and the root discriminant. The scale estimates give $100\log b\le\lambda\le2^s$, so we can find a level prime $N\equiv1\bmod M_\omega^2$ with $\log N\in[\lambda,\lambda+\sqrt{\log b}]$. [Proof that the target lies in the accessible range](/proof/notes?file=src%2FNew%2FSeesaw%2FIndexTypes.lean#l137-datalogleveltarget_mem_icc) · [Proof of the choice of $N$ in a short window](/proof/notes?file=src%2FNew%2FSeesaw%2FIndexTypes.lean#l145-datan)

Write $J_A=\log(A!)-A\log(\Omega/g)$ for the jet size at truncation order $A$, with $g=D.gProd$, $\Omega$ the period constant in the source, and $\Delta$ the root discriminant of $E$. Write $\bar w=f^{-1}\sum_\tau\log w(\tau)$ for the average log nominal weight and set $G_0=\log(g\Delta/(2\pi))$. The identity $\log(\Omega/g)=\mathrm{chowlaSelbergConst}(d)-G_0$, the definition of $A_{\rm main}$, and Stirling's bound give

$$
\begin{aligned}
J_A-A_{\rm main}
&=\log(A!)-A\log A+A+A(\bar w+G_0)\\
&\le A(\bar w+G_0)+1+\tfrac12\log A .
\end{aligned}
$$

[Jet size](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l147-datajetsize) · [Period constant](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l87-parametersbigomega) · [Definitions of the main term and remainder](/proof/notes?file=src%2FNew%2FEndgame%2FShortAndEnough.lean#l36-datamainask "Starts at the first subsection for these definitions or lemmas") · [Lean source · Main term and Stirling bound](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=58#L34)

The row height $h_0$ is the jet size multiplied by $m$, less the actual prime sum and the level contribution $TA\log N$ at the top places. The definition of $r$ gives the exact expression

$$
h_0=H-mr+T\bigl[m(J_A-A_{\rm main})-A\log N\bigr].
$$

The level prime $N$ is chosen in a window with $\log N\ge m(\bar w+G_0)-G_0-\tfrac{15}{2}\log b$. Thus the term $mA(\bar w+G_0)$ cancels in the preceding upper bound, and the quantity in parentheses is at most $m(1+\tfrac12\log A)+A(G_0+\tfrac{15}{2}\log b)$. After multiplying by $T$, the scale conditions bound this by $\mathcal B$, giving $h_0\le H-mr+\mathcal B$. [Definition of row height](/proof/notes?file=src%2FNew%2FColumns%2FSizeEstimates.lean#l20-dataheightperrow) · [Window bound for the level prime and proof](/proof/notes?file=src%2FNew%2FSeesaw%2FIndexTypes.lean#l157-datalog_n_mem_window) · [Lean source · Row-height estimate and cancellation](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=70#L59)

#### Rational scaling and complex norm bounds

The complex norm estimate on the column side starts with the factorials for individual rows, then accounts for the sum over classes, the data coefficients, and the terminal restriction. On the finite side the local conditions enter the same height formula by expansion over prime powers. [Derivation of the complex norm estimates](/proof/notes?file=src%2FNew%2FColumns%2FLocalStatement.lean#l201-dataweylnormsq_bmu_le) · [Grouping the global prime sum by prime powers](/proof/notes?file=src%2FNew%2FColumns%2FSizeEstimates.lean#l29-dataprimesum_eq_sum_localask)

For a prime $p$, let $g_p$ be the local gain in the source. When $p<x_1$ and $p$ is nonsplit, it is given by

$$
g_p=m\left(\sum_{\tau\in\mathrm{tops}}\operatorname{ask}_p(A,\tau)+kF_p\right),
$$

In the remaining cases the gain is zero. The quantity $F_p$ is the contribution from required divisibility, summed over the infinite places using the nominal weights. Write $a_p=\mathrm{allowedLoss}(p)$ for the allowed loss. It can be nonzero only at the nonsplit primes above and the level prime $N$, and $\sum_p a_p\log p\le\mathcal B$. To obtain this bound, sum the ordinary prime contributions with weight $1/p$. For the larger losses at $p\equiv\pm1\pmod m$, rewrite the sum as a harmonic sum using $p=mc\pm1$. Then use $(\log x_1)^6\le\log b$ and the bound on the level prime to control the total. [Local gains and losses](/proof/notes?file=src%2FNew%2FCurve%2FLiveSum.lean#l19-datalocalask "Starts at the first subsection for these definitions or lemmas") · [Sum bound for the allowed loss and proof](/proof/notes?file=src%2FNew%2FColumns%2FSizeEstimates.lean#l88-datasum_allowedloss_mul_log_le)

Put $\beta_p=\lceil g_p-a_p\rceil$ and $q_*=\prod_p p^{-\beta_p}$. This is a finite product giving a positive rational. Thus $v_p(q_*)=-\beta_p$. Using $-\beta_p=\lfloor a_p-g_p\rfloor$ gives

$$
2\log q_*+2\sum_p g_p\log p
\le 2\sum_p a_p\log p\le 2\mathcal B .
$$

[Proof of simultaneous bounds on the real logarithm and the local valuations](/proof/notes?file=src%2FNew%2FEndgame%2FShortAndEnough.lean#l21-exists_rat_log_eq_and_padic_norm_eq) · [Lean source · Choice of the scaling](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=153#L142)

Let $\mathcal P$ be the Poincaré map, $c_N$ the nonzero scalar in the seesaw identity independent of the twist, $e_0$ the projection to the row space, and $\mathcal G$ the finite level group. For $s\in\mathcal G$ define $P_s\phi=|\mathcal G|e_0s\,\mathcal P(c_N\phi)$ and put $B_s=q_*P_s$. The seesaw identity writes the unprojected lift $\iota_\vartheta\mathcal P(c_N\phi)$ as the column-side chain of lifts $B^\Psi_\vartheta\phi$, where $\Psi$ is suitable data for the twist. This allows both the norm and integrality of the same row vector to be estimated on the column side. [Proof of the finite truncation and recursion in the seesaw identity](/proof/notes?file=src%2FNew%2FSeesaw%2FSeesawTheorem.lean#l135-dataseesaw) · [Lean source · Seesaw identity](/?file=src%2FNew%2FSeesaw%2FSeesawTheorem.lean&view=source&end=154#L128) · [Projected Poincaré map](/proof/notes?file=src%2FNew%2FEndgame%2FShortAndEnough.lean#l120-dataprojectedpoincare)

For $\phi\in S$, the squared norm of the conjugate values after scaling is at most $\exp(2\log q_*+\mathcal B)$, since each $\sigma$ fixes $q_*$ in this expression. The column-side estimate for the lift adds $h_0+2\sum_p g_p\log p+\mathcal B$ to the logarithm. Translating, projecting, and bounding the norm of the class sum add at most $x^{99}$. Combining these bounds gives

$$
\begin{aligned}
\log\|\Theta_1 B_s\phi\|_\sigma^2
&\le x^{99}+2\log q_*+h_0+2\sum_p g_p\log p+2\mathcal B\\
&\le H-mr+x^{99}+5\mathcal B\\
&\le H-mr+\ell=h
\end{aligned}
$$

For a nonzero lift apply the logarithmic estimate above. A zero lift satisfies the squared norm bound directly. The last step is $x^{99}+5\mathcal B\le(\log b)\mathcal B$. The same $q_*$ therefore cancels the local gains in the real norm estimate. [Complex norm estimate for the lift on the column side](/proof/notes?file=src%2FNew%2FColumns%2FLocalStatement.lean#l201-dataweylnormsq_bmu_le) · [Norm bound for a projected translate](/proof/notes?file=src%2FNew%2FRows%2FMonomialCoefficientVector.lean#l58-datanormsqat_goodprojtranslate_le) · [Lean source · Combining the terms](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=153#L146)

#### Local integrality and index

The submodule construction can be followed prime by prime. The marked Hecke operators at inert primes have separate roles in the divisibility and index estimates, and there is a corresponding Fourier estimate at the level prime. [Construction prime by prime](/proof/notes?file=src%2FNew%2FColumns%2FLocalStatement.lean#l285-dataexists_indexdvd_bmu_divisible) · [Lower bound for the jet at a marked prime](/proof/notes?file=src%2FNew%2FColumns%2FJetExponentBound.lean#l168-datale_jetexponent) · [Fourier transform at the level prime](/proof/notes?file=src%2FNew%2FColumns%2FTwistedHeckeType.lean#l82-datachain₂_pairtranslates_eq_smul_chain)

Fix a prime $p$, an embedding $j$ above it, and a twist $\vartheta$ whose level norm is coprime to $p$. The local divisibility lemma gives a submodule $M_{p,j}$ of the integral column module $\mathcal C_{\mathrm{int},j}$ and an integer $u_{p,j}\le a_p d_{\mathcal C}$. An arbitrary finite family of integral columns can be recombined into $M_{p,j}$ by an integer matrix whose determinant divides $p^{u_{p,j}}$. For a ramified column $\phi$ in $M_{p,j}$, the lemma ensures that $p^{-\beta_p}B^\Psi_\vartheta\phi$ is integral. The needed exponent condition is exactly $\beta_p<g_p-a_p+1$. [Definition of divisibility by the index exponent](/proof/notes?file=src%2FNew%2FCore%2FModuleIndex.lean#l20-indexdvd) · [Proof of local divisibility prime by prime](/proof/notes?file=src%2FNew%2FColumns%2FLocalStatement.lean#l285-dataexists_indexdvd_bmu_divisible)

At a nonsplit prime where the full set of markings $\Lambda$ is used, write $Y_\Lambda$ for the product of the corresponding marked operators and set $j_p=\lceil 2mfA/p\rceil$. Take the submodule $Y_\Lambda^m\mathcal C_{\mathrm{int},j}+p^{j_p}\mathcal C_{\mathrm{int},j}$. The two terms give column-side divisibility by at least the exponents $g_p-2\,\mathrm{loss}(p)$ and $g_p-\mathrm{loss}(p)$, respectively. Their sum still reaches the required integral threshold, since here $a_p=3\,\mathrm{loss}(p)$ and $\mathrm{loss}(p)\ge1$. At the level prime $N$, use the preimage of a power of the Fourier operator to control integrality and index. At every other prime one can take the whole local integral column module, at no cost in index. [Proof of existence of the full set of markings](/proof/notes?file=src%2FNew%2FColumns%2FJetExponentBound.lean#l57-dataexists_ismarked) · [Index bound for powers of the marking operator](/proof/notes?file=src%2FNew%2FColumns%2FLocalStatement.lean#l233-dataismarkedhastype_prod_markoperator_pow) · [Local divisibility of the two terms](/proof/notes?file=src%2FNew%2FColumns%2FLocalStatement.lean#l255-dataisgooddatumgaugele_bmu_of_ismarked "Starts at the first subsection for these definitions or lemmas") · [Index bound for powers of the Fourier operator](/proof/notes?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean#l128-dataexists_indexdvd_fourierop_pow) · [Combining the cases](/proof/notes?file=src%2FNew%2FColumns%2FLocalStatement.lean#l285-dataexists_indexdvd_bmu_divisible)

Since $q_*/p^{-\beta_p}$ is a unit at $p$, the same integrality holds after scaling by $q_*$. Pull the recombination back to the integral ramified columns, apply the seesaw identity, and apply $|\mathcal G|e_0s$. This projected translate is given by a sum of right translates with integer coefficients and preserves the integrality of the lifts. Therefore for each $s$ the lifts of the vectors in its image can be made integral by recombining with a matrix whose determinant divides $p^{u_{p,j}}$. [Proof that the projected translate preserves integrality](/proof/notes?file=src%2FNew%2FRows%2FMonomialCoefficientVector.lean#l47-datagoodprojtranslate_mem_integralforms) · [Lean source · Mapping the local submodule into the row space](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=163#L154)

For a finite set $J$ of translates, compose the recombination matrices one at a time as the images are added. The determinant divisibility bounds multiply. Thus any finite family of row vectors from these images has an integer recombination matrix $U_{p,j}$ making the lifts integral, with

$$
|j(\det U_{p,j})|_p\ge p^{-|J|u_{p,j}}\ge e^{-e_p},
\qquad e_p=|J|d_{\mathcal C}\,a_p\log p .
$$

Summing over the finite set of primes gives $\sum_p e_p\le |J|d_{\mathcal C}\mathcal B$. This is the index conclusion `Data.IndexLe` of the short forms lemma. [Proof of the composition of recombination matrices](/proof/notes?file=src%2FNew%2FCore%2FModuleIndex.lean#l46-indexdvdsup) · [Composition of recombinations and multiplicativity of index bounds](/proof/notes?file=src%2FNew%2FCore%2FModuleIndex.lean#l31-indexdvdtrans "Starts at the first subsection for these definitions or lemmas") · [`Data.IndexLe`](/proof/notes?file=src%2FNew%2FEndgame%2FShortAndEnough.lean#l130-dataindexle) · [Lean source · From divisibility to a lower bound for determinants](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=168#L154)

### Upper bound for the covolume of independent row vectors

[Lean source · Data.exists_family_covolumeSq_le](/?file=src%2FNew%2FEndgame%2FLongForms.lean&view=source&end=92#L78)

**Lemma.** There are $n$ independent row vectors $y_1,\dots,y_n$ whose untwisted lifts have squared covolume at most $e^{nh}$ under every $\sigma$. They satisfy $n\ge(1-4/b^2)D_0$ and have logarithmic integrality index bounded by $\delta$ with $\delta\le5D_0\log(1+b^2)\mathcal B$. [Lean source · `Data.exists_family_covolumeSq_le`](/?file=src%2FNew%2FEndgame%2FLongForms.lean&view=source&end=81#L75)

**Proof.** Apply the filling theorem to the map from the whole column space which first takes the ramified image and then projects. Its image is $P_s(\mathcal C_{\rm ram})$. If the subspace $F$ already spanned has relative codimension $\theta=\dim(\mathcal R/F)/D_0$, put $\eta=b^{-2}$. There is a translate whose image in $\mathcal R/F$ has dimension at least $(\theta/2-\eta)d_{\mathcal C}$. This follows by applying rank-nullity to the bound on preimage dimension in the filling theorem. [Filling theorem and proof of its dimension bound](/proof/notes?file=src%2FNew%2FFilling%2FFillingTheorem.lean#l22-dataramifiedcolumns_fill_rows) · [`IsSpread`](/proof/notes?file=src%2FNew%2FHeights%2FOneDeterminant.lean#l90-isspread)

Put $P(F)=5D_0\log(1+\theta/\eta)$. Among the finite sets of translates satisfying $|J|d_{\mathcal C}+P(F)\le5D_0\log(1+\eta^{-1})$, choose one for which the sum of the images $F$ is maximal. The empty set satisfies the budget. If $\theta>4\eta$, add the translate described above to obtain $F'$ and write $\theta'$ for the new relative codimension. Using $\log u\le u-1$ gives

$$
\begin{aligned}
P(F')-P(F)
&\le -\frac{5D_0(\theta-\theta')}{\eta+\theta}\\
&\le -\frac{5(\theta/2-\eta)}{\eta+\theta}\,d_{\mathcal C}
\le -d_{\mathcal C}.
\end{aligned}
$$

The decrease in the potential pays for adding one translate, and $F'$ strictly contains $F$, a contradiction. It follows that $\theta\le4/b^2$ and the total cost of the translates is at most $5D_0\log(1+b^2)$. [General lemma on choosing few translates](/proof/notes?file=src%2FNew%2FHeights%2FOneDeterminant.lean#l97-exists_few_translates) · [Lean source · Maximal choice and potential estimate](/?file=src%2FNew%2FHeights%2FOneDeterminant.lean&view=source&end=111#L94) · [Proof that few translates give the required dimension](/proof/notes?file=src%2FNew%2FEndgame%2FShortAndEnough.lean#l173-dataenough_forms)

Since $S$ spans the ramified column space and $q_*\ne0$, the family $\{B_s\phi:s\in J,\ \phi\in S\}$ spans $F$. Choose a basis from this family, with $n=\dim F\ge(1-4/b^2)D_0$. The short forms lemma gives $\delta\le|J|d_{\mathcal C}\mathcal B$ and the squared norm bound $e^h$ for each lifted vector. The bound on the cost of the translates gives the required bound on $\delta$, and Hadamard's inequality for the Gram determinant gives the bound $e^{nh}$. [Lean source · Choosing an independent family from the translated images](/?file=src%2FNew%2FEndgame%2FLongForms.lean&view=source&end=92#L82) · [Hadamard bound for squared covolume and its proof](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean#l229-levelplaceslevelformcovolumesq_le)

### Volume ratios and a lower bound for covolume

**Lemma (Lower bound for the covolume of integral forms).** Let $y_1,\dots,y_n$ be independent row vectors with $n\ge(1-4/b^2)D_0$ and logarithmic integrality index at most $\delta$. Suppose the squared covolume of the untwisted lifts is at most $e^V$ under each complex automorphism $\sigma$. Then

$$
D_0(H-3\ell)\le V+2\delta.
$$

[Lean source · `Data.integral_forms_long`](/?file=src%2FNew%2FEndgame%2FLongForms.lean&view=source&end=71#L63)

#### Choice of twists and heights

**Proof.** Use $\iota=(p,\jmath)$ to index a prime $p$ and a field isomorphism $\jmath$ from $\mathbb C$ to $\overline{\mathbb Q}_p$. The existence lemma for families of twists gives a single family $(\vartheta_\iota)_\iota$ satisfying `IsFitFamily`. For each $\iota$, the level norm of $\vartheta_\iota$ is coprime to $p$, so the preceding local index estimate applies to that twist. [Proof of the choice of a family of twists](/proof/notes?file=src%2FNew%2FSelmer%2FFitTwistsExist.lean#l24-exists_isfitfamily)

For a fixed lifting step $j$, there are local budgets $(\eta_p)_p$ indexed by primes $p$, with $\sum_{p\in U}\eta_p\le B_0=\mathcal B/(mk)$ for every finite set of primes $U$. At every embedding $\jmath$ above the same prime $p$, the same $\eta_p$ bounds the denominators of lifted good forms and of the rank-one comparison forms. The height bound for the inverse ratio of ramified $L$-values also holds for this family of twists. [`Data.IsFitFamily`](/proof/notes?file=src%2FNew%2FSelmer%2FFitTwists.lean#l256-dataisfitfamily)

For a family of complex numbers $Y=(Y_\iota)_\iota$, the height bound $\operatorname{HeightLe}(C,Y)$ means that there are a common auxiliary number $a_0\ne0$, an archimedean bound $\alpha$, and local bounds $u_p$ such that

$$
|\sigma(a_0)|\le e^\alpha,\qquad
|\jmath(a_0Y_\iota)|_p\le e^{u_p},\qquad
\alpha+\sum_{\substack{p<L\\p\ \mathrm{prime}}}u_p\le C
\quad(L\text{ sufficiently large}) .
$$

When two families are multiplied, the auxiliary numbers multiply and the logarithmic bounds add. Thus the height bounds add. Put $\mathfrak z(\vartheta)=\det(\Theta_\vartheta^*\Theta_\vartheta)$ for the squared volume of the chain of lifts. Injectivity of the chain gives $\mathfrak z(\vartheta)\ne0$. Define

$$
Q_\iota=\frac{\mathfrak z(\vartheta_\iota)}{\mathfrak z(1)}.
$$

We bound the heights of $Q$ and $Q^{-2}$ separately. [Definition of height](/proof/notes?file=src%2FNew%2FHeights%2FHeights.lean#l21-heightle) · [Proof of additivity of height bounds](/proof/notes?file=src%2FNew%2FHeights%2FHeights.lean#l47-heightlemul) · [Definition of squared volume](/proof/notes?file=src%2FNew%2FRows%2FRowVolume.lean#l30-data%F0%9D%94%B7) · [Proof of nonvanishing of the squared volume](/proof/notes?file=src%2FNew%2FRows%2FRowVolume.lean#l37-datavolume_iota_eq_prod_liftvolume)

#### Gram determinants for the forward volume ratio

Under the hypotheses on the family of row vectors, $Q$ has height at most $V+2\delta+D_0b$ for every suitable family of twists.

Put $k_0=D_0-n$. The coarse row lemma gives a spanning family of forms and a nonzero correction factor $c_{\rm row}(\vartheta)$. When the prime at $\iota$ is coprime to the level norm of the twist, multiplying by $\gamma_\iota=c_{\rm row}(\vartheta_\iota)/c_{\rm row}(1)$ makes the twisted lifts of these forms integral. Project to the good forms in the row space. Integrality is preserved and the squared norms of the untwisted lifts under all $\sigma$ are at most $e^\omega$, where $\omega=x^{99}+x_1^2b^2$. The first term comes from the projection and the second from the coarse row lemma. The projection is onto the row space, so the projected forms span it. The basis extension lemma gives $k_0$ additional vectors $z_a$ from these forms such that $\mathbf x=(y_1,\dots,y_n,z_1,\dots,z_{k_0})$ is a basis of the row space. [Construction of the coarse row vectors](/proof/notes?file=src%2FNew%2FExchange%2FCrudeRows.lean#l191-datacrude_rows) · [Why the projection preserves integrality](/proof/notes?file=src%2FNew%2FRows%2FMonomialCoefficientVector.lean#l47-datagoodprojtranslate_mem_integralforms) · [Norm bound for the projection](/proof/notes?file=src%2FNew%2FRows%2FMonomialCoefficientVector.lean#l58-datanormsqat_goodprojtranslate_le) · [Proof of basis extension from a spanning set](/proof/notes?file=src%2FNew%2FHeights%2FOneDeterminant.lean#l115-exists_extend_basis_of_span_eq_top)

Let $G_\vartheta$ be the Gram matrix of the lifted family $\Theta_\vartheta\mathbf x$. For the given inner product on the row space, $\det G_\vartheta$ is $\mathfrak z(\vartheta)$ times the Gram determinant of $\mathbf x$. The latter is nonzero, so $\det G_1\ne0$ and $Q_\iota=\det G_{\vartheta_\iota}/\det G_1$. For each $\sigma$, Hadamard's inequality bounds the squared covolume of the additional vectors by $e^{k_0\omega}$. Fischer's inequality combines this Gram block with that of the original family, giving squared covolume at most $e^{V+k_0\omega}$ for $\Theta_1\mathbf x$ under $\sigma$. The conjugate Gram determinant lemma bounds $|\sigma(\det G_1)|$ by the geometric mean of the squared covolumes corresponding to $\mathrm{conj}\circ\sigma\circ\mathrm{conj}$ and $\sigma$. Hence the same $e^{V+k_0\omega}$ also bounds $|\sigma(\det G_1)|$. [Full Gram determinant and change of basis](/proof/notes?file=src%2FNew%2FHeights%2FOneDeterminant.lean#l129-one_determinant) · [Covolume bound after adding vectors](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean#l237-levelplaceslevelformcovolumesq_elim_le) · [Proof of the conjugate Gram determinant bound](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean#l219-levelplaceslevelformnorm_map_det_gram_le)

Fix $\iota=(p,\jmath)$ and the twist $\vartheta_\iota$. The index bound gives $e_p$ indexed by primes, with sum at most $\delta$ over any finite set of primes. The embeddings $\jmath$ and $\jmath\circ\mathrm{conj}$ lie above the same prime $p$, and $p$ is coprime to the level norm of the twist. At either embedding we can therefore recombine the vectors $y$ so that their twisted lifts are integral and the local absolute value of the recombination determinant is at least $e^{-e_p}$. Add the diagonal block $\gamma_\iota I_{k_0}$ to each recombination matrix to obtain $M_+$ and $M_-$. The recombined full basis has integral lifts at $\jmath$ and $\jmath\circ\mathrm{conj}$, respectively. [Definition of the local index bound](/proof/notes?file=src%2FNew%2FEndgame%2FShortAndEnough.lean#l130-dataindexle)

At the chosen places over the two auxiliary primes the final level reduces to the identity matrix, so it is contained in the selected principal congruence subgroup. The rank of the final unitary space is at most the column-side rank $n_m$ of step $m$, and hence satisfies the bound $2n_m$ in the trivial stabilizer lemma. The double-coset stabilizers at this level are therefore trivial. In the local pairing lemma we may take $1$ as the integer clearing denominators. Put the family recombined by $M_-$ on the conjugate-linear side of the inner product and that recombined by $M_+$ on the other side. This gives the mixed Gram matrix $\overline{M_-}\,G_{\vartheta_\iota} M_+^{\mathsf T}$. Its entries are integral at $\jmath$, so the local absolute value of its determinant is at most $1$. [Proof that the stabilizers are trivial](/proof/notes?file=src%2FNew%2FData%2FChosenPlaceLevels.lean#l67-dataclassaut_eq_bot_of_le_chosenlevel) · [Proof of local integrality of the pairing](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean#l192-levelplaceslevelformnorm_inner_le_one)

Multiplicativity of the determinant gives

$$
|\jmath(\det G_{\vartheta_\iota})|_p\,
|(\jmath\circ\mathrm{conj})(\det M_-)|_p\,
|\jmath(\det M_+)|_p\le1 .
$$

The product of the local absolute values of the two recombination determinants is at least $e^{-2e_p}|\jmath(|\gamma_\iota|^2)|_p^{k_0}$. The purpose of using both embeddings is to obtain $\overline{\gamma_\iota}\gamma_\iota=|\gamma_\iota|^2$. Hence

$$
\bigl|\jmath\bigl(\det G_1\cdot Q_\iota\,(|\gamma_\iota|^2)^{k_0}\bigr)\bigr|_p
\le e^{2e_p}.
$$

Take $\det G_1$ as the common auxiliary number and combine the archimedean estimate with $\sum_p e_p\le\delta$ on any finite set of primes. This gives the height bound $V+k_0\omega+2\delta$ for $Q_\iota(|\gamma_\iota|^2)^{k_0}$. [Deriving the height bound from the mixed Gram determinant](/proof/notes?file=src%2FNew%2FHeights%2FOneDeterminant.lean#l129-one_determinant)

The coarse row lemma also gives the height bound $g_{\rm row}=4m^2t_D x^{999}$ for $|\gamma_\iota|^{-2}$, where $t_D=D.t$. Multiplying back by $(|\gamma_\iota|^{-2})^{k_0}$ gives the height bound $V+2\delta+k_0(\omega+g_{\rm row})$ for $Q$. The scale conditions give $\omega+g_{\rm row}\le b^3/4$. Since $k_0\le 4D_0/b^2$, the total cost of extending the basis is at most $D_0 b$. Thus

$$
\operatorname{HeightLe}\bigl(V+2\delta+D_0b,\ Q\bigr).
$$

[Height of the correction factor for coarse rows](/proof/notes?file=src%2FNew%2FExchange%2FCostOfSquares.lean#l17-datacostssquares) · [Comparisons among the logarithmic scales](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l121-datale_of_haslogbound) · [Lean source · `Data.heightLe_volume_rows`](/?file=src%2FNew%2FEndgame%2FLongForms.lean&view=source&end=58#L39)

#### Inverse volume ratio for a single lift

The determinant bound at finite places uses an Auerbach basis. At archimedean places, bound the eigenvalues of the compressed Gram operator individually and multiply the bounds. [Local and archimedean bounds for a single lift](/proof/notes?file=src%2FNew%2FRows%2FLiftVolumeHeight.lean)

Fix a step $j$. Let $U_\nu$ be the lift at this step on the good forms with twist $\nu$, and put $\lambda_j(\nu)=\det(U_\nu^*U_\nu)$ and $\nu_\iota=\vartheta_\iota^j$. The comparison forms lemma gives a map $\Xi_\nu$ from the tableau space to the target of the lift, a surjection $A_j$ independent of $\nu$, and a nonzero scalar $\gamma_\nu$ satisfying

$$
U_\nu^*\Xi_\nu=\gamma_\nu A_j,\qquad
|\gamma_\nu/\gamma_1|^2=\frac{\Gamma_j(\nu)}{\Gamma_j(1)} ,
$$

Here $\Gamma_j$ is the product of the Hecke values at this step. Let $L_\nu=\operatorname{im}U_\nu$, write $a_j$ for the normalization factor `smallHookNumber` in the source, and put $d_\nu=\det(a_j\operatorname{pr}_{L_\nu}\Xi_\nu\Xi_\nu^*|_{L_\nu})$. Regard $U_\nu$ as an isomorphism onto $L_\nu$, compose with the adjoints in the identity, and take determinants to obtain

$$
\lambda_j(\nu)d_\nu
=a_j^{D_0}|\gamma_\nu|^{2D_0}\det(A_jA_j^*).
$$

The surjectivity of $A_j$ makes the right-hand side nonzero. Divide the identities for the trivial twist and for $\nu_\iota$ to obtain

$$
\frac{\lambda_j(1)}{\lambda_j(\nu_\iota)}
=\frac{d_{\nu_\iota}}{d_1}
\left(\frac{\Gamma_j(\nu_\iota)}{\Gamma_j(1)}\right)^{-D_0}.
$$

[Construction of the comparison forms and the adjoint identity](/proof/notes?file=src%2FNew%2FRows%2FComparisonForms.lean#l200-exists_comparison_forms) · [Determinant of the compressed Gram operator](/proof/notes?file=src%2FNew%2FRows%2FLiftVolumeHeight.lean#l35-datadet_compressedgramop) · [Division to obtain the ratio for one step](/proof/notes?file=src%2FNew%2FRows%2FLiftVolumeHeight.lean#l103-dataheightle_liftvolume_ratio)

Let $r_{\rm rk}=D.r$ be the target rank. Archimedean norm bounds for the comparison forms control each eigenvalue of the compressed operator, giving $|\sigma(d_1)|\le\exp(2D_0 r_{\rm rk}B_0)$. At finite places, integrality of the comparison forms and the denominator bound for the twist give $|\jmath(d_{\nu_\iota})|_p\le\exp(D_0 r_{\rm rk}\eta_p)$. Take $d_1$ as the auxiliary number and use $\sum_p\eta_p\le B_0$ on any finite set of primes to obtain the height bound $3D_0 r_{\rm rk}B_0$ for $d_{\nu_\iota}/d_1$. [Proof of the determinant bound at finite places](/proof/notes?file=src%2FNew%2FRows%2FLiftVolumeHeight.lean#l47-datanorm_det_compressedgramop_padic_le) · [Proof of the archimedean determinant bound](/proof/notes?file=src%2FNew%2FRows%2FLiftVolumeHeight.lean#l76-datanorm_det_compressedgramop_arch_le) · [Combining the bounds into a height estimate](/proof/notes?file=src%2FNew%2FRows%2FLiftVolumeHeight.lean#l103-dataheightle_liftvolume_ratio)

**The cost of one direction.** Write $S_0=\sum_\tau\operatorname{jetSize}(w_0(\tau))$, where $w_0$ is the integer weight at the initial stage. The cost of a single direction is $\mathscr U=S_0-2\sum_p F_p\log p$, since the prime sum at the nominal weights is the sum of the local divisibility contributions. For the inverse ratio of rank-one $L$-values, the squared norm of the trivial lift gives a height contribution $B_0-S_0$. An auxiliary ramified ratio contributes $2x^{999}$, and the remaining archimedean and finite comparisons give $3B_0+2\sum_p F_p\log p$. Here $3B_0$ comes from the archimedean $2B_0$ and the denominator budget $B_0$. Adding and using $x^{999}\le B_0$ gives $6B_0-\mathscr U$. [Definition of the cost of a single direction](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l151-datadircost) · [Proof that the global prime sum splits into local contributions](/proof/notes?file=src%2FNew%2FColumns%2FSizeEstimates.lean#l29-dataprimesum_eq_sum_localask) · [Height bound for the trivial rank-one lift](/proof/notes?file=src%2FNew%2FRows%2FSeparation.lean#l83-dataheightle_norm_triviallift_sq) · [Height bound for the inverse rank-one ratio](/proof/notes?file=src%2FNew%2FRows%2FHeckeValueHeight.lean#l154-dataheightle_inv_ratio)

The product of Hecke ratios contains $k/2$ of these rank-one ratios, contributing $k(6B_0-\mathscr U)$ after squaring. The remaining $5m$ ramified factors each have height at most $x^{999}$, contributing at most $10m x^{999}$ after squaring. Multiply the height bound by $D_0$ and add the height bound for the determinant ratio to obtain the following bound for the inverse volume ratio of one step

$$
\begin{aligned}
C_j&=D_0\!\left[3r_{\rm rk}B_0+10m x^{999}+k(6B_0-\mathscr U)\right]\\
&\le D_0 k\bigl((\log b)B_0-\mathscr U\bigr).
\end{aligned}
$$

The last step uses the scale conditions to absorb the positive error terms, retaining the main term $-D_0 k\mathscr U$ for each step. [Number of factors in the Hecke product](/proof/notes?file=src%2FNew%2FRows%2FSeparation.lean#l47-dataheckecount) · [Height bound for the product of Hecke values](/proof/notes?file=src%2FNew%2FRows%2FHeckeValueHeight.lean#l223-dataheightle_inv_heckevalueprod_div) · [Height bound for the inverse volume ratio of a single step](/proof/notes?file=src%2FNew%2FRows%2FLiftVolumeHeight.lean#l103-dataheightle_liftvolume_ratio)

#### Inverse squared-volume ratio for the chain of lifts

Multiplying the steps requires comparing the terminal-level index and three weight constants, and matching the determinant of the same Hecke operator on two spaces of good forms. [Proof of the volume formula for the chain of lifts](/proof/notes?file=src%2FNew%2FRows%2FRowVolume.lean#l37-datavolume_iota_eq_prod_liftvolume)

The volume of the chain satisfies

$$
\mathfrak z(\vartheta)
=|c(\vartheta)|^{D_0}\prod_{j=1}^m\lambda_j(\vartheta^j).
$$

The product formula comes from comparing inner products. At each step the inner product is a scalar times the pairing given by a Hecke operator. The determinant of the Gram operator of the chain factors as the product of the determinants of the single-step operators. The spaces of good forms on the different unitary groups give the same corresponding Hecke determinants. This permits comparison with the volumes of the individual lifts, with the remaining normalizations included in $c(\vartheta)$. [Construction of the common Hecke operator](/proof/notes?file=src%2FNew%2FTrace%2FGoodFormTransfer.lean#l27-dataexists_common_hecke_rallis) · [Inner-product decomposition for the chain of lifts](/proof/notes?file=src%2FNew%2FExchange%2FTriangleNorms.lean#l54-istriangleinner_weightedchain_eq) · [Proof of the transfer of Hecke determinants](/proof/notes?file=src%2FNew%2FTrace%2FGoodFormTransfer.lean#l94-datadet_heckeongood_eq) · [Proof of the volume formula for the chain of lifts](/proof/notes?file=src%2FNew%2FRows%2FRowVolume.lean#l37-datavolume_iota_eq_prod_liftvolume)

Thus $Q_\iota^{-2}$ is the product of $|c(\vartheta_\iota)/c(1)|^{-2D_0}$ and the squares of the individual inverse ratios. Adding the single-step bounds and using $mkB_0=\mathcal B$ and $mk\mathscr U=H$ gives height at most $D_0(\ell-H)$ for the product of the inverse ratios. The normalization factor $|c(\vartheta_\iota)/c(1)|^{-2}$ has height at most $2m^2t_D x^{999}\le 2\ell$. Squaring the former product and raising the latter factor to the $D_0$th power gives

$$
\operatorname{HeightLe}\bigl(2D_0(2\ell-H),\ Q^{-2}\bigr).
$$

[Lean source · Adding the single-step heights and applying the normalization](/?file=src%2FNew%2FEndgame%2FLongForms.lean&view=source&end=32#L16)

#### Obtaining the lower bound from the product formula

If the constant family $1$ has height at most $C$, then $C\ge0$. Fix a prime. The common auxiliary number $a_0$ has a uniform local absolute value bound under all field isomorphisms at that prime. The algebraicity lemma therefore implies that $a_0$ is algebraic. Take the norm of $a_0$ from $\mathbb Q(a_0)/\mathbb Q$. All embeddings are covered by the height bounds. Thus the logarithms of the archimedean and finite absolute values of that rational number, each divided by the extension degree, are at most $\alpha$ and $u_p$, respectively. For a sufficiently large finite cutoff, the product formula gives $0\le\alpha+\sum_{p<L}u_p\le C$. [Proof that local boundedness implies algebraicity](/proof/notes?file=src%2FLib%2FCM%2FGenus%2FQuadraticZeta.lean#l17-isalgebraic_of_padic) · [Proof of the product formula for rational numbers](/proof/notes?file=src%2FNew%2FHeights%2FHeights.lean#l28-log_product_formula) · [Proof of nonnegativity of the height](/proof/notes?file=src%2FNew%2FHeights%2FHeights.lean#l65-heightlenonneg)

For the same family of twists, double the height bound for $Q$ and add the height bound for $Q^{-2}$. Both volumes are nonzero, so pointwise $Q^2Q^{-2}=1$. Nonnegativity of the height of the constant family $1$ gives

$$
0\le 2(V+2\delta+D_0 b)+2D_0(2\ell-H).
$$

Rearranging yields $D_0(H-2\ell-b)\le V+2\delta$. Since $D_0\ge0$ and the scale conditions give $b\le\ell$, it follows that $D_0(H-3\ell)\le V+2\delta$. $\square$ [Height bound for the forward volume ratio](#正向体积比的-gram-行列式) · [Height bound for the inverse squared-volume ratio](#提升链的逆平方体积比) · [Height bounds for powers](/proof/notes?file=src%2FNew%2FHeights%2FHeights.lean#l59-heightlepow)

### Combining the bounds

[Lean source · star_inequality](/?file=src%2FNew%2FMain.lean&view=source&end=145#L121)

**Main inequality.** For the admissible data above, $mr\le(\log b)^2\mathcal B$.

**Proof.** Take $V=nh$ for the independent family constructed above. Then $D_0(H-3\ell)\le nh+2\delta$. From $h=H-mr+\ell$ and $\ell>0$ we get $-h\le |H|+m|r|\le b^2x^{99}$. The identity $nh=D_0h+(D_0-n)(-h)$ and the bound $0\le D_0-n\le4D_0/b^2$ give

$$
D_0(H-3\ell)\le D_0h+4D_0 x^{99}+2\delta.
$$

[Proof of the coarse bounds for the main height and the remainder](/proof/notes?file=src%2FNew%2FEndgame%2FShortAndEnough.lean#l74-dataabs_mainheight_add_remainder_le) · [Lean source · Choosing $V=nh$ and bounding the dimension loss](/?file=src%2FNew%2FMain.lean&view=source&end=140#L121)

Divide by $D_0$ and substitute $h=H-mr+\ell$. The main height $H$ cancels from the two sides. The upper bound for $\delta$ and the scale comparisons give

$$
mr\le4\ell+4x^{99}+10\log(1+b^2)\mathcal B
\le(\log b)^2\mathcal B.
$$

[Lean source · Cancellation of the main height in `star_inequality`](/?file=src%2FNew%2FMain.lean&view=source&end=145#L141)

## Upper bound for the prime-counting remainder

**Lemma.** For the fixed parameters $M,d$ of the preceding section and $0<\varepsilon<1/100$, all sufficiently large $x$ satisfy

$$
R_{d,M}(x)\le x^{8\varepsilon-1/2}.
$$

**Proof.** The existence lemma provides initial data $D$ for every sufficiently large $x$. Put $t=10^6\log x$. Since $t\to\infty$, we may require $t$ to exceed the threshold for the long-window lemma. Here $T>0$, $\log b=x^\varepsilon>0$, and $W\ge T/\log b$, so $W>0$. Hence $c=T/W$ satisfies $0<c\le x^\varepsilon\le e^t$. The fixed parameters ensure $d\equiv7\pmod8$ and $(d,M)=1$. Thus both $E(v)=R_M(e^v)$ and $E'(v)=R_1(e^v)$ satisfy the analytic conditions of the long-window lemma. Apply it to choose $u\in[t,t^2]$ and put $x_1'=e^u$. Then

$$
R_M(x_1')-\frac{T}{W}R_1(x_1')\le e^{-t}=x^{-10^6}.
$$

[Proof of existence of admissible data](/proof/notes?file=src%2FNew%2FData%2FDataExist.lean#l49-exists_data) · [Proof that both remainders meet the analytic conditions](/proof/notes?file=src%2FNew%2FEndgame%2FPrimeError.lean#l69-ispolar_primeerror) · [Long-window lemma and proof](#长窗口内的第二尺度)

The inequalities $t\le u\le t^2\le\log x_1$ show that the new scale satisfies the three admissibility conditions

$$
10^6\log x=t\le u,\qquad
10^6u\le 10^6\log x_1\le\log b,\qquad
6\log u\le6\log\log x_1\le\log\log b.
$$

Replace the logarithm of the second scale in $D$ by $u$ to obtain admissible data $D'$. The remaining admissibility conditions are independent of the second scale. The quantities $A,T,W,m,f,\mathcal B$ are determined by $x,b$ and the original discrete parameters, so the same notation applies. Write $r'$ for the remainder computed using $D'$. [Admissibility conditions for the data](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l22-data) · [Lean source · Checking the scale conditions for the new data](/?file=src%2FNew%2FMain.lean&view=source&end=163#L155)

Apply the remainder identity to $D'$ and solve for $R_M(x)$. Since $m\ge\sqrt{x}>0$, $A\ge xb>0$, and $W>0$, the main inequality $mr'\le(\log b)^2\mathcal B$ and the long-window estimate give

$$
\begin{aligned}
R_M(x)
 &=\frac{r'}{AW}+R_M(x_1')-\frac{T}{W}R_1(x_1')\\
 &\le\frac{(\log b)^2\mathcal B}{mAW}+x^{-10^6}
 =\frac{f(\log b)^5}{mW}+x^{-10^6}.
\end{aligned}
$$

By $f=T\varphi(M)$, $W\ge T/\log b$, $m\ge\sqrt x$, and $\log b=x^\varepsilon$, the right-hand side is at most $\varphi(M)x^{6\varepsilon-1/2}+x^{-10^6}$. For $x\ge1$ we have $x^{-10^6}\le x^{6\varepsilon-1/2}$. Since $\varepsilon>0$ and $M$ is fixed, sufficiently large $x$ satisfy $\varphi(M)+1\le x^{2\varepsilon}$. Therefore $R_M(x)\le x^{8\varepsilon-1/2}$. [Remainder identity and proof](#参数与余项恒等式) · [Main inequality and proof](#合并两端估计) · [Lean source · `eventually_primeError_le_rpow`](/?file=src%2FNew%2FMain.lean&view=source&end=167#L149)

## Choosing zero-free quadratic twists

### The zero-density estimate

[Lean source · zero_density_quadTwist](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=187#L147)

**Lemma.** Fix $M\ge1$, a character $\xi$ modulo $M$, a number $\eta>0$, and a real number $y$. For a prime $d\equiv7\pmod8$ with $(d,M)=1$, call $d$ bad for $\xi$ if $\widetilde L(s,\xi_d)$ has a zero with $\operatorname{Re}s\ge\tfrac12+9\eta$ and $|\operatorname{Im}s|\le y$. Write $B_\xi(X)$ for the number of such primes at most $X$. Then $B_\xi(X)=O(X^{1-\eta/2})$. The implied constant may depend on the fixed $\xi,\eta,y$. The bad set is empty when $y<0$. [Lean source · `zero_density_quadTwist`](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=149#L142)

#### Reduction to primitive twists

**Proof.** Let $\psi$ be the primitive character inducing $\xi$, with conductor $q_0\mid M$. Put $\psi_d=\psi\chi_d$, where $\chi_d(n)=(n/d)$. The character $\chi_d$ is nonprincipal modulo the prime $d$, so its conductor is $d$. The two conductors are coprime. If $q'$ is the conductor of $\psi_d$, then $q'\mid q_0d$. Lift all the characters to modulus $q_0d$ and use $\psi=\psi_d\chi_d^{-1}$ and $\chi_d=\psi_d\psi^{-1}$. The conductor of a product divides the least common multiple of the two conductors, giving $q_0\mid q'd$ and $d\mid q'q_0$, respectively. Coprimality gives $q'=q_0d$, so $\psi_d$ is primitive and nonprincipal. Since $\chi_d(-1)=-1$, we also have $\psi_d(-1)=-\psi(-1)=(-1)^j$, where $j\in\{0,1\}$ depends only on $\psi$. [Proof of existence of the inducing primitive character](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FZeroSymmetry.lean#l21-exists_isprimitive_changelevel_eq) · [Proof that the quadratic twist is nonprincipal](/proof/notes?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean#l26-quadtwist_ne_one) · [Lean source · Fixed parity](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=154#L150) · [Lean source · Conductor of the primitive twist](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=187#L181)

The character $\xi_d$ is induced by $\psi_d$ at the larger modulus. The extra Euler factors are $1-\psi_d(p)p^{-s}$, and $|\psi_d(p)p^{-s}|\le p^{-\operatorname{Re}s}<1$ when $\operatorname{Re}s>0$. Both twists are nonprincipal, so the zeros of $\widetilde L(s,\xi_d)$ in the open right half-plane are zeros of $L(s,\psi_d)$. By known nonvanishing on $\operatorname{Re}s\ge1$, the zeros under consideration lie in the compact rectangle $\tfrac12\le\operatorname{Re}s\le1$ and $|\operatorname{Im}s|\le y$. For $X\ge1$ put $T^2=q_0X$. Each primitive twist with $d\le X$ then has conductor $q=q_0d$ at most $T^2$. [Proof of nonvanishing of the Euler factors](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FZeroSymmetry.lean#l14-prod_euler_factor_ne_zero) · [Proof of nonvanishing of the entire normalization for real part at least 1](/proof/notes?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean#l55-entirel_ne_zero) · [Lean source · Changing the modulus and bounding the conductor](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=173#L155)

#### A zero forces a large tail integral

[Lean source · three_lines_bound_of_LFunction_eq_zero](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=69#L25)

Use the parity $j$ above to define the Gaussian, theta series, and tail integral. Write $\mu_{\rm Mob}$ for the Möbius function and $\mathcal M f(z)=\int_0^\infty f(t)t^{z-1}\,dt$ for the Mellin transform.

$$
\begin{aligned}
g_j(t)&=t^j e^{-\pi t^2},
&\Theta_c(t)&=\sum_{n\ge1}c(n)g_j(nt),\\
I_T(c)&=\int_{1/T}^{\infty}|\Theta_c(t)|\,\frac{dt}{\sqrt t},
&\Gamma_j(z)&=\mathcal M g_j(z).
\end{aligned}
$$

Taking the Mellin transform term by term with the change of variable $u=nt$ gives $\mathcal M\Theta_c(z)=\Gamma_j(z)\sum_{n\ge1}c(n)n^{-z}$, initially for $\operatorname{Re}z>1$. For the nonprincipal character $\psi_d$, analytic continuation gives $\mathcal M\Theta_{\psi_d}(z)=\Gamma_j(z)L(z,\psi_d)$ on $\operatorname{Re}z>0$. Put $f(t)=\mathbf1_{t>1/T}\Theta_{\mu_{\rm Mob}\psi_d}(t)$ and consider

$$
F(z)=\Gamma_j(z)^2-\Gamma_j(z)L(z,\psi_d)\mathcal M f(z).
$$

The function $F$ is bounded on the strip $\tfrac12\le\operatorname{Re}z\le2$ and holomorphic in its interior. This follows from the exponential decay bounds for the two theta transforms, with the truncated function $f$ satisfying $|f(t)|\le3T e^{-t}$. At $L(s,\psi_d)=0$, we have $F(s)=\Gamma_j(s)^2$. [Definitions of the theta series and tail integral](/proof/notes?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean#l19-gaussiantheta "Starts at the first subsection for these definitions or lemmas") · [Mellin formula for the theta series of a character and proof](/proof/notes?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean#l158-mellin_gaussiantheta_char) · [Lean source · Constructing the function for the three-lines theorem](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=47#L34)

The auxiliary lemmas derive the Mellin formula and the theta decay bounds using Gaussian Poisson summation, parity, Gauss sums, and a change of variable at small scales. [Full derivation for the theta series](/proof/notes?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean)

**Left boundary.** On $\operatorname{Re}z=\tfrac12$ the Mellin kernel has absolute value $t^{-1/2}$, so $|\mathcal M f(z)|\le I_T(\mu_{\rm Mob}\psi_d)$. For the primitive nonprincipal character $\psi_d$, the theta transformation of the same parity replaces $\psi_d$ with its conjugate. Since $g_j$ is real-valued, conjugating the character leaves the absolute value of the theta series unchanged. Thus $|\Theta_{\psi_d}(t)|=(\sqrt q\,t)^{-1}|\Theta_{\psi_d}(1/(qt))|$. On $0<t<1/T$, change variables by $u=1/(qt)$ to get $(\sqrt q\, t)^{-1}t^{-1/2}|dt|=u^{-1/2}\,du$. Since $q\le T^2$ gives $T/q\ge1/T$, the full integral is at most $2I_T(\psi_d)$, and hence $|\Gamma_j(z)L(z,\psi_d)|\le2I_T(\psi_d)$. If the sum of the two tail integrals is at most $T^{2\eta}$, then $2I_T(\psi_d)I_T(\mu_{\rm Mob}\psi_d)\le T^{4\eta}$. Boundedness of $\Gamma_j$ on the strip gives $|F(z)|\ll T^{4\eta}$. [Proof of the theta transformation formula](/proof/notes?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean#l139-norm_gaussiantheta_functional_equation) · [Change of variables for the small-scale tail estimate](/proof/notes?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean#l168-thetatailintegral_zero_le_two_mul) · [Lean source · Left boundary estimate](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=55#L48)

**Right boundary.** On $\operatorname{Re}z=2$ the Dirichlet series converge absolutely, and $L(z,\psi_d)\sum_{n\ge1}\mu_{\rm Mob}(n)\psi_d(n)n^{-z}=1$. Use the two full Mellin transforms to express $\Gamma_j(z)^2$ and subtract the truncated term to obtain

$$
F(z)=\mathcal M\Theta_{\psi_d}(z)\int_0^{1/T}
              \Theta_{\mu_{\rm Mob}\psi_d}(t)t^{z-1}\,dt.
$$

Because $|\Theta_c(t)|\le 3 e^{-t}/t$ for $|c(n)|\le1$, the absolute values of the two factors are at most $3$ and $3/T$, respectively. Hence on the right boundary $|F(z)|\le9/T\ll T^{4\eta-1}$. [Gaussian series bound and proof](/proof/notes?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean#l52-summable_and_norm_gaussiantheta_le) · [Lean source · Cancellation and integral bound on the right boundary](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=67#L56)

At the zero $s$, the horizontal interpolation weight is $\theta=(\operatorname{Re}s-\tfrac12)/(2-\tfrac12)\ge6\eta$. By the three-lines theorem and $T\ge1$,

$$
|\Gamma_j(s)|^2=|F(s)|
\ll T^{4\eta(1-\theta)+(4\eta-1)\theta}
=T^{4\eta-\theta}\le T^{-2\eta}.
$$

The function $\Gamma_j(z)=\tfrac12\pi^{-(z+j)/2}\Gamma((z+j)/2)$ is nonzero on $\operatorname{Re}z>0$, so its absolute value on the preceding compact rectangle has a positive lower bound independent of $d$. For sufficiently large $X$, the previous estimate contradicts this lower bound. Thus every bad prime satisfies $I_T(\psi_d)+I_T(\mu_{\rm Mob}\psi_d)>T^{2\eta}$. [Lean source · Three-lines interpolation and its exponent](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=69#L41) · [Proof of the positive lower bound for the gamma factor](/proof/notes?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean#l105-exists_pos_le_norm_gaussianmellin) · [Lean source · Deriving a lower bound for the tail integrals from a zero](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=173#L150)

#### A mean-square bound for the Jacobi symbol

[Lean source · sum_sq_gaussianTheta_jacobiSym_le](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=127#L91)

Let $J(u\mid n)$ be the Jacobi symbol used in the source, with the principal character modulo $2$ at the factor of $2$. For $d\equiv7\pmod8$, quadratic reciprocity and $(2/d)=1$ give $\chi_d(n)=J(-d\mid n)$. The average over positive integers $v\le X$ therefore gives a bound for the twists by primes $d\le X$. Put $c_v(n)=c(n)J(-v\mid n)$ and suppose $|c(n)|\le1$. [Lean source · Quadratic reciprocity for the twist coefficients](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=180#L174)

Write $K_X(r)=\sum_{1\le v\le X}J(-v\mid r)$. Gaussian decay allows termwise expansion of the square. Using multiplicativity of the Jacobi symbol in the denominator gives

$$
\sum_{v\le X}|\Theta_{c_v}(t)|^2
=\sum_{n,m\ge1}c(n)\overline{c(m)}\,g_j(nt)g_j(mt)K_X(nm).
$$

For the terms where $k nm$ is a square for some $k\in\{1,2\}$, write $kn=a b_1^2$ and $m=a b_2^2$ with common squarefree part $a$. Then $|K_X(nm)|\le X\le T^2$. Using $|g_j(u)|\ll_\eta u^{-1/2-\eta}$, the sum over the coefficients is bounded by

$$
\sum_{a,b_1,b_2\ge1} k^{1/2+\eta}(a b_1 b_2)^{-1-2\eta}
$$

The sum converges, so these terms contribute $O(T^2t^{-1-2\eta})$ in total. [Lean source · Expanding the square and using multiplicativity](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=114#L108) · [Lean source · Parametrizing and bounding the square terms](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=123#L94)

In the remaining terms the squarefree part of $nm$ has an odd prime factor $p$. Choose a unit modulo $nm$ that is a quadratic nonresidue at $p$ and is $1$ at each other prime factor. Then $J(\,\cdot\mid nm)$ takes the value $-1$ at this unit, so it is a nonprincipal character. The Pólya–Vinogradov inequality gives $|K_X(nm)|\le2\sqrt{nm}(1+\log(nm))$. Using $|g_j(u)|\ll_\eta u^{-3/2-\eta}$, the absolute sum is bounded by a constant multiple of

$$
t^{-3-2\eta}
\sum_{n,m\ge1}(nm)^{-1-\eta}\bigl(1+\log(nm)\bigr)
\ll_\eta t^{-3-2\eta}.
$$

The last sum converges because $1+\log(nm)\ll_\eta(nm)^{\eta/2}$. For $t\ge1/T$ one has $t^{-3-2\eta}\le T^2t^{-1-2\eta}$. Adding the contributions of the two classes gives

$$
\sum_{v\le X}|\Theta_{c_v}(t)|^2\ll_\eta T^2t^{-1-2\eta}
\qquad(t\ge1/T,\ X\le T^2).
$$

[Proof of Pólya–Vinogradov](/proof/notes?file=src%2FLib%2FAnalytic%2FPolyaVinogradov%2FPolyaVinogradov.lean#l30-polya_vinogradov) · [Lean source · Pólya–Vinogradov](/?file=src%2FLib%2FAnalytic%2FPolyaVinogradov%2FPolyaVinogradov.lean&view=source&end=43#L26) · [Lean source · Partial sums of the Jacobi character](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=87#L71) · [Lean source · Summing the nonsquare terms](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=127#L123)

#### Counting bad primes from the total tail integral

Apply Cauchy–Schwarz for fixed $t$, and interchange the finite sum with the integral to obtain

$$
\begin{aligned}
\sum_{v\le X} I_T(c_v)
&\le \int_{1/T}^{\infty}
\sqrt X\,\Bigl(\sum_{v\le X}|\Theta_{c_v}(t)|^2\Bigr)^{1/2}
\frac{dt}{\sqrt t}\\
&\ll_\eta T^2\int_{1/T}^{\infty}t^{-1-\eta}\,dt
\ll_\eta T^{2+\eta}.
\end{aligned}
$$

Apply the bound with $c(n)=\psi(n)$ and with $c(n)=\mu_{\rm Mob}(n)\psi(n)$. The latter coefficients satisfy $|c(n)|\le1$ since $\mu_{\rm Mob}(n)\in\{-1,0,1\}$ and a character has absolute value at most $1$. The tail integrals are nonnegative, so restricting to the bad primes decreases the sum. Each bad prime contributes at least $T^{2\eta}$, giving $B_\xi(X)T^{2\eta}\ll T^{2+\eta}$. Using $T^2=q_0X$ and the fact that $q_0$ is fixed gives $B_\xi(X)\ll X^{1-\eta/2}$. $\square$ [Lean source · From the mean square to the tail integral](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=140#L129) · [Lean source · Bounds for the Möbius-weighted coefficients](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source#L19) · [Lean source · Summing over bad primes and returning to $X$](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=165#L155)

### Choosing a common twisting prime

**Lemma.** Let $\beta>\tfrac12$ and $y\in\mathbb R$, and let $a$ be a unit class modulo $M$. Suppose every prime $d$ in this class satisfies $d\equiv7\pmod8$ and $(d,M)=1$. There is a single prime $d\equiv a\pmod M$ such that for every $\xi$ modulo $M$ one has

$$
\widetilde L(s,\xi_d)\ne0
\qquad(\operatorname{Re}s\ge\beta,\ |\operatorname{Im}s|\le y).
$$

[Lean source · `exists_entireL_quadTwist_ne_zero`](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=196#L189)

**Union of the bad sets.** Choose $\eta>0$ with $9\eta<\min(1,\beta-\tfrac12)$. A prime whose twist has a zero in the target region has a zero in the larger region of the zero-density estimate. Take the union $\mathcal B$ of the bad sets for the finitely many characters $\xi$ modulo $M$. Its counting function satisfies

$$
\#\{d\in\mathcal B:d\le X\}
\le\sum_{\xi\bmod M}B_\xi(X)\ll X^{1-\eta/2}.
$$

It remains to find a prime in the specified residue class outside the entire union. [Lean source · Choosing $\eta$ and summing over the characters](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=206#L193)

**Convergence of the weighted sum over bad primes.** For $2^k\le d<2^{k+1}$ the weight $(\log d)/d$ is at most $(k+1)\log 2/2^k$. Multiplying by the bound for the number of bad primes in this interval gives a contribution $O((k+1)2^{-k\eta/2})$. Thus $\sum_{d\in\mathcal B}(\log d)/d<\infty$. Lean arranges this as a contradiction. If every prime in the class were bad, the count in that class would also be $O(X^{1-\eta/2})$. The Dirichlet series of its indicator would then converge absolutely at $s=1-\eta/4$. Since $1-\eta/4<1$, it would still be summable at $s=1$ after adding the factor $\log d$. [Lean source · Bounding the abscissa of absolute convergence from the prime count](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=206#L197)

**Divergence of the weighted sum in the specified class.** Let $\Lambda$ be the von Mangoldt function. By character orthogonality, $\sum_{n\equiv a\ (M)}\Lambda(n)n^{-s}$ is a weighted sum of negative logarithmic derivatives of Dirichlet $L$-functions. Since $a$ is a unit, the principal character has weight $1/\varphi(M)$ and contributes the positive pole $1/(\varphi(M)(s-1))$ at $s=1$. The other terms are bounded near $1$. Thus the series is unbounded as the real argument tends to $1$ from above. On the other hand, the contribution of prime powers of exponent at least two satisfies

$$
\sum_p\sum_{j\ge2}\frac{\log p}{p^j}
=\sum_p\frac{\log p}{p(p-1)}<\infty .
$$

If the weighted prime sum in the class were finite, then for all real $s>1$ the inequality $n^{-s}\le n^{-1}$ would bound the full von Mangoldt series by the finite sum at $s=1$, a contradiction. Hence $\sum_{d\equiv a\ (M),\ d\ {\rm prime}}(\log d)/d$ diverges. The project applies Mathlib's `not_summable_residueClass_prime_div` directly. [Lean source · Application of the lemma](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=203#L198) · [Mathlib source · Expansion by logarithmic derivatives](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/LSeries/PrimesInAP.lean#L235-L249) · [Mathlib source · Positive pole and lower bound](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/LSeries/PrimesInAP.lean#L301-L375) · [Mathlib source · Divergence of the weighted prime sum](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/LSeries/PrimesInAP.lean#L377-L410)

**Choosing $d$.** The weighted sum over the whole residue class diverges, while the weighted sum over the bad set converges. Hence the class contains a prime $d\notin\mathcal B$. Since $\mathcal B$ is the union over all $\xi$, the same $d$ gives the required nonvanishing for every $\xi$. $\square$ [Lean source · Existence from divergence and the bound on the union](/?file=src%2FLib%2FAnalytic%2FQuadraticTwist%2FZeroFreeTwist.lean&view=source&end=206#L193)

## Landau's lemma and a one-sided nonvanishing criterion

### Proof of Landau's lemma

[Lean source · IsPolar.landau](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=136#L88)

**Lemma.** Suppose $E$ satisfies `IsPolar`. Thus $E$ is measurable, $|E(v)|\le Ce^v$, and $\Phi(s)=\int_0^\infty E(v)e^{(1-s)v}\,dv$ continues meromorphically from $\operatorname{Re}s>2$. Its poles at $\operatorname{Re}\rho>0$ are at most simple, with residues denoted by $\mathfrak r(\rho)$. Let $\beta>0$ and suppose

$$
E(v)\le e^{(\beta-1)v}\quad(v\text{ sufficiently large}),\qquad
\operatorname{Re}\mathfrak r(u)\ge0\quad(u>\beta,\ u\in\mathbb R).
$$

Then $\mathfrak r(\rho)=0$ for every $\operatorname{Re}\rho>\beta$. [Definition of the polarity conditions](/proof/notes?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean#l34-ispolar) · [Lean source · Statement of `IsPolar.landau`](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=89#L84) · [Proofs of the auxiliary lemmas in this module](/proof/notes?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean)

#### Constructing a nonnegative measure from a one-sided bound

**Proof.** Choose $Y\ge0$ so that the one-sided bound holds for $v\ge Y$. Put $K=\max(1,|C|e^{2Y})$. For $v\ge Y$ we have $E(v)e^v\le e^{\beta v}$. For $0<v<Y$ we have $E(v)e^v\le |C|e^{2v}\le K\le K e^{\beta v}$. Therefore

$$
d\mu(v)=\bigl(K e^{\beta v}-E(v)e^v\bigr)\,dv
\qquad(v>0)
$$

defines a nonnegative measure. For $\operatorname{Re}s>\max(2,\beta)$, both density terms are absolutely integrable after multiplication by $e^{-sv}$. Integrating them separately gives

$$
F(s):=\int_0^\infty e^{-sv}\,d\mu(v)
=\frac{K}{s-\beta}-\Phi(s)=:\Psi(s).
$$

The right-hand side gives a meromorphic continuation of the same $\Psi$. In $\operatorname{Re}\rho>\beta$ the rational term is analytic at $\rho$, so $\Psi$ has residue $-\mathfrak r(\rho)$ there. [Proof that the growth bound gives absolute integrability](/proof/notes?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean#l40-integrableon_laplace_of_abs_le) · [Lean source · Nonnegative density, Laplace transform, and residue](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=106#L90)

#### Identifying the abscissa of convergence

Put $S=\{u\in\mathbb R:\int_0^\infty e^{-uv}\,d\mu(v)<\infty\}$. Since $v>0$ and $\mu\ge0$, if $u$ belongs to $S$, every larger real number also belongs to $S$. Define

$$
a_*=\sup\bigl(\{\beta\}\cup(\mathbb R\setminus S)\bigr).
$$

The set defining the supremum is bounded above because the integral exists sufficiently far to the right. Thus $a_*\ge\beta$ is finite and $(a_*,\infty)\subseteq S$. If $a_*>\beta$, the definition of the supremum and upward closure of $S$ imply that no real $u<a_*$ belongs to $S$. [Lean source · Defining the boundary as a supremum](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=109#L107)

The function $F$ is holomorphic on $\operatorname{Re}s>a_*$. For a point in that half-plane, take a small neighborhood and choose a real $u_0$ smaller than the real parts in the neighborhood and larger than $a_*$. The integral $\int e^{-u_0v}\,d\mu(v)$ is finite. In the neighborhood, $v^k e^{-\operatorname{Re}s\,v}$ is dominated by a constant times $e^{-u_0v}$. Successive differentiation under the integral gives $F^{(k)}(s)=\int_0^\infty(-v)^ke^{-sv}\,d\mu(v)$. We already have $F=\Psi$ on an open half-plane farther to the right. The identity theorem for meromorphic functions shows that $\Psi$ has the holomorphic representative $F$ on all of $\operatorname{Re}s>a_*$. Use this representative for values and derivatives there. [Lean source · Holomorphy of the Laplace transform and the meromorphic identity theorem](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=114#L107) · [Lean source · Integral formula for the derivatives](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=136#L125)

#### The residue sign makes the boundary pole removable

Suppose for contradiction that $a_*>\beta$. As the real argument approaches $a_*$ from the right, $F(u)\ge0$, so

$$
-\mathfrak r(a_*)=\lim_{u\downarrow a_*}(u-a_*)\Psi(u)
              =\lim_{u\downarrow a_*}(u-a_*)F(u)\in[0,\infty).
$$

The sign hypothesis on the real-axis residues also makes this real limit at most zero. Hence $\mathfrak r(a_*)=0$. The function $\Psi$ has at most a simple pole here, so $(s-a_*)\Psi(s)$ extends holomorphically to $a_*$ with value zero. Dividing by the factor $s-a_*$ gives a holomorphic extension of $\Psi$ to a neighborhood of $a_*$. [Lean source · Right-hand limit, sign, and removability](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=123#L118)

#### Taylor expansion extends the convergence to the left

Choose $r_0>0$ such that $\Psi$ is holomorphic on $|s-a_*|<r_0$ and $r_0<a_*-\beta$. Choose reals $z$ and $\sigma$ on opposite sides of $a_*$, with $0<z-a_*<r_0/4$ and $0<a_*-\sigma<r_0/4$. Then $\beta<\sigma<a_*$, so the definition of the boundary gives $\sigma\notin S$. The disc with center $z$ and radius $r_0/2$ contains $\sigma$ and lies in the region of holomorphy, so the Taylor series of $\Psi$ converges at $\sigma$. [Proof of Taylor convergence near a removable singularity](/proof/notes?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean#l78-summable_taylor_of_removable) · [Lean source · Choosing points on the two sides of the boundary](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=129#L124)

Expand $e^{-\sigma v}=e^{-zv}\sum_{k\ge0}(z-\sigma)^kv^k/k!$. Since $z-\sigma>0$ and $\mu$ is nonnegative, monotone convergence justifies termwise integration. Using the integral formula for $F^{(k)}(z)=\Psi^{(k)}(z)$ gives

$$
\begin{aligned}
\int_0^\infty e^{-\sigma v}\,d\mu(v)
&=\sum_{k\ge0}\frac{(z-\sigma)^k}{k!}\int_0^\infty v^ke^{-zv}\,d\mu(v)\\
&=\sum_{k\ge0}\frac{(\sigma-z)^k}{k!}\Psi^{(k)}(z)
<\infty .
\end{aligned}
$$

The two negative signs raised to the $k$th power cancel, so the Taylor terms on the right are precisely the nonnegative integral terms. This gives $\sigma\in S$, a contradiction. Hence $a_*=\beta$. The function $F$ is holomorphic on $\operatorname{Re}s>\beta$ and agrees there with $\Psi$. It follows that all residues of $\Phi=K/(s-\beta)-\Psi$ in that half-plane are zero. $\square$ [Lean source · Termwise integration of a nonnegative series](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=136#L126) · [Lean source · Residues when the abscissa of convergence is $\beta$](/?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean&view=source&end=117#L105)

### Nonvanishing from a one-sided error bound

[Lean source · entireL_ne_zero_of_primeError_le](/?file=src%2FNew%2FEndgame%2FOneSidedCriterion.lean&view=source&end=36#L28)

**One-sided nonvanishing criterion.** Let $\beta>\tfrac12$ and let $a$ be a unit class modulo $M$. Suppose every prime $d$ in that class satisfies $d\equiv7\pmod8$ and $(d,M)=1$, and for each such $d$ the inequality $R_{d,M}(x)\le x^{\beta-1}$ holds for all sufficiently large $x$. Then for every character $\chi$ modulo $M$, $\widetilde L(s,\chi)$ has no zeros in $\operatorname{Re}s>\beta$. [Lean source · `entireL_ne_zero_of_primeError_le`](/?file=src%2FNew%2FEndgame%2FOneSidedCriterion.lean&view=source&end=30#L23)

**Choice of $d$ for a hypothetical zero.** Suppose $\widetilde L(\rho,\chi)=0$ with $\operatorname{Re}\rho>\beta$. Nonvanishing of the entire normalization on $\operatorname{Re}s\ge1$ gives $\beta<\operatorname{Re}\rho<1$. Apply the [lemma on a common twisting prime](#选出共同的扭转素数) with $y=|\operatorname{Im}\rho|$ and fix the resulting $d$. For each $\xi$, $\widetilde L(s,\xi_d)$ is nonzero at $\rho$ and throughout the real interval $(\beta,1)$, since these points all lie in the same half-strip. The error bound was assumed for every prime in the class, so it applies to this $d$. [Lean source · Choosing $d$ and applying the hypothesis](/?file=src%2FNew%2FEndgame%2FOneSidedCriterion.lean&view=source&end=34#L31) · [Proof of nonvanishing of the entire normalization for real part at least 1](/proof/notes?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean#l55-entirel_ne_zero)

**Sign of the residues on the real axis.** Put $E(v)=R_{d,M}(e^v)$ and write $m_\xi(s)$ and $m_{\xi_d}(s)$ for the zero multiplicities of the entire normalizations. By the [residue formula](#积分变换与零点重数), for real $\beta<\sigma<1$ every twisted multiplicity is zero and $\varphi(M)\sigma(1-\sigma)>0$. Thus

$$
\mathfrak r(\sigma)=\frac{\sum_{\xi\bmod M}m_\xi(\sigma)}
{\varphi(M)\sigma(1-\sigma)}\ge0 .
$$

For $\sigma>1$ the transform is holomorphic, so the residue is zero. At $\sigma=1$ the numerator of the integral transform cancels the factor $s-1$. The singularity is removable and the residue is again zero. This covers every real $\sigma>\beta$ required by Landau's lemma. [Residue formula and removability at $1$](#%E7%A7%AF%E5%88%86%E5%8F%98%E6%8D%A2%E4%B8%8E%E9%9B%B6%E7%82%B9%E9%87%8D%E6%95%B0) · [Lean source · Verifying the real-axis sign on either side of $1$](/?file=src%2FNew%2FEndgame%2FOneSidedCriterion.lean&view=source&end=36#L32)

**Contradictory values for the same residue.** Put $x=e^v$. The error hypothesis becomes $E(v)\le e^{(\beta-1)v}$ for sufficiently large $v$. Applying [Landau's lemma](#landau-引理的证明) gives $\mathfrak r(\rho)=0$. The chosen $d$ gives $m_{\xi_d}(\rho)=0$ for each twist, while the hypothetical zero gives $m_\chi(\rho)\ge1$. Hence

$$
\mathfrak r(\rho)
=\frac{\sum_{\xi\bmod M}m_\xi(\rho)}{\varphi(M)\rho(1-\rho)}
\ne0 .
$$

The numerator is a positive integer and the denominator is nonzero since $\beta<\operatorname{Re}\rho<1$. The contradiction rules out such a zero $\rho$. $\square$ [Lean source · Applying Landau after the change of variable](/?file=src%2FNew%2FEndgame%2FOneSidedCriterion.lean&view=source&end=34#L32) · [Proof of the residue formula for the logarithmic derivative](/proof/notes?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean#l64-tendsto_sub_mul_logderiv_entirel) · [Lean source · Contradiction from the nonzero residue](/?file=src%2FNew%2FEndgame%2FOneSidedCriterion.lean&view=source&end=36#L34)

## From right half-plane nonvanishing to the critical line

### Proof of right half-plane nonvanishing

[Lean source · New.grh](/?file=src%2FNew%2FMain.lean&view=source&end=190#L174)

For an argument allowed by the theorem, suppose for contradiction that $L(\rho,\chi)=0$ with $\operatorname{Re}\rho>\tfrac12$. Take

$$
\varepsilon=\frac{\min(\operatorname{Re}\rho,1)-1/2}{51},
\qquad
\beta=\tfrac12+8\varepsilon.
$$

Then $0<\varepsilon<1/100$ and $\tfrac12<\beta<\operatorname{Re}\rho$. Put $M=18480q$ and lift $\chi$ to a character $\chi_M$ modulo $M$. Raising the modulus only multiplies the $L$-function by finitely many Euler factors, so $L(\rho,\chi_M)=0$. If $\chi_M$ is principal, so is $\chi$, and the original hypothesis excludes $\rho=1$. Thus the entire normalization still satisfies $\widetilde L(\rho,\chi_M)=0$. [Lean source · Choosing the exponent and raising the modulus](/?file=src%2FNew%2FMain.lean&view=source&end=180#L174)

Take $a=M/2-1\pmod M$. Since $M$ is divisible by $16$, we have $(M/2-1)^2=M(M/4-1)+1\equiv1\pmod M$. Hence $a$ is a unit, and every prime $d$ in the class is congruent to $7$ modulo $8$ and coprime to $M$. We also have $d+1\equiv M/2\pmod M$, which gives $M\mid 2(d+1)$ and $M\nmid d+1$. This is the odd-multiple condition needed for the parameters $M,d$. Apply the [upper bound for the prime-counting remainder](#素数计数误差上界) to obtain

$$
R_{d,M}(x)\le x^{8\varepsilon-1/2}=x^{\beta-1}
\qquad(x\text{ sufficiently large}).
$$

The [one-sided nonvanishing criterion](#由单侧误差推出无零点) gives $\widetilde L(\rho,\chi_M)\ne0$, contradicting the assumption. $\square$ [Lean source · Unit class, parameters, and the upper bound for the error](/?file=src%2FNew%2FMain.lean&view=source&end=190#L181)

### Corollaries for the critical strip and the Riemann zeta function

Both corollaries use right half-plane nonvanishing. For any modulus and character, $L(s,\chi)$ is nonzero when $\operatorname{Re}s>\tfrac12$, with $s=1$ excluded for the principal character. [Proof of right half-plane nonvanishing](#证明右半平面无零点)

#### Critical-strip zeros of Dirichlet L-functions

Suppose $L(s,\chi)=0$ and $0<\operatorname{Re}s<1$. Since $s\ne1$, right half-plane nonvanishing gives $\operatorname{Re}s\le\tfrac12$.

The zero reflection lemma applies when $\operatorname{Re}s\ne0$ and $s\ne1$. It gives $\gamma_\chi(s)=0$ or $L(1-s,\chi^{-1})=0$. Here $\gamma_\chi(s)=\Gamma_{\mathbb R}(s+a)$, with $a=0$ or $1$ determined by the parity of $\chi$, and $\Gamma_{\mathbb R}(z)=\pi^{-z/2}\Gamma(z/2)$. Since $\operatorname{Re}(s+a)>0$, the gamma factor is finite and nonzero, so $L(1-s,\chi^{-1})=0$. The bound $0<\operatorname{Re}(1-s)<1$ makes the reflected argument different from $1$. Applying right half-plane nonvanishing again gives $1-\operatorname{Re}s\le\tfrac12$. The two inequalities yield $\operatorname{Re}s=\tfrac12$. [Zero reflection lemma and proof](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FZeroSymmetry.lean#l27-lfunction_one_sub_eq_zero) · [Definition of the proposition on zeros in the critical strip](/proof/notes?file=src%2FStatements.lean#l10-dirichletlzerosonline) · [Lean source · `New.zeros_on_line`](/?file=src%2FNew%2FMain.lean&view=source&end=196#L194)

#### Nontrivial zeros of the Riemann zeta function

Suppose $\zeta(s)=0$, with $s$ distinct from $1$ and all negative even integers $-2,-4,\ldots$. The $L$-function of the principal character modulo $1$ is $\zeta$, so right half-plane nonvanishing gives $\operatorname{Re}s\le\tfrac12$. Since $\zeta(0)=-\tfrac12$, we have $s\ne0$. Hence $\Gamma_{\mathbb R}(s)$ is finite and nonzero, and the completed function satisfies $\Lambda_\zeta(s)=\Gamma_{\mathbb R}(s)\zeta(s)=0$.

If $\operatorname{Re}s<\tfrac12$, put $w=1-s$. The completed functional equation $\Lambda_\zeta(1-s)=\Lambda_\zeta(s)$ gives $\Lambda_\zeta(w)=0$. Since $\operatorname{Re}w>\tfrac12$ and $w\ne1$, the gamma factor at $w$ is finite and nonzero. Thus $\zeta(w)=\Lambda_\zeta(w)/\Gamma_{\mathbb R}(w)$ gives $\zeta(w)=0$, contradicting right half-plane nonvanishing for modulus $1$. Therefore $\operatorname{Re}s=\tfrac12$. The completion formula and functional equation used here are Mathlib's `riemannZeta_def_of_ne_zero` and `completedRiemannZeta_one_sub`, respectively. [Definition of the proposition on nontrivial zeros](/proof/notes?file=src%2FStatements.lean#l3-riemannzetazerosonline) · [Lean source · `New.zeta_zeros_on_line`](/?file=src%2FNew%2FMain.lean&view=source&end=204#L200)
