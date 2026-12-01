# Higman's criterion and multiplicative invariants for finite group actions

Let $R$ be a commutative ring, $G$ a topological group and $A$ a discrete $R$-module with continuous $G$ action $\rho_A$. Let $\ell$ be prime.

### L24 DiscreteModule.IsHigmanProjective

For a finite-index subgroup $Q\le G$, choose one representative $g$ of each left coset. We say $A$ satisfies Higman's condition relative to $Q$ if there is an additive endomorphism $\tau$ with $\sum_{gQ\in G/Q}\rho_A(g)\tau\rho_A(g^{-1})=1_A$, where $1_A$ is the identity.

[Lean source](/?file=src%2FLib%2FAdelic%2FCartan%2FProjectiveModules.lean&view=source#L24)

### L27 DiscreteModule.TrivialOn

The subgroup $Q$ acts trivially when $\rho_A(g)a=a$ for every $g\in Q$ and $a\in A$.

[Lean source](/?file=src%2FLib%2FAdelic%2FCartan%2FProjectiveModules.lean&view=source#L27)

### L31 DiscreteModule.FiniteKilledFixedInj

For natural numbers $n,m$ and $z\in G$, the conditions on $A$ are finiteness, $nA=0$, trivial action of $Q$ and injectivity of the endomorphism $\rho_A(z)-m1_A$.

[Lean source](/?file=src%2FLib%2FAdelic%2FCartan%2FProjectiveModules.lean&view=source#L31)

### L37 DiscreteModule.permModule

Let a discrete group $\Delta$ act on a finite set $Y$. Give the functions $A^Y$ a $G\times\Delta$-module structure by

$$
((g,\delta)f)(y)=\rho_A(g)f(\delta^{-1}y).
$$

The pointwise action and permutation of arguments commute. Continuity is checked on each coordinate using finiteness of $Y$, discreteness of $\Delta$ and continuity of the action on $A$.

[Lean source](/?file=src%2FLib%2FAdelic%2FCartan%2FProjectiveModules.lean&view=source&end=38#L37)

### L43 DiscreteModule.FiniteKilledFixedInj.of_isShortExact

Let $0\to A\xrightarrow{\iota}B\xrightarrow{\pi}M\to0$ be short exact and suppose $B$ satisfies the four conditions. Finiteness, annihilation by $n$ and triviality of $Q$ pass to the submodule and quotient through $\iota$ and $\pi$. Put $T=\rho(z)-m1$. On the submodule, $T_Aa=0$ implies $T_B\iota(a)=0$, and the two injectivities give $a=0$. On the quotient, injectivity of $T_B$ gives surjectivity by finiteness. The relation $\pi T_B=T_M\pi$ and surjectivity of $\pi$ make $T_M$ surjective. Since $M$ is finite, $T_M$ is injective.

[Lean source](/?file=src%2FLib%2FAdelic%2FCartan%2FProjectiveModules.lean&view=source&end=48#L43)

### L52 DiscreteModule.FiniteKilledFixedInj.isHigmanProjective_of_coprime

Put $d=[G:Q]$ and suppose $\gcd(d,n)=1$. Choose integers $a,b$ with $an+bd=1$. Take $\tau=b1_A$, which commutes with every $\rho_A(g)$. The sum in Higman's condition equals $bd\,1_A=1_A$ since $nA=0$.

[Lean source](/?file=src%2FLib%2FAdelic%2FCartan%2FProjectiveModules.lean&view=source&end=54#L52)

### L59 DiscreteModule.devissage_induction

Suppose $n=\ell^j$, $P\triangleleft G$ and every $g\in P$ has a power with exponent a power of $\ell$ in $Q$. Let $p$ be a property of modules satisfying the four conditions. Assume it holds for the corresponding modules killed by $\ell$ with trivial $P$ action and passes from the ends of a short exact sequence of the indicated kind to the middle term.

Induct on the length of the finite module $B$. The case $B=0$ follows from the assumed initial case. If $B\ne0$, its additive group is a nontrivial finite $\ell$-group. The image of $P$ on $B$ is also a finite $\ell$-group because every image element has order a power of $\ell$. Otherwise Cauchy's theorem would give an element of order another prime dividing the order of the image. Orbit counting gives $\#B^P\equiv\#B\equiv0\pmod\ell$. Cauchy's theorem now gives an element of order $\ell$ in $B^P$. Hence $W=B^P\cap\ker(\ell1_B)$ is nonzero. Normality of $P$ makes $B^P$ invariant under $G$, so $W$ is a $G$-submodule.

In $0\to W\to B\to B/W\to0$, both ends inherit the four conditions of the middle term. Also $W$ is killed by $\ell$ and $P$ acts trivially, so $p(W)$ holds by assumption. The quotient has strictly smaller length than $B$, so induction gives $p(B/W)$. The short exact sequence gives $p(B)$. [The two ends of a short exact sequence inherit the conditions](#l43-discretemodulefinitekilledfixedinjof_isshortexact)

[Lean source](/?file=src%2FLib%2FAdelic%2FCartan%2FProjectiveModules.lean&view=source&end=71#L59)

### L79 DiscreteModule.exists_open_sylow

Let $G$ be compact and $U$ an open normal subgroup. Then $G/U$ is compact and discrete, hence finite. Take a Sylow $\ell$-subgroup of the quotient and let $P$ be its preimage in $G$. The subgroup $P$ is open and contains $U$. Its index equals the Sylow subgroup index and is prime to $\ell$. The image of every $g\in P$ has $\ell$-power order in the quotient, so some $k$ has $g^{\ell^k}\in U$.

[Lean source](/?file=src%2FLib%2FAdelic%2FCartan%2FProjectiveModules.lean&view=source&end=82#L79)

### L88 DiscreteModule.exists_permModule_isHigmanProjective

Suppose $z$ is central modulo $U$, and write $\bar z$ for its image in $\Gamma=G/U$. Factor $\operatorname{ord}(\bar z)=\ell^j d$ with $\ell\nmid d$. Let $S=\langle\bar z^{\ell^j}\rangle$, a central subgroup of order $d$. For $A$ satisfying the four conditions with $n=\ell,Q=U,m=1$ and any finite $\Gamma/S$-set $Y$, put $B=A^Y$. The map $G\to\Gamma\to\Gamma/S$ acts by permutation of arguments, and $G$ acts on the values. Then $B$ is finite, killed by $\ell$, and has trivial $U$ action.

In an additive module killed by $\ell$ we have

$$
(\rho_A(z)-1)^{\ell^j}=\rho_A(z^{\ell^j})-1.
$$

If $\rho_B(z)f=f$, then $\rho_B(z^{\ell^j})f=f$. Since $z^{\ell^j}$ acts trivially on $Y$, evaluation gives $(\rho_A(z)-1)^{\ell^j}f(y)=0$ at every point. Injectivity of $\rho_A(z)-1$ gives $f=0$.

Suppose $a:Y\to\mathbb F_\ell$ satisfies $\sum_{\delta\in\Gamma/S}a(\delta^{-1}y)=1$ at every $y$. Put $(\tau f)(y)=d^{-1}a(y)f(y)$, using the inverse $d^{-1}$ in $\mathbb F_\ell$. In the conjugation sum over representatives of $G/U$, the action of $G$ on the values cancels. Each $\delta\in\Gamma/S$ occurs $d$ times, so at $y$ the sum multiplies by $\sum_\delta a(\delta^{-1}y)=1$. This is Higman's condition for $B$ relative to $U$. [Higman's condition](#l24-discretemoduleishigmanprojective)

[Lean source](/?file=src%2FLib%2FAdelic%2FCartan%2FProjectiveModules.lean&view=source&end=108#L88)

### L113 DiscreteModule.eq_one_of_prod_quotient

Let $\Delta$ be finite and $X$ a finite $\Delta$-set with fixed point $x$. Let $f$ take nonnegative rational values, equal to $1$ on the empty set. Removing any orbit factors $f$ into the value on the complement times the value on the coset space of a stabilizer from the orbit. Suppose $f(X\times\Delta/K)=1$ for every $K\le\Delta$. We show $f(\Delta/K)=1$.

Induct by strict inclusion of subgroups. The projection $X\times\Delta/K\to\Delta/K$ lets us choose a representative of each orbit with second coordinate $K$, so its stabilizer is contained in $K$. Remove the orbits one at a time. Stabilizers strictly contained in $K$ contribute $1$ by induction, while each of the others contributes $f(\Delta/K)$. The point $(x,K)$ has stabilizer $K$, so at least one such orbit exists. Hence $1=f(X\times\Delta/K)=f(\Delta/K)^r$ with $r\ge1$. Taking the nonnegative real root gives the result.

[Lean source](/?file=src%2FLib%2FAdelic%2FCartan%2FProjectiveModules.lean&view=source&end=125#L113)

### L134 DiscreteModule.IsMultiplicative.eq_one_of_isHigmanProjective

Again suppose $G$ is compact, $U$ is open and normal, and $z$ is central modulo $U$. Let $\varphi$ be defined on finite modules killed by $\ell$, with trivial $U$ action and injective $\rho(z)-1$. Assume $\varphi$ is multiplicative in short exact sequences and equals $1$ on modules satisfying Higman's condition relative to $U$. The zero module satisfies that condition and has value $1$. Using an isomorphism as the quotient map in a short exact sequence with zero kernel shows that $\varphi$ is invariant under module isomorphism.

Take the quotient $\Delta=(G/U)/S$ from the preceding construction. For a finite $\Delta$-set $Y$ put $f(Y)=\varphi(A^Y)$. The preceding construction ensures these modules meet the required conditions. Decompose the functions on an orbit and its complement and identify the orbit with a coset space. This gives the orbit product formula for $f$, with $f(\varnothing)=1$. [Properties of the function modules](#l88-discretemoduleexists_permmodule_ishigmanprojective)

Let $V=\mathbb F_\ell^\Delta$ carry left translation and put $\Lambda(v)=\sum_{\delta\in\Delta}v(\delta)$ and $W=\ker\Lambda$. For each $e\in\mathbb F_\ell$ choose $u_e\in V$ with $\Lambda(u_e)=e$ and take $u_0=0$. Transport the action on $\Lambda^{-1}(e)$ to $W$ by $w\mapsto w+u_e$ and call it $\alpha_e$. Its linear part is the translation representation of $\Delta$ on $W$, since

$$
\alpha_e(\delta)(w)=\delta w+(\delta u_e-u_e).
$$

Write $X_e$ for the set $W$ with action $\alpha_e$. The point $0$ is fixed in $X_0$. For each subgroup $K$, the set $X_1\times\Delta/K$ admits a function of trace $1$: view its first coordinate as a function in $\Lambda^{-1}(1)$ and evaluate it at the identity of $\Delta$. The sum over its translates is the sum of all coordinates, namely $1$. The Higman condition then gives $f(X_1\times\Delta/K)=1$. [Higman's condition from a trace-one function](#l88-discretemoduleexists_permmodule_ishigmanprojective)

To compare the two actions, take $H\le G\times\operatorname{Perm}(W)$ consisting of pairs $(g,\sigma)$ satisfying $\sigma(w)-\sigma(w')=\bar g(w-w')$, where $\bar g$ is the image of $g$ in $\Delta$. The kernel over $G$ consists of translations, each with $\ell$th power $1$. The two actions give lifts $s_e(g)=(g,\alpha_e(\bar g))$. Let $H$ permute $W$ by $\sigma$, act on $\Delta/K$ by $\bar g$, and act on the values $A$ by $g$. Restriction of this $H$-module along $s_e$ makes it the module of functions $f$ for $X_e\times\Delta/K$.

Apply dévissage to this $H$-module. The normal subgroup is the projection kernel, $Q$ is trivial, and $n=\ell,z=1,m=0$. The property is that whenever both $G$-modules obtained by restricting along the two lifts satisfy the conditions for $\varphi$, their $\varphi$ values agree. If the kernel acts trivially, the lifts give the same module action and the property holds. Both restrictions preserve short exactness. The conditions for $\varphi$ pass to the ends from the middle term, so multiplicativity gives the property for the middle term. Thus $f(X_0\times\Delta/K)=f(X_1\times\Delta/K)=1$. [Dévissage](#l59-discretemoduledevissage_induction) · [Inheritance of the conditions in a short exact sequence](#l43-discretemodulefinitekilledfixedinjof_isshortexact)

Apply the orbit result to $X_0$ to get $f(\Delta/K)=1$ for all subgroups. At $K=\Delta$, the function module $A^{\Delta/\Delta}$ is isomorphic to $A$ by its unique coordinate. Thus $\varphi(A)=1$. [Products with a fixed point and coset spaces](#l113-discretemoduleeq_one_of_prod_quotient)

[Lean source](/?file=src%2FLib%2FAdelic%2FCartan%2FProjectiveModules.lean&view=source&end=167#L134)
