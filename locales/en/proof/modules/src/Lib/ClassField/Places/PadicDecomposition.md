# Ax approximation and localization of decomposition groups

### L17 norm_pow_sub_one_le_norm_sub_one

The bound $\|\zeta\|\le1$ puts $\zeta$ in the valuation ring. There $\zeta-1$ divides $\zeta^a-1$, because the latter factors as $\zeta-1$ times a finite geometric sum. For $a=0$ the dividend is zero. Divisibility in the valuation ring bounds the norm of the dividend by the norm of the divisor. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean&view=source&end=18#L17)

### L22 norm_zeta_sub_one_pow

Set $n=p^{m+1}$. Any two primitive $n$th roots of unity are powers of each other and have norm $1$. Apply L17 in both directions to get $\|1-\xi\|=\|\zeta-1\|$ for every primitive root $\xi$. The cyclotomic polynomial has value $p$ at $1$, the product of the $1-\xi$. Take norms and use the number $\varphi(n)$ of primitive roots. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean&view=source&end=26#L22)

### L30 pow_le_norm_aeval

When $f=0$, both sides are zero. Otherwise split $f$ over the algebraically closed field $K$ as its leading coefficient $a$ times the linear factors of its roots, counted with multiplicity. After evaluation at $x$, each factor has norm at least $r$. Multiplicativity gives $\|f(x)\|\ge\|a\|r^{\deg f}$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean&view=source&end=34#L30)

### L40 ax_exists_near_fixed

Suppose $x\in\mathbb C_p$ is fixed by $J$. If the conclusion fails, there is $\varepsilon>0$ such that every $y\in\overline{\mathbb Q}_p$ fixed by $J$ has $\|x-y\|\ge\varepsilon$. For $k\ge0$ define
$$
R_k=\frac{\varepsilon}{16}\,2^{(2k+4)/2^k}.
$$
Show that for any $J$-stable finite multiset $S$ of at most $2^k$ distinct points, every point $z$ in it satisfies $\|x-z\|\ge R_k$. For $k=0$ any $z\in S$ is the unique point, hence fixed by $J$, and $R_0=\varepsilon$.

For the step from $k$ to $k+1$, take the set $T$ of distinct points in $S$ whose distance from $x$ is $d=\|x-z\|$. It contains $z$. Since $J$ fixes $x$ and acts isometrically, $J$ permutes $T$. Set $D=2^k$ and take
$$
f(X)=\sum_{t\in T}(X-t)^D .
$$
Its leading coefficient $|T|$ is nonzero in characteristic zero, so its degree is $D$. The coefficients are fixed by $J$, so the roots of $f$ are $J$-stable and have at most $D$ distinct elements. By induction their distance from $x$ is at least $R_k$. L30 gives $\|f(x)\|\ge\||T|\|_p R_k^D$. Since $p^{v_p(|T|)}\mid |T|$ and $1\le |T|\le 2^{k+1}$, we get $\||T|\|_p\ge 2^{-(k+1)}$. Every summand of $f(x)$ has norm $d^D$, so the ultrametric inequality gives $\|f(x)\|\le d^D$. Use $R_{k+1}^D=2^{-(k+1)}R_k^D$ and compare the positive integer powers to obtain $d\ge R_{k+1}$.

By density of $\overline{\mathbb Q}_p$ in $\mathbb C_p$, choose an algebraic element $z$ with $\|x-z\|<\varepsilon/16$. Its minimal polynomial over $\mathbb Q_p$ has a finite $J$-stable root set containing $z$. For sufficiently large $k$ the bound above gives $\|x-z\|\ge R_k\ge\varepsilon/16$, a contradiction. Hence for every positive radius the ball contains an algebraic element fixed by $J$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean&view=source&end=59#L40)

### L63 exists_algebraic_of_fixed_near_one

By the Krull neighborhood basis, take a finite extension $E/\mathbb Q_p$ whose pointwise fixing subgroup fixes $x$. L40 places $x$ in the closure of the image of its fixed field $E$ in $\mathbb C_p$. This image is a finite-dimensional $\mathbb Q_p$-linear subspace and is closed by completeness of the base field. Hence $x$ comes from an algebraic element of $E$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean&view=source&end=66#L63)

### L72 valuation_comap_intQpBar_lt_one

For the pullback valuation ring, the value of $p$ is less than $1$ exactly when its image has norm less than $1$ in $\overline{\mathbb Q}_p$. The ring map sends the integer $p$ to $p$, whose norm is $p^{-1}<1$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean&view=source&end=73#L72)

### L75 residueCard_padic

Restricting the valuation ring of $\overline{\mathbb Q}_p$ to $\mathbb Q_p$ gives $\mathbb Z_p$, both defined by the bound $1$ on the norm. The residue field of $\mathbb Z_p$ is $\mathbb Z/p$. Transport this isomorphism and take cardinality to obtain $p$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean&view=source&end=77#L75)

### L79 isLocalGalois_padic

The absolute Galois group structure on $G_p$ supplies compactness, total disconnectedness, and open stabilizers. The action of $G_p$ on $\overline{\mathbb Q}_p$ is isometric, so it preserves the valuation ring of elements of norm at most $1$. Over the base field L75 identifies the valuation ring as $\mathbb Z_p$, which is discrete as a valuation ring and has finite residue field of cardinality $p$. These give the local Galois structure. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean&view=source&end=82#L79)

### L86 padic_mem_topologicalClosure

A subfield $S\subseteq F$ contains the image of $\mathbb Q$. Since $\mathbb Q$ is dense in $\mathbb Q_p$ and $\mathbb Q_p\to F$ is continuous, the image of every element of $\mathbb Q_p$ belongs to the closure of the image of $\mathbb Q$. It therefore belongs to the closure of $S$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean&view=source&end=88#L86)

### L91 denseRange_emb_padicAlgCl

Let $L$ be the closure of $\iota(\Omega)$ in $\mathbb C_p$, a closed subfield. By L86 the field $L$ contains the image of $\mathbb Q_p$. It is complete, and the algebraically closed subfield $\iota(\Omega)$ is dense in it, so `IsAlgClosed.of_denseRange` makes $L$ algebraically closed. For any $x\in\overline{\mathbb Q}_p$, its minimal polynomial over $\mathbb Q_p$ splits in $L$, so the image of $x$ in $\mathbb C_p$ belongs to $L$. The embedding $\overline{\mathbb Q}_p\to\mathbb C_p$ induces the original topology. Pulling back the closure gives density of $\iota(\Omega)$ in $\overline{\mathbb Q}_p$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean&view=source&end=96#L91)

### L100 IsCompletionGroup

Given an embedding $e:K\to\overline{\mathbb Q}_p$ and homomorphism $j:\Gamma\to G_p$, require $j$ to be an open embedding with image all automorphisms fixing $e(K)$ pointwise. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean&view=source#L100)

### L105 isLocalGalois_localFieldOf

The image $j(\Gamma)$ is an open and therefore closed subgroup of $G_p$. Its fixed field in $\overline{\mathbb Q}_p$ is a finite extension $L/\mathbb Q_p$. By `IsLocalGalois.of_finite`, restriction of the structure of L79 to $j(\Gamma)$ gives the local Galois structure over $L$. Transport the group structure, compactness, total disconnectedness, and Galois action through $\Gamma\simeq j(\Gamma)$. Each $j(g)$ preserves the valuation ring, and the stabilizers in $\Gamma$ are preimages of the corresponding open stabilizers. These give the required structure of $\Gamma$ over $L$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean&view=source&end=112#L105)

### L116 InducesPlace

Require $e:\Omega\to\overline{\mathbb Q}_p$ to pull the local valuation ring back to $A$. Require equivariance for the decomposition-group homomorphism $j$ with respect to $e$, meaning $j(g)(e(x))=e(gx)$. Apply L100 to $e|_K$ and $j$, making the image of $j$ the local automorphisms fixing $e(K)$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean&view=source&end=118#L116)

### L125 exists_inducesPlace

Write $k=\iota|_K$ and $L=\mathbb Q_p(k(K))\subseteq\overline{\mathbb Q}_p$, and let $U$ be the subgroup fixing $L$. Since $K$ is a number field, $L/\mathbb Q_p$ is finite and $U$ is open. As $U$ fixes $k(K)$, `exists_galois_restrict` supplies a continuous restriction homomorphism $f:U\to\Gamma$ with $\iota(f(g)x)=g(\iota x)$. The local automorphisms preserve the valuation ring. Using this equality and $\iota^{-1}(\mathcal O_{\overline{\mathbb Q}_p})=A$ gives $f(U)\subseteq\operatorname{Dec}(A)$. If two $g$ have the same restriction, they agree on $\iota(\Omega)$. Density by L91 and continuity make them agree on $\overline{\mathbb Q}_p$. Thus $f$ is injective.

For surjectivity, compactness of $U$ and the Hausdorff property of $\Gamma$ make $f(U)$ closed. By Galois correspondence it suffices to show that any $\sigma\in\operatorname{Dec}(A)$ fixes every $x$ in $\Omega^{f(U)}$. The image $\iota x$ is fixed by $U$, so it belongs to $L$. By L86 the closure of $k(K)$ contains $\mathbb Q_p$ and hence $L$. Since $\sigma$ preserves $A$ and fixes $p$, inequalities comparing the norm of an element with rational powers of the norm of the prime are preserved. Thus the local norm via $\iota$ is preserved. For every $a\in K$, the automorphism $\sigma$ fixes $a$, so $\iota(\sigma x)$ and $\iota x$ have the same distance from $k(a)$. Continuity extends the distance equality to the closure. Use the point $\iota x$ in that closure to obtain $\iota(\sigma x)=\iota x$, hence $\sigma x=x$. This identifies the image of $f$ with the decomposition group.

The continuous bijection $U\to\operatorname{Dec}(A)$ is a homeomorphism from a compact space to a Hausdorff space. Define $j$ by its inverse followed by inclusion into $G_p$. The map $j$ is an open embedding with image $U$. Since $G_p$ already fixes $\mathbb Q_p$, fixing $L$ is equivalent to fixing $k(K)$. The equivariance formula for $f$ gives equivariance for $j$. Together with the pullback condition for $A$, this gives L116. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean&view=source&end=141#L125)
