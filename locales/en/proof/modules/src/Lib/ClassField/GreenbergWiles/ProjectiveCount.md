# Counting trivialized cocycles for Higman-projective modules

### L15 SplitPlaces.card_trivialised_of_isHigmanProjective

Assume $V$ is finite, killed by the prime $\ell$, and fixed by $U$, and that $\rho(z)-n$ is injective on $V$. For any $\ell$-th root $w$ fixed by all the designated Frobenius elements, assume that if $\ell w$ is an $N$-unit of the fixed field then $zw-nw$ is fixed by $U$. Here write the units additively. Put $\Delta=G/U$, let $E$ be the group of $N$-units of $\Omega^U$, and let $X$ be the set of $U$-orbits of `PlaceAboveS`. Since $U$ acts trivially on $V$, the representation of $G$ descends to a representation $W$ of $\Delta$. Since $\ell V=0$, the group $V$ is an $\mathbb F_\ell$-vector space. The Higman property gives an additive map $\tau:V\to V$ satisfying
$$
\sum_{\delta\in\Delta} W_\delta\tau(W_{\delta^{-1}}a)=a
\qquad(a\in V).
$$
Use `exists_isTameGeneratorFor` to choose each $\gamma_i$, then use `power_residue_reciprocity` to get the power residue symbol $b$, its vanishing criterion, the relation, and the converse construction. Each $\gamma_i$ belongs to $U$. [Power residue reciprocity](/proof/notes?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSplitPrimeReciprocity.lean#l47-splitplacespower_residue_reciprocity)

Write $H=\operatorname{Hom}_\Delta(E\times\mathbb Z,V)$, with $\Delta$ acting trivially on the integer factor. Let $d:V\to(G\to V)$ be the coboundary $d(v)(g)=\rho(g)v-v$, so $\ker d$ is the fixed subgroup. Define $\beta(y)_{i,\delta}=b(\delta y)_i$ and
$$
j:(\iota\to V)\times\ker d\longrightarrow H,\qquad
j(a,v)(y,k)=\sum_{i,\delta}\beta(y)_{i,\delta}W_{\delta^{-1}}a_i+k v.
$$
For $g\in\Delta$, change the index from $\delta$ to $\delta g$ and use that $v$ is fixed. This gives $j(a,v)(gy,k)=W_g j(a,v)(y,k)$.

**Surjectivity of $j$.** Take $h\in H$. If $\beta(y)=0$, choose $w$ with $\ell w=y$, writing units additively. The coordinates with $\delta=1$ give, by the power residue formula, that every $\phi_i$ fixes $w$. By hypothesis $c=zw-nw$ is fixed by $U$. Also $\ell c=zy-ny$ is an $N$-unit, so `mem_sUnits_of_nsmul_mem` makes $c$ an $N$-unit. It follows that $h(zy-ny,0)=\ell h(c,0)=0$. Equivariance gives $(\rho(z)-n)h(y,0)=0$, so injectivity gives $h(y,0)=0$. Thus $h(y,0)$ factors through the image of $\beta$. The image is an $\mathbb F_\ell$-subspace and the induced map is linear, so extend it to a linear map $v_0$ on the entire coordinate space. Write $e_{i,\delta}$ for the coordinate vectors and take
$$
a_i=\sum_\gamma W_\gamma\tau(v_0(e_{i,\gamma})),\qquad v=h(0,1).
$$
Equivariance of $h$ puts $v$ in $\ker d$. Expand $v_0\beta$ in coordinates in the Higman sum $\sum_\eta W_\eta\tau(h(\eta^{-1}y,0))$. Substitute $\eta=\delta^{-1}\gamma$ to get $\beta(\eta^{-1}y)_{i,\gamma}=\beta(y)_{i,\delta}$. The resulting sum is $j(a,v)(y,0)$ and the original sum equals $h(y,0)$. The value on the integer factor is given by $v=h(0,1)$, so $j(a,v)=h$.

**Counting the cocycles.** Denote the group of trivialized cocycles by $T$. The map $r:T\to\ker j$ sends $(u,c)$ to $((c(\gamma_i))_i,0)$, and the reciprocity relation ensures that this lies in $\ker j$. If $(u,c)\in\ker r$, the reciprocity vanishing criterion gives $c|_U=0$, so $u$ descends to a function on $X$ still satisfying $W_g u(x)=u(gx)+c(g)$. Here $W_g$ denotes the action of the image of $g$ in $\Delta$. Fix an orbit $x_0$ and put
$$
a=\sum_{\delta}W_\delta\tau(W_{\delta^{-1}}u(\delta x_0)).
$$
Reindex the sum in $W_g a$ by $g\delta$ and use the trivialization formula to replace $W_g u(\delta x_0)$ with $u(g\delta x_0)+c(g)$. The Higman sum gives $c(g)$ from the added term, yielding $W_g a=a+c(g)$. Taking the second component therefore gives a homomorphism $p:\ker r\to\operatorname{im}d$. It is surjective since $d(a)$ has the constant function $a$ as its trivialization, and $I$ and each $\gamma_i$ lie in $U$, on which this coboundary vanishes.

The kernel $\ker p$ consists exactly of $(u,0)$ with $u$ descending to an equivariant function $X\to V$. By `dirichlet_fixedSUnits`, the group $E$ is finitely generated and $E\times\mathbb Z$ has equivariant, real-linearly independent logarithmic forms indexed by $X$, with rank at most $|X|$. Apply `card_hom_lattice_eq_card_equivariant` to get $|\ker p|=|H_0|$, where $H_0$ consists of the homomorphisms in $H$ killing the torsion of $E\times\mathbb Z$. The group $H$ is finite because $j$ is surjective. Counting the kernels and images gives
$$
|T|=|H_0|\,|\operatorname{im}d|\,|\operatorname{im}r|,
\qquad
|V|^{|\iota|+1}=|H|\,|\operatorname{im}d|\,|\ker j|.
$$
The second equality uses $|V|=|\ker d|\,|\operatorname{im}d|$ and the surjectivity of $j$. The inclusions $H_0\subseteq H$ and $\operatorname{im}r\subseteq\ker j$ give the upper bound. The factors are finite, and the zero cocycle gives $|T|\ge1$. [Counting lattice homomorphisms and equivariant functions](/proof/notes?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean#l64-card_hom_lattice_eq_card_equivariant)

**Equality.** Assume further that $z$ acts on $\mu_\ell$ by raising to the power $n$, and that $K$ is totally imaginary. If $y$ is torsion in $E\times\mathbb Z$, its integer component is zero and its unit component is a root of unity of order $s$. On $\mu_{\ell s}$, the action of $z$ is raising to an integer power congruent to $n$ modulo $\ell$. Therefore for any equivariant $h$ we have $\rho(z)h(y)=nh(y)$, and injectivity gives $h(y)=0$. Hence $H_0=H$.

For $(a,v)\in\ker j$, evaluate at $(0,1)$ to obtain $v=0$. Take an $\mathbb F_\ell$-basis $(e_k)_k$ of $V$, and let $f_k(i,\delta)$ be coordinate $k$ of $\tau(W_{\delta^{-1}}a_i)$. At $(y,0)$ apply $\tau$ to $j(a,0)=0$ and take that coordinate. This gives $\sum_{i,\delta}\beta(y)_{i,\delta} f_k(i,\delta)=0$. Since $K$ is totally imaginary, so is $\Omega^U$. The converse in the reciprocity law gives for each $f_k$ and $e_k$ a trivialized cocycle with value $\sum_\delta W_\delta(f_k(i,\delta)e_k)$ at $\gamma_i$. Sum these cocycles. Expansion in the basis followed by the Higman identity gives exactly $a_i$. Thus $r$ surjects onto $\ker j$, the corresponding factors in the two counts are equal, and the exact count follows. [Constructing cocycles from a power residue relation](/proof/notes?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSplitPrimeReciprocity.lean#l47-splitplacespower_residue_reciprocity) · [Lean source](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FProjectiveCount.lean&view=source&end=81#L15)
