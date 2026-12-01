# Power indices in local fields, Tate's norm formula, and cyclic classes

### L28 cokerKerIndex_local_units

Write $O$ for the valuation ring of $L$, choose a uniformizer $\pi$, and write $|\cdot|_A$ for the multiplicative valuation of $A$. The decomposition $L^\times\simeq O^\times\times\mathbb Z$ follows from the unique expression of a nonzero element as a unit times an integer power of $\pi$. The given isomorphism identifies $Y$ with this multiplicative group. For multiplication by $l$, `cokerKerIndex_mul_of_exact` writes the required ratio as the product of those for $O^\times$ and $\mathbb Z$. The latter is $l$. It remains to compute the nonzero ratio for the unit group.

Take $V=1+l\pi O$. Since $O$ is a discrete valuation ring with finite residue field, the quotient by the nonzero ideal $(l\pi)$ is finite. The group $V$ is the kernel of reduction of units modulo $(l\pi)$, so its inclusion in $O^\times$ has finite kernel and cokernel. By `cokerKerIndex_natCast_eq_of_ne_zero` the ratio can be computed on $V$. Put $w=|l\pi|_A<|l|_A$. If $a\in V$ and $a^l=1$, then $|a-1|_A\le w$, so `eq_of_pow_eq_one_of_val_sub_lt` gives $a=1$.

Define $d:V\to O/lO$ by sending $a$ to the residue of $(a-1)/(l\pi)$. If $a=1+l\pi x,\ b=1+l\pi y$, then $(ab-1)/(l\pi)=x+y+l\pi xy$, so $d$ is a group homomorphism. Under $d$, the element $1+l\pi x$ maps to the residue of $x$, proving surjectivity. The target is killed by $l$, and hence $V^l\subseteq\ker d$. If $d(a)=0$, then $|a-1|_A\le |l|_A w$, and we need an $l$th root with $|z-1|_A\le w$. For $a=1$ use $z=1$. Otherwise let $F(T)=a-T^l$, which splits in $\Omega$ by the local Galois structure. If every root $z_j$ satisfies $|1-z_j|_A>w$, the logarithmic derivative gives
$$
\left|\frac{F'(1)}{F(1)}\right|_A
=\left|\sum_j\frac{1}{1-z_j}\right|_A<w^{-1},
$$
The left side is $|l|_A/|a-1|_A\ge w^{-1}$, a contradiction. Thus some root $z$ satisfies the required bound. Its valuation is $1$. Each $g\in\Gamma$ preserves the valuation, so $|g(z)/z-1|_A\le w$, and $g(z)/z$ is an $l$th root of unity. The same root-of-unity lemma gives $g(z)=z$. By the fixed-field condition $z\in L$, and $|z-1|_A\le w$ gives $z\in V$. Hence $\ker d=V^l$.

The $l$th power map on $V$ therefore has trivial kernel and cokernel isomorphic to the finite group $O/lO$. Its ratio is the positive integer $|O/lO|$. Multiplying by the factor $l$ for $\mathbb Z$ gives the nonzero ratio $l\,|O/lO|$. [Root-of-unity lemma](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean#l34-eq_of_pow_eq_one_of_val_sub_lt) · [Index lemma](/proof/notes?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean#l35-cokerkerindex_mul_of_exact "Starts at the first subsection for these definitions or lemmas") · [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCyclicNorm.lean&view=source&end=75#L28)

### L79 tate_index_formula_norm

The Galois group has prime order $l$, so choose a generator $\sigma$. Stability gives an action of $\sigma$ on $U$ with $\sigma^l=1$. Let $j:V\hookrightarrow U$ be inclusion and $N:U\to V$ the norm. The norm of $u\in U$ is the product of its conjugates. It belongs to both $U$ and $K^\times$, and hence to $V$. The map $j$ is injective. Being fixed by $\sigma$ is equivalent to being fixed by the whole group, so $\ker(\sigma-1)=j(V)$, where $\sigma-1$ is additive notation for $u\mapsto \sigma(u)/u$.

The norm is invariant under Galois conjugation, so $(\sigma-1)U\subseteq\ker N$. For $y\in\ker N$, Hilbert 90 in the form `exists_div_of_norm_eq_one` gives $y=z/\sigma(z)$. Thus the class of $z$ in $L^\times/U$ is fixed by $\sigma$ and hence by the whole group. By hypothesis choose $x\in K^\times$ with $w=x/z\in U$. Then $\sigma(w)/w=z/\sigma(z)=y$, so $\ker N=(\sigma-1)U$. Also $N(j(x))=x^l$. These are the two exactness conditions and identity $Nj=l$ for `Tate.index_formula`. With $q_V\ne0$ they give $[V:NU]^{l-1}q_U=q_V^l$. [`Tate.index_formula`](/proof/notes?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean#l107-tateindex_formula) · [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCyclicNorm.lean&view=source&end=101#L79)

### L108 IsProGalois.of_fixingSubgroup_eq

Identify $L$ with its image in $\Omega$ under the algebra map. The subgroup $U$ fixes this image pointwise, so it acts compatibly with scalar multiplication by $L$. By Galois correspondence its fixed field $\Omega^U$ is exactly the image. Thus every element fixed by $U$ comes from $L$. The tower property makes $\Omega/L$ Galois. Faithfulness and openness of stabilizers follow by restriction of the original action. Together with closure of $U$ this gives the required `IsProGalois` structure. [Galois structure of a closed subgroup](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean#l39-%E7%B1%BB%E5%9E%8B%E7%B1%BB%E5%AE%9E%E4%BE%8B-l39) · [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCyclicNorm.lean&view=source&end=112#L108)

### L122 QZChar.cyclicClass_spec

Write $U=\ker\chi$ and let $Q=\Gamma/U$, which is finite. Use additive notation for $M=\Omega^\times$ and let $N$ be the module of $M$-valued functions on $Q$, with action $(gF)(q)=g(F(g^{-1}q))$. The character induces an injection on $Q$. Write $u(q)$ for its representative in $[0,1)$, and let $c(p,q)=u(p)+u(q)-u(pq)$ be the carry. Choose the coset $\gamma$ maximizing $u(\gamma)$. If $q\ne1$, then $u(q)>0$ and $u(q\gamma)\le u(\gamma)$, so $u(q)+u(\gamma)$ has a carry. Thus $c(q,\gamma)=1-\mathbf 1_{q=1}$. The formula in terms of $u$ also gives
$$
c(p,qr)=c(p,q)-c(q,r)+c(pq,r).
$$
Use the images in the quotient for group elements in computations involving $c$ and $Q$. Put $DF(q)=F(q\gamma)-F(q)$. The map $D$ is equivariant, kills constant functions, and satisfies $\sum_q DF(q)=0$. Every continuous one-cocycle with values in $N$ is a coboundary, since its Shapiro image is a coboundary by Hilbert 90 and Shapiro is injective in degree one.

If $x|_U=0$, take a representative two-cocycle $z$. Regard $z$ as a cocycle with values in constant functions. Injectivity of Shapiro in degree two gives a continuous one-cochain $a$ with $da=z$. Since $D$ kills constants, $Da$ is a one-cocycle, so $Da(l)=l\varepsilon-\varepsilon$. Let $W=\sum_q\varepsilon(q)$. Summing the identity gives $lW=W$, hence $W$ comes from a unit in $K^\times$. Set $s_g=\sum_q c(g,q)\varepsilon(q)$. Sum $Da(l)$ with weights $c(g,q)$. On the left, reindex and use $c(q,\gamma)=1-\mathbf 1_{q=1}$ to obtain $a(l)(g^{-1}\gamma)-a(l)(\gamma)$, since the coefficient of $a(l)(q)$ is $\mathbf 1_{q=g^{-1}\gamma}-\mathbf 1_{q=\gamma}$. On the right, reindex the first term by $q=lr$ and apply the carry identity to get $l(c(g,l)W-s_l+s_{gl})-s_g$. Substitute this difference into $da(g,l)=z(g,l)$ evaluated at $\gamma$. This gives
$$
z(g,l)-c(g,l)W=(db)(g,l),\qquad b(g)=a(g)(\gamma)-g s_g .
$$
The function modules carry the discrete topology. The action, shift and finite sums used here preserve continuity, so $b$ is a continuous cochain. Hence $x=(\chi,W)$. Conversely, $\chi|_U=0$, so each symbol of this form restricts to zero on $U$.

Suppose $(\chi,w)=0$. There is a continuous one-cochain $a:\Gamma\to M$ with $da(g,l)=c(g,l)w$. Set $z(g)(q)=c(g,g^{-1}q)w-a(g)$. Expand the carry identity at $(g,l,l^{-1}g^{-1}q)$, using invariance of $w$ and $da=cw$, to obtain $z(gl)=z(g)+g z(l)$. By vanishing in degree one choose $\eta$ with $z(g)=g\eta-\eta$. Put $F_0(q)=w-c(q,\gamma)w$. The carry identity at $(g,g^{-1}q,\gamma)$ gives $Dz(g)=gF_0-F_0$. Therefore $F=F_0-D\eta$ is invariant under the whole group. Degree-zero Shapiro gives a $U$-fixed element $y$ with $F(q)=s(q)y$, where $s(q)$ represents the coset. The function $F_0$ equals $w$ on the identity coset and vanishes elsewhere. Since $D\eta$ sums to zero, summing $F$ gives $\operatorname{cor}^0(y)=w$.

Conversely suppose $w=\operatorname{cor}^0(y)$. In the compatibility identity `cyclicClass_corestrictH0` take the class $\alpha=0$ on the whole group. Its restriction equals $(\chi|_U,y)=0$, and so $(\chi,w)=[\Gamma:U]\alpha=0$. [Shapiro's lemma and corestriction](/proof/notes?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean#l49-discretemoduleexists_coset_section "Starts at the first subsection for these definitions or lemmas") · [Hilbert 90](/proof/notes?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean#l124-hilbert90_unitsrep) · [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCyclicNorm.lean&view=source&end=151#L122)

### L155 corestrictH0_ofBase_eq_norm

In multiplicative notation, corestriction of a $U$-fixed element is the product of $g(y)$ over representatives $g$ of $\Gamma/U$. Each $g$ gives a $K$-embedding of $L$ into $\Omega$. Two representatives give the same embedding exactly when they differ on the right by an element of $U$, since $U$ is precisely the pointwise fixer of $L$. Thus the map from cosets is injective. There are $[L:K]$ cosets, and a finite separable extension has at most $[L:K]$ embeddings in the algebraic closure, so the map is bijective. By `norm_eq_prod_embeddings` this product is the image of $N_{L/K}(y)$ in $\Omega$. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCyclicNorm.lean&view=source&end=162#L155)

### L164 cyclicClass_eq_zero_iff_norm

By L122 the symbol vanishes exactly when the image of $x$ in $\Omega^\times$ is the corestriction of a unit fixed by $\ker\chi$. The equivalence `DiscreteUnits.ofBase_bijective` identifies these units with the image of $L^\times$. Use L155 to identify corestriction with the field norm and apply injectivity of $K\hookrightarrow\Omega$ to get $N_{L/K}(z)=x$. These steps also give the converse. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCyclicNorm.lean&view=source&end=167#L164)
