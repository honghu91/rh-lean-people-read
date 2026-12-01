# Coefficient rings, module length, and stable lattices

### L22 card_eq_pow_length

Let $R$ be an $\ell$-adic integer ring, $X$ a finite-length $R$-module, and $k_R$ the residue field. Use the inductive description of finite length from `length_ne_top_iff`. The zero module has one element and length zero. At an induction step take $N\subset X$ with $X/N$ simple and the formula already proved for $N$. By `isSimpleModule_iff_quot_maximal`, $X/N$ is isomorphic to $R/\mathfrak m$, where $\mathfrak m$ is the unique maximal ideal of $R$. The short exact sequence gives $\operatorname{length}_R X=\operatorname{length}_R N+1$, while `Submodule.card_eq_card_quotient_mul_card` gives $|X|=|k_R|\,|N|$. Substitute the induction hypothesis. [The p-adic integer ring conditions](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean#l32-padicintegerring) · [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FStableLattice.lean&view=source&end=28#L22)

### L30 length_le_of_card_dvd_or_le

The residue field $k_R$ is finite because the maximal ideal is nonzero and quotients of $R$ by nonzero ideals are finite. Put $q=|k_R|>1$. If $Y$ is infinite, then $\operatorname{length}_R Y=\infty$, since finite length by `card_eq_pow_length` would give a positive natural-number cardinality, whereas `Nat.card` of an infinite type is zero. We can therefore take $Y$ finite with $|Y|>0$. The divisibility condition $|X|\mid |Y|$ forces $|X|>0$, so $X$ is finite and $|X|\le |Y|$. The other condition gives the finiteness of $X$ and this inequality directly. Both finite modules have finite length. Rewrite this inequality as $q^{\operatorname{length}_R X}\le q^{\operatorname{length}_R Y}$ and compare exponents using $q>1$. [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FStableLattice.lean&view=source&end=35#L30)

### L38 CoeffRing

For any finite Galois intermediate field $\mathbb Q_\ell\subset K\subset\overline{\mathbb Q}_\ell$, intersect the valuation ring of $\overline{\mathbb Q}_\ell$ with $K$. This gives the elements of $K$ of norm at most $1$. The valuation ring contains $\mathbb Z_\ell$ because the embedding of $\mathbb Q_\ell$ into $\overline{\mathbb Q}_\ell$ preserves norms by `norm_algebraMap'`. The intersection can thus be taken among $\mathbb Z_\ell$-subalgebras. Varying $K$ over these fields gives the collection of coefficient rings. [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FStableLattice.lean&view=source&end=40#L38)

### L44 Faithful action of the p-adic integers

The scalar action of $\mathbb Z_\ell$ on $\mathbb Q_\ell$ is faithful, and so is the action of $\mathbb Q_\ell$ on $\overline{\mathbb Q}_\ell$. The compatible composite action is faithful by `FaithfulSMul.trans`. [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FStableLattice.lean&view=source#L44)

### L46 CoeffRing.norm_le_one

By the definition of `CoeffRing`, the underlying element of $x$ lies in the valuation ring, which means $\|x\|\le1$. [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FStableLattice.lean&view=source#L46)

### L48 Finiteness over the p-adic integers

Take the finite Galois intermediate field $K$ defining $O$. By `IsIntegralClosure.finite`, the integral closure $C$ of $\mathbb Z_\ell$ in $K$ is a finite $\mathbb Z_\ell$-module. Its linear image in $\overline{\mathbb Q}_\ell$ is finitely generated. For $x\in O$ we have $x\in K$ and $\|x\|\le1$. Its minimal polynomial over $\mathbb Q_\ell$ is monic, and `spectralValue_le_one_iff` bounds the norm of every coefficient by $1$. Thus the coefficients come from $\mathbb Z_\ell$. Lifting the coefficients to $\mathbb Z_\ell$ preserves monicity, and `Polynomial.int_eval₂_eq` shows that the polynomial still vanishes at $x$. Thus $x$ is integral over $\mathbb Z_\ell$ and belongs to the image of $C$. Since $\mathbb Z_\ell$ is Noetherian, the submodule $O$ is finitely generated. [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FStableLattice.lean&view=source&end=52#L48)

### L54 CoeffRing.dvd_iff_norm_le

If $y=xc$ with $c\in O$, then $\|y\|=\|x\|\|c\|\le\|x\|$. Conversely, assume $\|y\|\le\|x\|$. If $x=0$, then $y=0$ and divisibility holds. If $x\ne0$, the quotient $c=y/x$ belongs to the field $K$ defining $O$ and satisfies $\|c\|\le1$. Thus $c\in O$ and $y=xc$. [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FStableLattice.lean&view=source&end=56#L54)

### L58 The discrete valuation ring instance

From `Module.Finite`, the ring $O$ is Noetherian. Totality of norm comparison and `CoeffRing.dvd_iff_norm_le` give divisibility comparability, so $O$ is a valuation ring. Its maximal ideal lies over the nonzero maximal ideal of $\mathbb Z_\ell$ and is nonzero by `Ideal.ne_bot_of_liesOver_of_ne_bot`. Thus $O$ is a discrete valuation ring. [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FStableLattice.lean&view=source&end=60#L58)

### L62 CoeffRing.exists_mem_of_mem_adjoin

For a finite set $s\subset\overline{\mathbb Q}_\ell$, take the finite Galois normal closure $K$ of $\mathbb Q_\ell(s)$ and its coefficient ring $O$. By `le_normalClosure`, we have $\mathbb Q_\ell(s)\subseteq K$, so all elements of the generated field of norm at most $1$ lie in $O$. [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FStableLattice.lean&view=source&end=63#L62)

### L65 Continuous scalar action

Identify $\mathbb Z_\ell$ with the closed unit ball subring of $\mathbb Q_\ell$ via `PadicInt.subring`. Restrict the continuous scalar action of $\mathbb Q_\ell$ on $\overline{\mathbb Q}_\ell$ to this subring. [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FStableLattice.lean&view=source#L65)

### L67 Compactness of coefficient rings

The ring $O$ is a finite module over $\mathbb Z_\ell$, and $\mathbb Z_\ell$ is compact. Finitely many generators give a continuous surjection from some finite power $\mathbb Z_\ell^m$ to $O$, so the target is compact. Lean applies `Module.Finite.compactSpace`. [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FStableLattice.lean&view=source#L67)

### L69 Coefficient rings form a directed set

Finite Galois intermediate fields are directed by inclusion, since the compositum bounds any two of them. Sending $K$ to $K\cap\{x:\|x\|\le1\}$ is monotone. Its image, the collection of coefficient rings, is therefore directed by inclusion. [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FStableLattice.lean&view=source&end=70#L69)

### L72 CoeffRing.eventually_mem

Apply `CoeffRing.exists_mem_of_mem_adjoin` to the singleton $\{x\}$. Since $x\in\mathbb Q_\ell(x)$ and $\|x\|\le1$, there is $O_0$ with $x\in O_0$. Every $O\supseteq O_0$ still has $x\in O$, so the condition holds eventually along the `atTop` filter. [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FStableLattice.lean&view=source&end=73#L72)

### L80 IsLatticeIn

For $r:G\to\mathrm{GL}_n(\overline{\mathbb Q}_\ell)$ and $u:G\to\operatorname{Mat}_n(O)$, the condition `IsLatticeIn` specifies an invertible matrix $P$ and an identity for each $g\in G$. The matrix underlying $P^{-1}r(g)P$ is the entrywise image of $u(g)$ under $O\hookrightarrow\overline{\mathbb Q}_\ell$. [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FStableLattice.lean&view=source#L80)

### L82 IsLatticeIn.charpoly_eq_map

Take the common conjugating matrix $P$ from `IsLatticeIn`. Conjugation preserves characteristic polynomials, so $r(g)$ and the entrywise image of $u(g)$ have the same characteristic polynomial. By `Matrix.charpoly_map`, the latter is the characteristic polynomial of $u(g)$ with coefficients mapped along $O\hookrightarrow\overline{\mathbb Q}_\ell$. [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FStableLattice.lean&view=source&end=84#L82)

### L88 eventually_exists_isLatticeIn

Let $G$ be a compact topological group and $r$ a continuous representation. Write $K=\overline{\mathbb Q}_\ell$ and consider the compactly parametrized family of linear forms $f_{i,g}(v)=(r(g)v)_i$, with finitely many row indices $i$ and $g\in G$. For each $v$, evaluation varies continuously with the parameters. These forms separate vectors, since $g=1$ gives all the standard coordinates. The Auerbach lemma supplies a basis $z_j$ whose coordinate forms are members $f_{i_k,g_k}$ of the family, with all $|f_{i,g}(z_j)|\le1$. Let the rows of $P$ be these coordinate forms, so the columns of its inverse are $z_j$. The $(k,j)$ entry of $s(g)=Pr(g)P^{-1}$ is $f_{i_k,g_kg}(z_j)$, of norm at most $1$ and continuous in $g$. [An Auerbach basis from a compact family of linear forms](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean#l19-exists_auerbach)

For each matrix position $p$, take a countable dense subset $D_p$ of the compact range of that entry. Every Galois automorphism fixing $\mathbb Q_\ell(D_p)$ is continuous and fixes the closure of $D_p$. By `fixedField_fixingSubgroup`, every $s(g)_p$ therefore belongs to $\mathbb Q_\ell(D_p)$. By `exists_finset_of_mem_adjoin`, each belongs to some $\mathbb Q_\ell(S_p)$ with $S_p\subseteq D_p$ finite. By `CoeffRing.exists_mem_of_mem_adjoin`, for any finite $S$ there is a coefficient ring $O_S$ containing all elements of $\mathbb Q_\ell(S)$ of norm at most $1$. For each choice $m=(S_p)_p$, put
$$
Z_m=\{g\in G:\ \forall p,\ s(g)_p\in O_{S_p}\}.
$$
These sets are closed because each $O_{S_p}$ is compact in the Hausdorff field. There are only countably many choices $m$, and the corresponding $Z_m$ cover $G$. Baire's theorem for the compact group, `nonempty_interior_of_iUnion_of_closed`, gives some $Z_m$ with nonempty interior. By compactness and `compact_covered_by_mul_left_translates`, there is a finite set $T\subseteq G$ such that each $x\in G$ has some $g\in T$ with $gx\in Z_m$.

Every sufficiently large $O'$ contains the finitely many $O_{S_p}$ and, by `CoeffRing.eventually_mem`, all matrix entries of $s(g^{-1})$ for every $g\in T$. Given $x$, take the corresponding $g$. The identity $s(x)=s(g^{-1})s(gx)$ puts all entries of $s(x)$ in $O'$. Read them as elements of $O'$ to define $u(x)$. The matrix embedding is injective and transfers the identity and multiplication laws of $s$, so $u$ is a monoid homomorphism. Use $P^{-1}$ as witness for `IsLatticeIn` to finish the proof for all sufficiently large $O'$. [Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FStableLattice.lean&view=source&end=110#L88)
