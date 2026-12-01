# Pairings of potentially crystalline lattices and local index divisibility

### L26 exists_perfect_pairing

Let $D=\operatorname{Hom}_{\mathbb Z_\ell}(R,\mathbb Z_\ell)$ and give it the $R$-action $(a\lambda)(x)=\lambda(ax)$. This is compatible with the $\mathbb Z_\ell$-action. The underlying $R$ is finite free over $\mathbb Z_\ell$, so $D$ is finite free over $\mathbb Z_\ell$ and in particular finitely generated over $R$. For $0\ne a\in R$, `Algebra.IsAlgebraic.exists_smul_eq_mul` supplies $c\in R$ such that $ac$ is a nonzero scalar from $\mathbb Z_\ell$. If $a\lambda=0$, then multiplication by $c$ shows that this nonzero scalar annihilates $\lambda$. Torsion-freeness over $\mathbb Z_\ell$ gives $\lambda=0$. Thus $D$ is torsion-free over $R$ and hence free over the DVR $R$. Ranks multiply in the scalar tower, and $D$ and $R$ have the same rank over $\mathbb Z_\ell$. Thus $D$ has $R$-rank $1$.

Choose an $R$-linear isomorphism $t:D\to R$ and set $f=t^{-1}(1)$. For a $\mathbb Z_\ell$-linear functional $\lambda:L\to\mathbb Z_\ell$, put
$$
\phi_\lambda(x)=t\bigl(a\mapsto\lambda(ax)\bigr).
$$
The $D$-valued map in parentheses is $R$-linear by the action above, so $\phi_\lambda$ is as well. Since $t^{-1}(\phi_\lambda(x))=\phi_\lambda(x) f$, evaluation at $1$ gives $f(\phi_\lambda(x))=\lambda(x)$. Conversely, if $\lambda=f\circ\phi$ with $\phi$ being $R$-linear, then $a\mapsto f(\phi(ax))=f(a\phi(x))$ equals $\phi(x) f$. Apply $t$ to recover the value $\phi_\lambda(x)=\phi(x)$ in $R$. Thus the two maps are inverse. [Lean source](/?file=src%2FLib%2FClassField%2FLocalDuality%2FCrystallineDuality.lean&view=source&end=38#L26)

### L48 IsPotCrys.index_mul_index_dual

Let $d=\operatorname{rank}_{\mathbb Z_\ell}L$ and $n=[G_\ell:\operatorname{im}(\mathcal J.\operatorname{toGp})]$. By `exists_hasJumps`, take the Hodge–Tate jump multiset $J$ of $L$, of size $d$. The perfect pairing into $\mathbb Z_\ell(1)$ and `jump_eq_of_pairing` identify the jumps of $L'$, with multiplicity, as the images under $u\mapsto-u-1$. For an integer $u$, exactly one of it and $-u-1$ is negative, giving $d$ negative jumps across the two sides. Also $L'$ is the $\mathbb Z_\ell$-dual of $L$ and has rank $d$. By `crysCocycles.finrank_eq`, each crystalline cocycle module has rank $d$ plus $n$ times its negative jump count. Their ranks sum to $2d+nd$. Both modules are finite free, so the index of the submodule of $\ell^m$ multiples is the corresponding power of $\ell^m$. Multiplying the indices gives $((\ell^m)^d)^{2+n}$. [The jump formula for Tate duality](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean#l119-jump_eq_of_pairing) · [Lean source](/?file=src%2FLib%2FClassField%2FLocalDuality%2FCrystallineDuality.lean&view=source&end=54#L48)

### L61 IsPotCrys.relIndex_dvd_of_orthogonal

Let $\Gamma$ act on $\overline{\mathbb Q}_\ell^\times$ through $\mathcal J.\operatorname{toGp}$. Write $C=Z_f(L)$ and $C'=Z_f(L')$. Let $A$ be the pointwise reduction of $C$ by $q$, and put $H_0=H\cap C'$. Write the multiplicative coefficient group additively. Let $\nu$ be the map $\mathbb Z_\ell\to\mu_{\ell^m}$ given by reduction modulo $\ell^m$ followed by `zmodPowToUnits`.

**Dual reduction.** Define $r:L'\to V^\vee$, where $V^\vee=\operatorname{Hom}(V,\overline{\mathbb Q}_\ell^\times)$, by $r(x)(q(y))=\nu(b(x,y))$. Since $\ker q=\ell^m L$, the right side depends only on $q(y)$. We have $x\in\ker r$ exactly when all values of $b(x,-)$ are divisible by $\ell^m$. Divide pointwise by $\ell^m$ to get a unique linear functional, using $\ell^m\ne0$. The isomorphism $b$ then gives $\ker r=\ell^m L'$. Surjectivity of $q$ gives $|V|=(\ell^m)^d$, with $d$ the $\mathbb Z_\ell$-rank of $L$. The lattice $L'$ has rank $d$ as well, and $|V^\vee|=|V|$ because the algebraically closed field contains every required root of unity. Hence $r$ is surjective. Whenever actions on $L,L'$ preserve $b(gx,gy)=\chi(g)b(x,y)$ and make $q$ equivariant, they also make $r$ equivariant. Evaluate at the points $q(gy)$, which range over $V$, and use $\nu(\chi(g)b(x,y))=g\,\nu(b(x,y))$ from `map_cyclotomicGp_smul`.

**Attaining the cup-product bound on an open subgroup.** Take an open normal subgroup $Q$ fixing the finite module $V$ pointwise. By `DiscreteModule.exists_open_sylow`, take $U$ to be the preimage of a Sylow $\ell$-subgroup of $\Gamma/Q$. Thus $[\Gamma:U]$ is prime to $\ell$ and each element of $U$ has an $\ell$-power in $Q$. The restriction of $\mathcal J.\operatorname{toGp}$ to $U$ is still an open embedding. By `exists_jump_bound`, choose an absolute jump bound $a$ for $L'|_U$. Put $N=(a+1)|\operatorname{Perm}(V)|$. Twist the actions on $L$ and $L'$ by $\chi^N$ and $\chi^{-N}$, calling the lattices $M,M'$. By `IsAdmissible.tate_twist` both remain potentially crystalline. The opposite twists preserve equivariance of $b$. Also $\chi^N$ acts trivially on $V$, since the order of each scalar permutation divides $|\operatorname{Perm}(V)|$. So $q$ is still equivariant for the new action, and the preceding argument makes $r$ equivariant as well. By `jump_twist_cyclotomicGp`, the jumps of $M'|_U$ are the original jumps shifted by $N$, hence all are positive.

Reduce the crystalline cocycles of $M,M'$ on $U$ by $q,r$ to obtain $W',X'$ respectively. To prove orthogonality, take $c\in Z_f(M'|_U)$. The positive jumps give, by `exists_coboundary_eq_smul`, a nonzero $\lambda\in\mathbb Z_\ell$ and $y\in M'$ such that $g y-y=\lambda c(g)$. Multiplication by $\lambda$ is injective. By `QZ.exists_extend`, take an additive map $E$ with $E(\lambda z)=\nu(z)$. Since $\lambda$ is associated to $\ell^i$, the map $E$ is killed by $\ell^{i+m}$, so `map_cyclotomicGp_smul` applies to its values. Given $w\in Z_f(M|_U)$, take the one-cochain $B(g)=E(b(y,w(g)))$, continuous by `continuous_comp` and the preceding annihilation condition. The identities $w(gh)=w(g)+g w(h)$ and equivariance of $b$ give the following calculation.
$$
\begin{aligned}
(\delta B)(g,h)
 &=E\bigl(b(g y,g w(h))-b(y,g w(h))\bigr)\\
 &=E\bigl(\lambda b(c(g),g w(h))\bigr)
 =\nu\bigl(b(c(g),g w(h))\bigr).
\end{aligned}
$$
This is exactly the cup product, so its cohomology class is zero.

In the local fixed field of $U$, the quotient $\mathcal O/\ell\mathcal O$ has size $\ell^{n_U}$, with $n_U=[G_\ell:\mathcal J(U)]$. By `IsLocalGalois.of_finite`, this is the size of $\mathbb Z_\ell/\ell$ raised to the local extension degree. A power of $\ell$ kills $V$, and $Q\cap U$ fixes it. Each element of $U$ has some $\ell^k$-th power in $Q\cap U$. Thus `card_mul_card_le_of_orthogonal` bounds the size product of any orthogonal pair on $U$ by $|V|^{2+n_U}$. On the other hand `ker_reducedCocycle` identifies the order of each reduction image with the index of the $\ell^m$ multiples in the corresponding crystalline cocycle module. By `index_mul_index_dual`, $|X'||W'|=|V|^{2+n_U}$, attaining the upper bound. [The order bound for cup-product orthogonal pairs](/proof/notes?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean#l202-card_mul_card_le_of_orthogonal) · [Product of the two crystalline cocycle indices](/proof/notes?file=src%2FLib%2FClassField%2FLocalDuality%2FCrystallineDuality.lean#l48-ispotcrysindex_mul_index_dual)

**Return to $\Gamma$ and compare indices.** Let $X,W$ be the reduction images of the crystalline cocycles of the twisted lattices over $\Gamma$. By surjectivity of $r,q$ and `holdsCorestrictions`, they contain the corresponding coboundaries and a transfer of each element of $X',W'$. The order $|V|$ is a power of $\ell$ and is prime to $[\Gamma:U]$. Let $Y$ be the reduction by $r$ of $H_0$ in the original lattice $C'$. By `DiscreteModule.local_duality_card_dvd`, $|Y^\perp||Y|\mid |W||X|$, and the previous count identifies the right side with $P=|V|^{2+[G_\ell:\mathcal J(\Gamma)]}$.

For $s\in A\cup S$, take the given lift $q\circ a=s$. For $c\in H_0$, the formula for $r$ and equivariance identify the coboundary in the hypothesis with the cup product of $s$ and $r\circ c$ on cocycles. Reversing the order changes the sign by `cupProduct_flip`, so the class still vanishes. Thus $A+S\le Y^\perp$, using the inclusion of cocycles into all functions. Subgroup counting gives $|A+S|=|A|[S:S\cap A]$, so
$$
|A||Y|\,[S:S\cap A]\ \mid\ P.
$$
The original lattices satisfy the same duality, so `index_mul_index_dual` identifies $P$ with $|A|$ times the size of the entire reduction image of $C'$. The index of $Y$ in that image divides $[C':H_0]$, since $C'/H_0$ surjects onto the corresponding quotient. Hence $P\mid |A||Y|\,[C':H_0]$. Since $P>0$ and $|A||Y|$ is nonzero, cancel this common factor to get the required divisibility of relative indices. [Lean source](/?file=src%2FLib%2FClassField%2FLocalDuality%2FCrystallineDuality.lean&view=source&end=132#L61)
