# Möbius and Green functions at scalars

### L17 card_GL_eq_prod

Choose an ordered basis of $k^n$ one vector at a time. If $i$ independent vectors have been chosen, their span contains $q^i$ vectors, leaving $q^n-q^i$ choices. The group order is thus $\prod_{i=0}^{n-1}(q^n-q^i)$. On factoring out $q^i$ from each term, the remaining exponents $n-i$ run through $1,\ldots,n$, so this also equals $\prod_{i=0}^{n-1}q^i(q^{i+1}-1)$. The identity over the integers remains true after mapping into any target field. [Lean source · proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalAtScalars.lean&view=source&end=21#L15)

### L28 moebius_and_greenCuspidal_lsmul

Let $F=k[z]$ be a field with $Q$ elements, let $V$ be an $m$-dimensional space over $F$, and let $g$ be multiplication by $z$ on $V$. A $k$-subspace is stable under $g$ exactly when it is an $F$-subspace, since every scalar in $F$ is a polynomial in $z$. Consider the polynomial

$$
M(X)=\sum_{W\le_F V}\mu(g_{V/W})X^{\dim_F W}.
$$

It is monic of degree $m$. Only $W=V$ contributes to the leading term, and $\mu$ is $1$ in dimension zero. For $0\le i<m$, the number $(Q^i)^{\dim W}$ counts ordered $i$-tuples in $W$. In the sum for $M(Q^i)$, fix a tuple in $V$ first and sum over the $W$ that contain it. If the tuple spans $U$, the sum is $\sum_{W\supseteq U}\mu(g_{V/W})=(\mathbf1*\mu)(g_{V/U})$. Since $\dim U\le i<m$, the quotient has positive dimension and the Hall unit vanishes there. Thus $M$ has the $m$ distinct roots $1,Q,\ldots,Q^{m-1}$, giving $M(X)=N(X)=\prod_{i=0}^{m-1}(X-Q^i)$. [Lean source · interpolation and counting tuples](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalAtScalars.lean&view=source&end=53#L32)

The constant coefficient comes from $W=0$, so $\mu(g)=N(0)$. Let $P$ be the minimal polynomial of $z$ and $S$ the sum of the values of $\eta$ over the roots of $P$ in the specified coefficient extension, counted with multiplicities. The characteristic polynomial of $g|_W$ is $P^{\dim_F W}$, so its Brauer sum of roots is $(\dim_F W)S$. Substitution in $C_\eta=-B_\eta*\mu$ gives $C_\eta(g)=-S M'(1)=-S N'(1)$. [Green function and Hall inverse](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalFunction.lean#l98-hallgreencuspidal_mul_constone) · [Lean source · constant coefficient and derivative](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalAtScalars.lean&view=source&end=43#L35)

[Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalAtScalars.lean&view=source&end=53#L28)

### L55 mulMu_greenCuspidal_lsmul

Assume $m>0$. By L28,

$$
N(0)=(-1)^mQ^{m(m-1)/2},\qquad
N'(1)=(-1)^{m-1}\prod_{i=1}^{m-1}(Q^i-1).
$$

Multiply the two formulas and include the minus sign in $C_\eta(g)=-S N'(1)$. This gives $C_\eta(g)\mu(g)(Q^m-1)=S|\mathrm{GL}_m(F)|$. A $k$-linear automorphism commutes with multiplication by $z$ exactly when it commutes with every scalar in $F=k[z]$, which is equivalent to $F$-linearity. Thus $\mathrm{GL}_m(F)$ has the order of the centralizer of $g$ among the $k$-linear automorphisms. The remaining factor $Q^m-1=|V|-1$ is the one in the stated identity. [Lean source · proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalAtScalars.lean&view=source&end=63#L55)
