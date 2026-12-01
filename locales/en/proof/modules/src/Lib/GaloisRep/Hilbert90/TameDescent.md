# Semilinear Galois descent and Hilbert 90 at congruence level

Let $R$ be a commutative ring with endomorphism $\sigma$ and $m\in R$. Tameness at the given level requires $\sigma(m)=m$, $\sigma^p=1$, $p>0$, and some $e$ with $\sum_{i<p}\sigma^i(e)\equiv1\pmod m$. For $0<i<p$, every prime ideal containing all $\sigma^i(x)-x$ must contain $m$. Thus at each prime away from $m$, some $x$ distinguishes iterate $i$ from the identity modulo that prime. [Definition of tameness at congruence level](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean#l353-istameatlevel)

## Periodic actions and congruence conditions

### L21 isFixedPt_prod_range

Let $\tau$ be an endomorphism of a commutative monoid, with $a_{i+1}=\tau(a_i)$ and $a_p=a_0$. For $p>0$, applying $\tau$ sends $\prod_{i<p}a_i$ to $\prod_{i<p}a_{i+1}$. This moves the first factor to the end, so commutativity preserves the product. For $p=0$ the product is empty. The additive version fixed_sum follows in the same way. [Lean source · A cyclic shift preserves the product](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=23#L21)

### L25 iterate_mul_apply

Put $T(x)=m\sigma(x)$. The $0$th iterate is the identity. If $T^p(x)=(\prod_{i<p}\sigma^i(m))\sigma^p(x)$, another application of $T$ raises every existing factor's exponent by one and multiplies by $m$ on the left, giving the formula for $p+1$. [Lean source · Iterating the twisted multiplication operator](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=26#L25)

### L30 isTameAtLevel_gal

Let $\sigma$ belong to a finite Galois group and put $p=\operatorname{ord}(\sigma)$. Then $\sigma^p=1$ and $p>0$. At $m=1$ the trace congruence is automatic and $\sigma$ fixes $1$. A field has only the zero prime ideal. If $\sigma^i(x)-x$ lay in it for all elements at some $0<i<p$, then $\sigma^i=1$, contrary to the order. This gives the prime ideal condition. [Lean source · Tameness of a finite-order field automorphism](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=33#L28)

### L35 isTameAtLevel_one

The identity action has period $p=1$ and fixes every $m$. Use $e=1$ for trace one. There are no indices $0<i<1$ to check. [Lean source · Tameness of the identity action](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source#L35)

### L39 IsTameAtLevel.of_skew

Suppose $\sigma^2=1$, $\sigma(m)=m$, and $u=x-\sigma(x)$ is a unit. Put $e=xu^{-1}$. Since $\sigma(u)=-u$, we have $e+\sigma(e)=(x-\sigma(x))u^{-1}=1$. The only index to check is $i=1$. A prime containing all differences $\sigma(a)-a$ would, by $a=x$, contain the unit $-u$. This is impossible, so tameness holds at the given level. [Lean source · A unit difference produces a trace-one element](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=41#L37)

### L43 isFixedPt_norm

For the sequence $a_i=\sigma^i(x)$ we have $a_{i+1}=\sigma(a_i)$. The identity $\sigma^p=1$ equates its endpoints. The periodic product identity gives $\sigma(\prod_{i<p}\sigma^i(x))=\prod_{i<p}\sigma^i(x)$. [Lean source · The norm is fixed](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=44#L43)

## Finite quotients and ultrafilter limits

### L48 isProfiniteRing_intAdeles

Write $\mathcal U$ for the fixed free ultrafilter on the natural numbers. The profiniteness condition here asks that each sequence $x_j$ have a unique $L$ such that, for every positive integer $M$, the congruence $x_j\equiv L\pmod{MR}$ holds on a set of indices $j$ in $\mathcal U$. Compactness of the ring of integral finite adeles makes the pushed-forward ultrafilter $x_*\mathcal U$ converge, and Hausdorffness gives a unique limit. The ideals $M\widehat{\mathcal O}_E$ form a neighborhood basis at zero, so convergence is equivalent to these congruences for each $M$. [Definition of the ultrafilter limit property](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean#l358-isprofinitering) · [Lean source · Compactness and the congruence neighborhoods](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=54#L46)

### L56 IsProfiniteRing.of_retract

Let the additive maps $i:B\to R$ and $r:R\to B$ satisfy $ri=\mathrm{id}_B$. For a sequence in $B$, take the limit $L$ of its image in $R$ and apply $r$ to it to get an element of $B$. Additive maps preserve integer multiples, so $r(L)$ satisfies all the congruences. If $L'$ were another limit in $B$, then $i(L')$ would be a limit in $R$. Uniqueness gives $i(L')=L$, and applying $r$ gives $L'=r(L)$. [Lean source · An additive retract inherits the limit property](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=59#L56)

### L61 IsProfiniteRing.of_addEquiv_pi

Take the limit of a sequence in the finite product $R^n$ coordinatewise. For a given integer modulus $M$, the intersection of the congruence sets of all coordinates still lies in the ultrafilter. The assembled vector is therefore the limit modulo $M$, and coordinatewise uniqueness gives uniqueness. Transport the property to $B$ through the additive equivalence $B\simeq R^n$. [Lean source · Finite products and additive equivalences](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=64#L61)

### L68 IsProfiniteRing.eqLocus

At $m=0$, tameness gives an $e$ of trace $1$. Set $P(x)=\sum_{i<p}\sigma^i(ex)$, which is fixed by $\sigma$ by the periodic sum identity. If $x$ is fixed, then $P(x)=(\sum_i\sigma^i(e))x=x$. Thus $P$ is an additive retraction to the fixed subring, which inherits the unique ultrafilter limit property. [An additive retract inherits the limit property](/proof/notes?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean#l56-isprofiniteringof_retract) · [Lean source · Weighted trace retracts onto the fixed subring](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=71#L66)

### L77 IsTameAtLevel.of_map

Let the ring homomorphism $f:R\to B$ intertwine $\sigma$ and $\theta$, with $\theta^p=1$. Applying $f$ takes invariance of $m$ and the trace congruence to the matching conditions for $f(m)$ and $f(e)$. If a prime ideal $P\subset B$ contains all $\theta^i(b)-b$, its preimage contains all $\sigma^i(a)-a$. Hence $m\in f^{-1}P$, so $f(m)\in P$. This verifies tameness of $\theta$ at level $f(m)$. [Lean source · Tameness under an intertwining ring map](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=79#L73)

### L84 IsTameAtLevel.exists_algHom_of_finite_quotients

Assume $R$ has the ultrafilter limit property and put $R_j=R/(j!R)$. For $x=(x_j)_j\in\prod_j R_j$, choose representatives $a_j\in R$ and define $\Lambda(x)$ as their ultrafilter limit. For each positive integer $M$, the inequality $j\ge M$ implies $M\mid j!$. Thus changing representatives preserves $a_j$ modulo $M$ on a set of indices $j$ in the ultrafilter. This holds for every $M$, so uniqueness makes $\Lambda(x)$ independent of the choices. [Lean source · Limits of representatives in finite quotients](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=94#L81)

Addition, multiplication, and $\sigma$ preserve congruence modulo $M$. Apply them coordinatewise to representatives and compare the orders of application by uniqueness of the limit. It follows that $\Lambda$ is a ring homomorphism intertwining the quotient actions $\sigma_j$ with the original action. A constant family of residue classes has a constant representative sequence, so $\Lambda$ is an $R$-algebra map. If some $R_j$ were infinite, choose a sequence whose representatives are pairwise distinct modulo $j!$. Its limit would require an ultrafilter set of indices on which they all equal one residue class modulo $j!$. This set has at most one element, a contradiction. Hence every $R_j$ is finite. Each $\sigma_j$ has $p$th power the identity, so the preceding transfer result gives tameness on the quotients. [Lean source · Algebra structure, equivariance, and finiteness](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=99#L90)

[Lean source](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=99#L84)

## Local spanning and descent for matrices

### L104 IsTameAtLevel.exists_smul_mem_span_fixedPoints

Let $\tau$ be a $\sigma$-semilinear action on the $R$-module $V$, with $\tau^p=1$. Fix a prime ideal $P$ excluding $m$. For each $0<j<p$, tameness supplies $u_j$ with $\sigma^j(u_j)-u_j\notin P$. In $R^p$ take the vector with coordinates

$$
w_i=\prod_{0<j<p}\bigl(\sigma^j(u_j)-\sigma^i(u_j)\bigr),\qquad 0\le i<p .
$$

For $i>0$ the factor with $j=i$ vanishes. But $w_0=r\notin P$ because none of its factors are in the prime ideal. The image of $a\mapsto(\sigma^i(a))_{i<p}$ is multiplicatively closed and contains $1$, so its $R$-linear span is a subalgebra containing the diagonal scalars. Each factor defining $w$ is a diagonal scalar minus an image element, so $w$ belongs to this span. [Lean source · A product supported only at the zeroth coordinate](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=111#L101)

For fixed $v\in V$, apply the $R$-linear map $(b_i)\mapsto\sum_i b_i\tau^i(v)$ to $w$ to get $rv$. On a generator $b_i=\sigma^i(a)$ the result is $\sum_i\tau^i(av)$, which is fixed by periodicity $\tau^p=1$. Thus $rv$ belongs to the $R$-linear span of the fixed vectors. [Lean source · Mapping the generators to fixed sums](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=112#L107)

[Lean source](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=112#L104)

### L120 IsTameAtLevel.hilbert90_gl

Let $c\in\mathrm{GL}_n(R)$ satisfy $c=I+mY$ and $c\sigma(c)\cdots\sigma^{p-1}(c)=I$. Define $\tau(X)=c\sigma(X)$ with $\sigma$ acting entrywise. Iteration gives $\tau^i(X)=c\sigma(c)\cdots\sigma^{i-1}(c)\sigma^i(X)$, so $\tau^p=1$. Since $c\equiv I\pmod m$ and $\sigma(m)=m$, every $\tau^i(I)\equiv I\pmod m$. It follows that

$$
g_0=\sum_{i=0}^{p-1}\tau^i(eI)
$$

is fixed and satisfies $g_0\equiv(\sum_{i<p}\sigma^i(e))I\equiv I\pmod m$. [Lean source · A first fixed matrix satisfying the congruence](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=139#L130)

First suppose $R$ is Artinian, so it has finitely many maximal ideals. Among fixed matrices congruent to $I$ modulo $m$, choose $g$ maximizing the set $\{Q\in\operatorname{MaxSpec}(R):\det g\notin Q\}$ by inclusion. If $\det g=d$ is a nonunit, choose a maximal ideal $P$ containing $d$. Then $m\notin P$, since otherwise $g\equiv I\pmod P$. Apply local spanning to the column action $v\mapsto c\sigma(v)$. It gives $r\notin P$ such that each $r e_i$ is a linear combination of fixed columns, with $e_i$ the standard basis. Expand the determinant $r^n$ of these combinations by columns. It is nonzero modulo $P$, so some matrix $v$ consisting of fixed columns has $\det v\notin P$. [Lean source · Choosing a fixed matrix invertible at a new maximal ideal](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=151#L135) · [Mathlib source · Finiteness of the maximal spectrum](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/Artinian/Module.lean#L514-L518)

To patch $v$ into $g$ at $P$, use Artinianness to stabilize the descending sequence of principal ideals generated by powers of the determinant. Take $k,y$ with $d^{k+1}y=d^k$, and let

$$
N=\prod_{i=0}^{p-1}\sigma^i\bigl((1-d)(1-dy)\bigr).
$$

The product is fixed by $\sigma$. Since $d\equiv1\pmod m$, the factor $1-d$ gives $m\mid N$. If $d\notin Q$, cancel $d^k$ in the field $R/Q$ to get $dy=1$, so $N\equiv0\pmod Q$. At $P$, the identity $g=\tau^i(g)$ gives $d=\det(c\sigma(c)\cdots\sigma^{i-1}(c))\,\sigma^i(d)$. The first factor is a unit, so $\sigma^i(d)\in P$ for every $i$. Hence $N\equiv1\pmod P$. [Mathlib source · Stabilization of powers of a principal ideal](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/Artinian/Module.lean#L341-L351) · [Lean source · A fixed scalar for patching](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=145#L139)

Put $g'=g+N(v-g)$. It remains fixed by $\tau$ and congruent to $I$ modulo $m$. At each original good maximal ideal $Q$, we have $g'\equiv g\pmod Q$. At $P$ we have $g'\equiv v\pmod P$, so the new matrix has nonzero residual determinant at more maximal ideals. This contradicts maximality, hence $g$ is invertible. [Lean source · Patching and the maximality contradiction](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=156#L149)

If $R$ has the ultrafilter limit property, reduce the data to the finite Artinian rings $R/(j!R)$. Tameness and the twisted norm equation pass to each quotient. Take an invertible matrix $g_j$ there with the desired relation and congruence. Apply the $R$-algebra map $\Lambda$ entrywise to these matrices and their inverses. Multiplicativity preserves invertibility, linearity over $R$ preserves the congruence, and equivariance gives the original twisted equation. [Equivariant algebra map from the product of quotients](/proof/notes?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean#l84-istameatlevelexists_alghom_of_finite_quotients) · [Lean source · Lifting the matrices from the finite quotients](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=129#L120)

[Lean source](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=156#L120)

### L161 IsTameAtLevel.hilbert90_unit

Let $x$ be a unit with $x\equiv1\pmod m$ and $\prod_{i<p}\sigma^i(x)=1$. Regard this unit as an invertible $1\times1$ matrix and apply matrix Hilbert 90 to obtain invertible $k\equiv I\pmod m$ with $x\sigma(k)=k$. Taking determinants gives a unit $g\equiv1\pmod m$ with $x\sigma(g)=g$. [Lean source · Hilbert 90 for units at the same level](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=163#L158)

## The norm on congruence units

### L170 IsTameAtLevel.exists_norm

First let $R$ be finite. The group $H=\{z\in R^\times:z\equiv1\pmod m\}$ is finite, abelian, and stable under $\sigma$. Define $D(z)=z/\sigma(z)$ and $N(z)=\prod_{i<p}\sigma^i(z)$. We have $\ker D=H^\sigma$, and the periodic product identity gives $\operatorname{im}N\subset H^\sigma$. Cancellation of adjacent factors gives $N(D(z))=1$. Hilbert 90 for units supplies the reverse inclusion, so $\ker N=\operatorname{im}D$. Hence

$$
|\operatorname{im}N|
=\frac{|H|}{|\ker N|}
=\frac{|H|}{|\operatorname{im}D|}
=|\ker D|.
$$

Containment and equal cardinality give $\operatorname{im}N=H^\sigma$. For a fixed unit $x\in H$, take $z\in H$ with $N(z)=x$. Its inverse lies in $H$ as well, also seen directly from divisibility of $z^{-1}-1=-z^{-1}(z-1)$ by $m$. [Hilbert 90 for congruence units](/proof/notes?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean#l161-istameatlevelhilbert90_unit) · [Lean source · Surjectivity from the kernel and image orders](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=187#L178)

If $R$ has the ultrafilter limit property, apply the finite-ring result to the image of $x$ in each finite quotient. Apply $\Lambda$ to the chosen units to get a unit of the original ring. Since $\Lambda$ is an $R$-algebra map intertwining the actions, it preserves both congruences and the norm equation. [Lean source · Equivariant lifting of the norm preimages](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=177#L170)

[Lean source](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=187#L170)
