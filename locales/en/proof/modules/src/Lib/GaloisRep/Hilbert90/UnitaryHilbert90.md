# Hilbert 90 for unitary groups at congruence level

Let $O$ be a commutative profinite ring with involution. The ring endomorphism $\tau$ commutes with the involution and is tame at level $0$. In particular, $\tau^p=1$ and an element of $\tau$-trace $1$ exists. Suppose also that some $\tau$-fixed $c\in O$ has $c-c^*$ invertible. Construct a correction in a characteristic-polynomial quotient ring, then use it to turn a general linear Hilbert 90 solution into a unitary one. [General linear Hilbert 90 at congruence level](/proof/notes?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean#l120-istameatlevelhilbert90_gl)

### L28 exists_twisted_root

Suppose $m=m^*=\tau(m)$ and $Q$ is the characteristic polynomial of $Y$, so applying $\tau$ to its coefficients gives $Q$ again, by hypothesis. Let $k\in\{0,1\}$, suppose $I+mY$ is invertible, and assume $Y^*(I+mY)^k=(-1)^kY$. Construct one family of correcting polynomials whose values can be taken at any element satisfying $Q(B)=0$ in an $O$-algebra with compatible involution.

In $A=O[X]/(Q)$ write $b=[X]$ and $u=1+mb$. By invertibility of $I+mY$ and the criterion for polynomial evaluation, $1+mX$ and $Q$ are coprime, so $u$ is invertible. Let $\theta$ apply $\tau$ to coefficients and fix $b$. Let $\sigma$ apply the involution to coefficients and send $b$ to $(-1)^k b u^{-k}$. Choose a polynomial $w$ representing $u^{-1}$. The matrix relation gives $Y^*$ as $\bigl(X(-w)^k\bigr)(Y)$. Its characteristic polynomial is obtained by applying the involution to the coefficients of $Q$. The characteristic-polynomial divisibility for composition makes the resulting polynomial vanish at $(-1)^k b u^{-k}$, so $\sigma$ is well-defined on the quotient. For $k=0$, $\sigma$ fixes $b$. For $k=1$ we have $\sigma(b)=-b/u$ and $\sigma(u)=u^{-1}$. Both cases give $\sigma^2=1$. Since $\tau$ commutes with the coefficient involution and $\tau$ fixes $m$, the maps $\theta$ and $\sigma$ commute. [Invertibility criterion for polynomial evaluation](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FValuedMatrix.lean#l37-isunit_aeval_iff_iscoprime) · [Characteristic-polynomial divisibility for composition](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FValuedMatrix.lean#l31-charpoly_dvd_charpoly_aeval_comp) · [Lean source · Define the two commuting maps on the quotient](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FUnitaryHilbert90.lean&view=source&end=49#L35)

Put $S=A^\theta$ and $n_k=mb^{1-k}\in S$. Since $Q$ is monic, the additive group of $A$ is a finite power of $O$, so it satisfies the profiniteness condition. The finite period and trace-one element at level $0$ pass from $\tau$ to $\theta$ via the coefficient map into $A$. The trace-one element gives an additive projection onto the fixed subring, so $S$ is profinite as well. The map $\sigma$ preserves $S$ and $n_k$, and $c-c^*$ remains a unit in $S$. Thus $\sigma$ satisfies the order-two tameness condition at modulus $n_k$. Construct $T\in S^\times$ according to the value of $k$. [Profiniteness of the fixed subring](/proof/notes?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean#l68-isprofiniteringeqlocus) · [An invertible involution difference gives order-two tameness](/proof/notes?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean#l39-istameatlevelof_skew)

- If $k=0$, then $u=1+n_0$ is fixed by $\sigma$, and $u^{-1}\equiv1\bmod n_0$. Surjectivity of the unit norm at this level gives $T\equiv1\bmod n_0$ with $T\sigma(T)=u^{-1}$.
- If $k=1$, then $u\sigma(u)=1$ and $u\equiv1\bmod n_1$. Unit Hilbert 90 gives $T\equiv1\bmod n_1$ with $u\sigma(T)=T$.

Thus $T=1+mb^{1-k}y$ for some $y\in S$, and

$$
T^{1-k}u\,\sigma(T)=T^k .
$$

A polynomial representative of $y$ therefore has its quotient class fixed by $\theta$. [Lean source · Apply norm surjectivity or unit Hilbert 90 in the fixed ring](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FUnitaryHilbert90.lean&view=source&end=65#L50) · [Unit Hilbert 90](/proof/notes?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean#l161-istameatlevelhilbert90_unit) · [Surjectivity of the unit norm](/proof/notes?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean#l170-istameatlevelexists_norm)

If $\tau$ is also tame at level $m$, transfer this to $A$. The unit norm is then surjective onto the $\theta$-fixed units congruent to $1$ modulo $m$, including $T$. Take a unit $1+mz$ with inverse $1+mz'$ such that $\prod_{i=0}^{p-1}\theta^i(1+mz)=T$. Finally $Q(B)=0$ induces evaluation $A\to O[B]$, which carries the fixed-polynomial, inverse, and norm identities to $B$. If $B^*(1+mB)^k=(-1)^kB$, evaluation also intertwines $\sigma$ with the involution, since they agree on coefficients and the generator. This gives $T^{1-k}(1+mB)T^*=T^k$. [Lean source · Lift by the norm and transfer the identities by evaluation](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FUnitaryHilbert90.lean&view=source&end=74#L66)

[Lean source](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FUnitaryHilbert90.lean&view=source&end=74#L28)

### L79 exists_fixed_orthonormal_frame

Let $Y$ be invertible, Hermitian, and fixed by $\tau$. Set $B=Y-I$ and apply L28 to its characteristic polynomial with $m=1$ and $k=0$. Cayley–Hamilton makes evaluation at $B$ well-defined. We have $B=B^*$ and $I+B=Y$ invertible. This gives $T=I+B y(B)$ with $\tau(T)=T$ and $TYT^*=I$. Set $g=T^*$ and $W=y(B)^*$ to obtain

$$
g=I+W(Y-I),\qquad \tau(g)=g,\qquad g^*Yg=I .
$$

The difference $g-I=W(Y-I)$ transfers congruence of $Y$ to the identity to the same congruence for $g$. [Lean source · Apply the construction with $k=0$ to $Y-I$](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FUnitaryHilbert90.lean&view=source&end=83#L76)

### L88 unitary_hilbert90_at_level

Let $m$ be self-adjoint, let $\tau$ be tame at level $m$, and let $s$ be unitary with $s\equiv I\bmod m$ and $s\,\tau(s)\cdots\tau^{p-1}(s)=I$. General linear Hilbert 90 gives an invertible $a\equiv I\bmod m$ satisfying $s\,\tau(a)=a$. Put $C=a^*a$. From $s^*s=I$ and commutation of $\tau$ with the involution,

$$
\tau(C)=\tau(a)^*\tau(a)
=(s\,\tau(a))^*(s\,\tau(a))=a^*a=C.
$$

The matrix $C$ is invertible and Hermitian, and each entry of $C-I$ belongs to $mO$. L79 gives a fixed correction $b=I+W(C-I)$ with $b^*Cb=I$, so $b\equiv I\bmod m$. Set $g=ab$. It satisfies $g^*g=I$ and $g\equiv I\bmod m$. Finally,

$$
s\,\tau(g)=s\,\tau(a)\tau(b)=ab=g .
$$

This gives the unitary solution $s=g\,\tau(g)^{-1}$ at the same congruence level. [Lean source · Extract a fixed Gram matrix and correct the general linear solution](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FUnitaryHilbert90.lean&view=source&end=96#L85)
