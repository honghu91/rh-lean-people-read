# Ramification index and residue degree of a local extension

### L13 valuation_residueCard_lt_one

The residue field cardinality equals the index of the maximal ideal as an additive subgroup of the ring of integers. Hence that cardinality times $1$ belongs to the maximal ideal. Its elements have valuation strictly less than $1$, giving the inequality. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalExtension.lean&view=source&end=15#L13)

### L19 IsLocalGalois.of_finite

Let $V\le\Gamma$ be open, with fixed field $k'$ finite over the local base field $k$. Write $O=A\cap k$ and $P=A\cap k'$. By `IsLocalGalois.frobenius_spec`, every element of $A$ is integral over $O$. Thus $P$ is the integral closure of $O$ in $k'$. The extension is separable in characteristic zero, and $O$ is a discrete valuation ring. Its integral closure is therefore a finite torsion-free $O$-module, hence free of rank $[k':k]=[\Gamma:V]$. The ring $P$ is a Noetherian valuation ring and the base uniformizer is still in the maximal ideal of $P$, so $P$ is a discrete valuation ring. The residue field of $P$ is finite over that of $O$, and every element of $V$ still preserves $A$. This gives the local Galois conditions for $k'$.

Put $D=[\Gamma:V]$ and let $\pi,\pi'$ be uniformizers of the base and extension fields. Since the valuation of $\pi$ is less than $1$, we have $v(\pi)=v(\pi')^e$ with $e>0$. If the residue degree is $f$, then $q'=q^f$. For any $x\in O$, the free module isomorphism gives $P/xP\cong (O/xO)^D$ as modules. Their natural-number cardinalities agree, with infinite sets assigned zero in Lean. This applies in particular to a natural number $n$. On the other hand, counting modulo a power of the uniformizer gives $(q')^e$ elements in $P/\pi P$, and the free module formula gives $q^D$. Since $q>1$, we obtain $ef=D$.

For any nonzero $z$, write $\operatorname{ord}_k(z)=a/b$ with $b>0$. The normalized valuation formula gives $v(z)^b=v(\pi)^a=v(\pi')^{ea}$, hence $b\operatorname{ord}_{k'}(z)=ea$. Thus $\operatorname{ord}_{k'}=e\operatorname{ord}_k$. If $V$ contains the inertia group, choose a Frobenius $\tau\in V$ for $k'$ and a Frobenius $\sigma$ for $k$. The elements $\tau$ and $\sigma^f$ both act by the $q^f$-power on the residue field and differ by inertia, so $\sigma^f\in V$. The elements $\sigma^j i$ are dense in $\Gamma$, and each inertia element $i$ lies in $V$. Since $V$ is open, every left coset has a representative $\sigma^j$. Reduce the exponent using $\sigma^f\in V$ to arrange $0\le j<f$. Thus $D\le f$, and $ef=D>0$ gives $e=1$. [Arithmetic Frobenius, integrality, and density](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FLocalFrobenius.lean#l81-islocalgaloisfrobenius_spec) · [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalExtension.lean&view=source&end=49#L19)

### L53 IsLocalGalois.exists_ordRat_eq_intCast

Take the open stabilizer $V$ of the nonzero element $x$. Its fixed field $k'$ contains $x$, and $V$ contains inertia by hypothesis. By L19 the ramification index is $1$, so the normalized orders coincide. In $k'$ we can write $x$ as a unit times an integral power of a uniformizer, so its order is an integer. This is also its order normalized over $k$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalExtension.lean&view=source&end=56#L53)
