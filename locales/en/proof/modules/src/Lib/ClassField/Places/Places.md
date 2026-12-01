# Prime ideals of number fields and valuation rings of algebraic closures

### L16 algebraMap_ringOfIntegers_mem

Every $x\in\mathcal O_K$ is integral over $\mathbb Z$, so its image in $\Omega$ is integral over the valuation ring $A$ containing the integers. A valuation ring is integrally closed in its fraction field. Hence the image lies in $A$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source&end=17#L16)

### L21 centrePrime

Use L16 to map $\mathcal O_K$ to $A$ and pull back the maximal ideal of $A$. This defines the center of $A$ on $K$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source&end=22#L21)

### L24 mem_centrePrime

By definition $x$ belongs to the center exactly when its image in $A$ lies in the maximal ideal. This ideal consists of the elements of valuation strictly less than $1$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source#L24)

### L26 Typeclass instance L26

Restricting the valuation twice along $K\subseteq k\subseteq\Omega$ equals restriction along the composite. The composite is $K\to\Omega$, giving the required instance of extension of valuations. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source&end=27#L26)

### L29 isUniformiser_iff_of_isEquiv

Assume $w$ is equivalent to the restricted valuation and that some element has $w$-value $\exp(-1)$. Equivalence rewrites the uniformizer condition as the assertion that for all $x$, $w(x)<1$ exactly when $w(x)\le w(\pi)$. In the discrete value group, being strictly below $1$ is equivalent to being at most $\exp(-1)$, so $w(\pi)=\exp(-1)$ gives the criterion. Conversely apply the criterion to $\pi$ to obtain $w(\pi)\le\exp(-1)$. Applying it to an element attaining the discrete value gives $\exp(-1)\le w(\pi)$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source&end=32#L29)

### L35 Typeclass instance L35

The maximal ideal of $A$ is prime. The preimage of a prime ideal under a ring map is prime, so the center is prime. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source#L35)

### L42 IsPlaceOver.of_le_centrePrime

The ideal $v$ is maximal and the center is proper. The assumed inclusion forces equality. The membership criterion of L24 then shows that $A$ lies over $v$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source&end=43#L42)

### L46 IsPlaceOver.isPlaceOver_below

Take $x\in\mathcal O_K$ and map it into $\mathcal O_L$. Its image lies in $u$ exactly when $x\in u.\mathrm{below}(K)$. Its image in $\Omega$ agrees with the direct image from $K$. Apply the condition that $A$ lies over $u$ to this element, giving the assertion over the lower field. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source&end=47#L46)

### L52 IsPlaceOver.centrePrime_liesOver

For each $x\in\mathcal O_K$, its image lies in $\operatorname{centrePrime}(\Omega,A)$ exactly when its valuation for $A$ is less than $1$. Since $A$ lies over $v$, this is equivalent to $x\in v$. Thus the center contracts to $v$ in $\mathcal O_K$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source&end=53#L52)

### L57 IsPlaceOver.isEquiv

The ring $\mathcal O_K$ maps into $A$, and the elements of $\mathcal O_K\setminus v$ are units of $A$. Their valuations are both at least $1$ and at most $1$. Thus the restriction of $A$ to $K$ contains $\mathcal O_{K,v}$. The only valuation ring in $K$ strictly containing this discrete valuation ring is $K$ itself. Take any nonzero element of $v$. Its valuation for $A$ is below $1$, so its inverse is outside the restricted ring. Hence that ring is $\mathcal O_{K,v}$. The valuations are equivalent by `isEquiv_iff_valuationSubring`. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source&end=61#L57)

### L63 IsPlaceOver.valuationVia_eq_one_iff

Use equivalence of valuations in L57. It preserves comparisons with $1$, so the two values equal $1$ for exactly the same elements. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source&end=64#L63)

### L70 IsPlaceOver.unique

By L52, both $v$ and $v'$ are the contraction to $\mathcal O_K$ of the center of $A$ on $\mathcal O_\Omega$. Equality of the underlying prime ideals gives equality of finite places. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source&end=71#L70)

### L73 IsPlaceOver.valuation_natCast_lt_one_iff

Apply the condition that $A$ lies over $v$ to the integer $n$ in $\mathcal O_K$. Its image in $\Omega$ under the algebra map is the same integer, giving the desired equivalence. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source#L73)

### L75 IsPlaceOver.valuation_natCast_eq_one_iff

The image of $n$ lies in $A$, so its value is at most $1$. By L73 the value is strictly below $1$ exactly when $n\in v$. It therefore equals $1$ exactly when $n\notin v$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source#L75)

### L79 IsPlaceOver.valuation_q_lt_one

The residue field size $v.q$ is the absolute norm of the prime ideal $v$. This integer belongs to $v$, so L73 gives $A(v.q)<1$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source#L79)

### L81 IsPlaceOver.isUniformiser_iff

By L57 the valuation of $A$ restricted to $K$ is equivalent to the discrete valuation of $v$. The latter has an element with value $\exp(-1)$, so L29 gives the criterion. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source&end=82#L81)

### L85 IsPlaceOver.smul

The element $g$ fixes $K$. Transporting the valuation ring from $A$ to $gA$ therefore preserves which elements of $\mathcal O_K$ have value below $1$. The new valuation ring lies over the same $v$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source&end=86#L85)

### L90 FinPlace.isPlaceOver_placeOver

Apply `exists_factor_valuationRing` to $\mathcal O_{K,v}\to\Omega$ to choose a valuation ring dominating $\mathcal O_{K,v}$. The preimage of its maximal ideal contains the local maximal ideal, so $v$ is contained in its center. By L42 it lies over $v$. The definition `placeOver` chooses a witness with that property. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source&end=93#L90)

### L97 exists_rat_place_of_prime

In $\mathcal O_{\mathbb Q}$, the ideal $(p)$ has absolute norm $p$ and hence is prime. Let $v$ be the corresponding finite place, so $v.q=p$. The normalized discrete valuation of the generator $p$ at $v$ is $\exp(-1)$. If $w\ne v$, the maximal ideal $w$ omits $p$, since otherwise it contains and equals $(p)$. Thus $p$ has value $1$ at $w$. If $A(p)<1$, L24 puts $p$ in the center. Then $(p)$ is contained in the center and L42 shows $A$ lies over $v$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source&end=105#L97)

### L109 Typeclass instance L109

The field $K$ is the fraction field of $\mathcal O_K$. By `IsFractionRing.comap_isAlgebraic_iff`, algebraicity of $\Omega$ over $K$ restricts along the fraction field map to algebraicity over $\mathcal O_K$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source#L109)

### L111 Typeclass instance L111

The ring $\mathcal O_\Omega$ is the integral closure of $\mathcal O_K$ in the algebraic extension $\Omega$, and its fraction field is $\Omega$. The action preserves integrality, so it restricts to the rings of integers. By `IsGaloisGroup.of_isFractionRing`, the action on fraction fields gives the Galois group action on the integer rings. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source&end=112#L111)

### L114 exists_isPlaceOver_of_val_ne_one

Suppose $x\in\Omega$ is nonzero with $A(x)\ne1$. If $\operatorname{centrePrime}(K,A)=0$, every nonzero element of $\mathcal O_K$ has value $1$. Taking quotients shows the valuation on $K^\times$ is trivial. The trivial valuation remains trivial on an algebraic extension. Indeed, if a nonzero algebraic element has value above $1$, the leading term of its minimal polynomial strictly dominates every other term. If its value is below $1$, the nonzero constant term instead strictly dominates. The ultrametric inequality rules out a zero sum in either case. This contradicts $A(x)\ne1$. Hence the center is a nonzero prime of $\mathcal O_K$, giving a finite place below $A$ by L42. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source&end=117#L114)

### L123 finite_ramified

For each $g\notin U$, faithfulness on the integers gives $x\in\mathcal O_\Omega$ with $gx\ne x$. The action on a given element is locally constant, so there is an open neighborhood of $g$ in which every $\sigma$ satisfies $\sigma x=gx$. If such a $\sigma$ is in inertia at $A$, then integrality of $x$ puts it in $A$, and $gx-x=\sigma x-x$ lies in $\operatorname{centrePrime}(\Omega,A)$. If $A$ lies over $v$, L52 shows that $v$ contains the contraction of $(gx-x)$ to $\mathcal O_K$. The contraction is nonzero because the monic minimal polynomial over the rationals of the nonzero algebraic integer $gx-x$ has a nonzero integer constant term in that principal ideal. Only finitely many $v$ contain the contraction. The complement $G\setminus U$ is closed in the compact group $G$, so choose a finite cover by these neighborhoods. Outside the union of their finite exceptional sets, every inertia group over the place is contained in $U$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source&end=130#L123)

### L136 IsPlaceOver.exists_above

The absolute norm of $v$ is a nonzero integer with valuation below $1$ for $A$. Regard it as an element of $L$ and use L114 to find a finite place $u$ of $L$ below $A$. By L46 it restricts to a finite place of $K$ with the same property. Uniqueness in L70 gives $u.\mathrm{below}(K)=v$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source&end=138#L136)

### L142 IsPlaceOver.exists_smul

By L52 the centers of $A,A'$ on $\mathcal O_\Omega$ both contract to $v$. With $\mathcal O_\Omega$ discrete, open element stabilizers make the action continuous. Use `IsInvariant.exists_smul_of_under_eq_of_profinite` to obtain $g\in\Gamma$ moving the first center to the second. Transport of a valuation ring also transports its center, so $gA$ and $A'$ have the same center.

For any $x\in\Omega$, the fixed field $F$ of its open stabilizer is a finite extension containing $x$. By L136, $A'$ lies over a finite place $w$ of $F$. The two centers have equal contractions to $\mathcal O_F$, so $gA$ also lies over $w$. By L57 both restrictions to $F$ have the valuation ring of $w$. Thus $x\in gA$ exactly when $x\in A'$. Applying this to all $x$ gives $gA=A'$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean&view=source&end=150#L142)
