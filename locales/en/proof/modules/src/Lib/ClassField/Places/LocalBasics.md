# Principal units and decomposition groups at completely split primes

### L14 galUnitsRep

Galois elements act on $\Omega^\times$ by group automorphisms. With multiplication written additively, these automorphisms commute with multiplication by every integer, giving a $\mathbb Z$-linear representation. Use the existing `unitsRep` construction. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalBasics.lean&view=source#L14)

### L18 principalUnits

Take the nonzero elements of the valuation ring $B$ congruent to $1$ modulo its maximal ideal as a subgroup of $\Omega^\times$. They form the kernel of reduction on the units and are closed under multiplication and inverse. Written additively, this gives the stated subgroup. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalBasics.lean&view=source&end=19#L18)

### L21 exists_isPlaceOver_prime

By `exists_rat_place_of_prime` take the place $v$ of $\mathbb Q$ corresponding to $q$. Since $B(q)<1$, the place $B$ lies above $v$ and the residue field of $v$ has cardinality $q$. At $v$ the prime $q$ is a uniformizer with normalized additive valuation $1$. By `ordRat_ofBase`, the rational valuation computed along $B$ agrees with that value on the base field. [Place corresponding to a rational prime](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean#l97-exists_rat_place_of_prime) · [Rational valuation on base field elements](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean#l156-isplaceoverordrat_ofbase) · [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalBasics.lean&view=source&end=23#L21)

### L25 decompGroup_le_cycloGalGroup

Let $q$ be prime, let the modulus be nonzero, and assume $B(q)<1$. The congruence $q\equiv1\pmod m$ gives that $q$ is coprime to $m$, so $B(m)=1$. The inertia group at $B$ therefore fixes the $m$th roots of unity. By L21 there is an arithmetic Frobenius at $B$. Its cyclotomic character modulo $m$ is $q\equiv1\bmod m$, so it too is in the cyclotomic kernel. By `IsPlaceOver.decompGroup_le`, every open subgroup containing both inertia and this Frobenius contains the decomposition group. The cyclotomic kernel modulo $m$ is such a subgroup. [Cyclotomic character modulo the modulus on inertia](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean#l84-cyccharmod_of_mem_inertiagroup) · [Controlling decomposition by inertia and Frobenius](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean#l193-isplaceoverdecompgroup_le) · [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalBasics.lean&view=source&end=29#L25)
