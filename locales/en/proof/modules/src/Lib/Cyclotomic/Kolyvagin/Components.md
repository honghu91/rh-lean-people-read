# Cyclotomic twists and cocycles with vanishing conditions

### L17 cycPowDirichlet

Take the $e$th power of the $\ell$-adic cyclotomic character with values extended to $O^\times$. Multiply it by the unit character obtained by applying $\psi$ to the cyclotomic character modulo $N$. The two factors are homomorphisms and their product is $\Upsilon=\mathrm{cyc}_\ell^e\psi$. [Lean source](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponents.lean&view=source&end=18#L17)

### L22 vanishingCocycles

Take the locally constant $B$-valued functions satisfying $x(gh)=x(g)+\chi(g)x(h)$ with $x$ vanishing on $s$. The zero function satisfies both conditions. Addition preserves the cocycle equation term by term. Scalar multiplication also preserves it because $O$ is commutative and scalars commute with the action of $\chi(g)$. Locally constant functions form a submodule, so these conditions together define an $O$-submodule. [Lean source](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponents.lean&view=source&end=24#L22)

### L28 inertiaOff

Take elements of $\operatorname{Gal}(\Omega/\mathbb Q(\mu_N))$ lying in the inertia group at some place $A$, with valuation $1$ on $\ell$ and valuation at least $1$ on every prime $r$ of $T$. Thus $A$ is away from $\ell$ and from the primes specified by $T$. [Lean source](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponents.lean&view=source&end=29#L28)

### L33 component

In L22 set $\chi=\Upsilon^{-1}$ and $B=O/\ell^\nu O$. Require vanishing on complex conjugation and on the intersection of the cyclotomic kernel $\operatorname{Gal}(\Omega/\mathbb Q(\mu_N))$ with the union of two sets. These are the inertia elements at places away from $\ell$ and the decomposition group elements at places above $\ell$ specified by $\mathrm{shaLocalSet}$. [Lean source](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponents.lean&view=source&end=34#L33)
