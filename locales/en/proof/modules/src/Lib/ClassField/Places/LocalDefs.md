# Local valuations, cyclotomic characters, and the local Artin map

### L26 IsUniformiser

Use a multiplicative valuation to define a uniformizer. The condition is that the valuation of any $x$ in $K$ is below $1$ exactly when it is at most the valuation of $\pi$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalDefs.lean&view=source#L26)

### L29 fixedFieldOf

Take the common fixed elements of $H$ acting on $\Omega$. The action is by field automorphisms fixing $K$, so the fixed elements contain $K$, are closed under field operations, and form an intermediate field. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalDefs.lean&view=source&end=30#L29)

### L38 cycCharMod

Suppose $N\ne0$ and $\Omega$ has enough $N$th roots of unity. Regard a group element as a ring automorphism of $\Omega$, then apply the cyclotomic character modulo $N$. A primitive $N$th root $\zeta$ maps to $\zeta^a$, where $a\in(\mathbb Z/N\mathbb Z)^\times$. Composition multiplies the exponents, giving a group homomorphism. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalDefs.lean&view=source&end=39#L38)

### L42 QZChar.toHom

Write the target of $\chi(g)$ multiplicatively. For trivial coefficient action the first cocycle identity is $\chi(gh)=\chi(g)+\chi(h)$, which is the homomorphism law in this notation. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalDefs.lean&view=source#L42)

### L45 QZChar.ker

Take the kernel of the group homomorphism defined by the character, the subgroup of elements satisfying $\chi(g)=0$. [The group homomorphism given by the character](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FLocalDefs.lean#l42-qzchartohom) · [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalDefs.lean&view=source#L45)

### L49 QZChar.abelianLift

The target is abelian, so the commutator subgroup lies in the kernel of the character. The kernel is closed as the continuous preimage of a closed singleton in the discrete target. It therefore contains the closure of the commutator subgroup. The quotient group universal property makes $\chi$ descend to the topological abelianization. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalDefs.lean&view=source&end=50#L49)

### L56 DiscreteUnits.ofBase

Send a unit of $K^\times$ to $\Omega^\times$ by the algebra embedding. The action commutes with scalars from $K$ and fixes $1$, so it fixes every element coming from $K$. Restrict the unit homomorphism to the invariant subgroup and write both groups additively. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalDefs.lean&view=source&end=57#L56)

### L63 residueCard

Take the residue field of the valuation ring on $K$ induced by $A$ and its natural-number cardinality, with value $0$ by convention when the field is infinite. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalDefs.lean&view=source#L63)

### L67 ordRat

Use choice among additive homomorphisms $f:\Omega^\times\to\mathbb Q$. The required property is that for every uniformizer $\pi$ of $K$, the equality $\lvert x\rvert_A^n=\lvert\pi\rvert_A^a$ holds exactly when $n f(x)=a$. Under the local hypotheses, existence of the normalized order gives the chosen map this property. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalDefs.lean&view=source&end=68#L67)

### L72 IsClassOfInv

Require $b$ to be injective. For a character $\chi$ trivial on inertia, an arithmetic Frobenius $\phi$, and an invariant coefficient $w$ of integer valuation order $n$, also require the cyclic class identity $(\chi,w)=n\,b(\chi(\phi))$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalDefs.lean&view=source&end=74#L72)

### L78 classOfInv

Use choice for an additive map from $\mathbb Q/\mathbb Z$ to second cohomology with the prescribed invariant property. The construction in the local-field case supplies a witness, so the selected map has that property. [The local classes corresponding to Brauer invariants](/proof/notes?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean#l55-islocalgaloisisclassofinv_classofinv) · [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalDefs.lean&view=source#L78)

### L82 IsLocalArtin

Evaluate each $\chi$ on $f(x)$ through the abelianization, and take the second cohomology class corresponding to that invariant. Require it to be the negative of the cyclic class $(\chi,x)$ obtained by mapping $x$ into the invariant coefficients. [Taking the cohomology class of an invariant](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FLocalDefs.lean#l78-classofinv) · [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalDefs.lean&view=source&end=84#L82)

### L92 localArtin

Use choice among homomorphisms from $K_v^\times$ to the topological abelianization of the decomposition group. After precomposing with $K^\times\to K_v^\times$, the required property is the local Artin identity with base field the fixed field of the decomposition group. When the chosen place lies over $v$, the corresponding existence theorem ensures the selected map has this property. [The local Artin identity for the chosen homomorphism](/proof/notes?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean#l50-isplaceoverislocalartin_localartin) · [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalDefs.lean&view=source&end=93#L92)

### L96 placeOver

Use choice with $\operatorname{IsPlaceOver}(A,v)$ to select a valuation ring of $\Omega$ above $v$. Existence of extensions of the valuation ensures that the chosen place lies over $v$. [The selected place lies over the given finite place](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean#l90-finplaceisplaceover_placeover) · [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalDefs.lean&view=source#L96)
