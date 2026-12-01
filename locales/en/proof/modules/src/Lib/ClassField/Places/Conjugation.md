# Complex conjugation, decomposition and inertia groups, and the Artin map

### L17 star_mem_placesDividing

The prime ideal of the conjugate finite place is the conjugate prime ideal. Conjugation fixes the image of the natural number $T$ in the ring of integers, so the conjugate prime contains it precisely when the original prime does. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FConjugation.lean&view=source&end=18#L17)

### L21 idOrConjInv

For the Boolean value true take $g$. For false take $(cgc^{-1})^{-1}$, where $c$ is the chosen complex conjugation. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FConjugation.lean&view=source#L21)

### L23 conjGal_conjGal

Since $c^2=1$, conjugating twice gives $c(cgc^{-1})c^{-1}=g$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FConjugation.lean&view=source#L23)

### L25 cmConj_conjGal_smul

The definition of conjugation and $c^2=1$ give $c((cgc^{-1})x)=g(c(x))$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FConjugation.lean&view=source&end=26#L25)

### L28 continuous_conjGal

Take the ring embedding $c:\Omega\to\Omega$. The identity at L25 makes it equivariant for the conjugation map. The continuity criterion via an equivariant embedding gives continuity of conjugation. [Continuity of a Galois map from an equivariant embedding](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean#l55-continuous_of_equivariant_emb) · [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FConjugation.lean&view=source&end=29#L28)

### L31 cycChar_conjGal

Apply L25 to roots of unity of $\ell$-power order. The ring embedding $c$ preserves powers and the orders of roots of unity. Thus the action exponents agree at each level before and after conjugation, giving equality of the $\ell$-adic cyclotomic characters. [An equivariant embedding preserves the cyclotomic character](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean#l120-cycchar_eq_of_equivariant) · [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FConjugation.lean&view=source&end=32#L31)

### L36 artinMap_star

Give $E$ the scalar structure over itself via conjugation, extended by $c$ on $\Omega$. The identity at L25 intertwines $g$ and $cgc^{-1}$ through this embedding. Apply `artinMap_adeleNorm` to this extension of degree $1$. In the original idele group the norm is conjugation, since the scalar embedding is conjugation and its composite with the norm is the first power. Hence the class of $cgc^{-1}$ represents $\operatorname{Art}(\bar x)$. [Norm compatibility of the Artin map](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean#l169-artinmap_adelenorm) · [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FConjugation.lean&view=source&end=40#L36)

### L44 conjPlace

Pull back the valuation ring $A$ along $c$, taking the elements $x$ with $c(x)\in A$. This defines the conjugate place. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FConjugation.lean&view=source#L44)

### L48 conjPlace_conjPlace

Two such pullbacks equal the pullback along $c^2=1$, recovering the original valuation ring. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FConjugation.lean&view=source#L48)

### L53 IsPlaceOver.conjPlace_star

An integer $x$ lies in the maximal ideal of $\bar A$ exactly when $c(x)$ lies in the maximal ideal of $A$. The restriction of $c$ to $E$ is its original conjugation. Since $A$ lies over $v$, the condition is equivalent to $\bar x\in v$, or equivalently $x\in\bar v$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FConjugation.lean&view=source&end=54#L53)

### L56 IsFrob.conjPlace_conjGal

Since $g$ preserves $A$, its conjugate $cgc^{-1}$ preserves $\bar A$. Transport the residue relation from $A$ to $\bar A$ by L25. The map $c$ preserves $q$th powers, so $cgc^{-1}$ induces the $q$th-power Frobenius on residues at $\bar A$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FConjugation.lean&view=source&end=57#L56)

### L62 conjGal_mem_inertiaGroup_iff

Inertia consists of decomposition group elements acting trivially on residues. Conjugation by $c$ transports the valuation ring and its residue field, so it sends inertia to inertia at the conjugate place. Conjugate again using L23 and L48 for the converse. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FConjugation.lean&view=source&end=63#L62)

### L66 cycChar_eq_one_of_mem_inertiaAbove

The membership condition gives a finite place $v$ away from $\ell$ and a place $A$ above it such that $g$ belongs to inertia there. The multiplicative valuation of $\ell$ at $A$ is therefore $1$. Inertia acts trivially on roots of unity of $\ell$-power order, so the $\ell$-adic cyclotomic character is $1$. [Inertia acts trivially on the relevant roots of unity](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean#l113-cycchar_of_mem_inertiagroup) · [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FConjugation.lean&view=source&end=68#L66)

### L75 IsFromU1.apply_idOrConjInv

The true branch holds by definition. In the false branch, use surjectivity of the global Artin map to take $\operatorname{Art}(x)=[g]$. By L36 and multiplicativity, $\operatorname{Art}(\bar x^{-1})=[(cgc^{-1})^{-1}]$. Since $\bar x^{-1}/\overline{\bar x^{-1}}=x/\bar x$, evaluating the same idele character from the $\operatorname{IsFromU1}$ condition gives $\chi((cgc^{-1})^{-1})=\chi(g)$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FConjugation.lean&view=source&end=77#L75)

### L81 IsFromU1.eq_one_of_mem_decompGroup

In the decomposition group the fiber of $\chi$ at $\chi(g)$ is open by local constancy of $\chi$. Its image in the topological abelianization is nonempty and open. By `denseRange_localArtin`, choose $x\in E_v^\times$ whose local Artin symbol lies in that image and take a representative $s$ in the same fiber. The global Artin symbol of the single-place idele $a$ is the class $[s]$. The $\operatorname{IsFromU1}$ condition gives $\chi(s)=\eta(a/\bar a)$. Only the components at $v,\bar v$ can be nontrivial in this ratio, and both lie in the conjugation closure of $S$. Thus the unit and congruence conditions on $\eta$ hold, so $\chi(g)=\chi(s)=1$. [Density of the local Artin image](/proof/notes?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean#l124-isplaceoverdenserange_localartin) · [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FConjugation.lean&view=source&end=86#L81)

### L91 IsFromU1.eq_one_of_mem_inertiaAbove

Choose $v$ outside $I\cup\bar I$ whose inertia contains $g$. Apply `exists_localArtin_eq` with exponent $0$ to the trivial residue action of $g^{-1}$. It gives a unit $x\in E_v^\times$ whose local Artin symbol is the class of $g$. Write $a$ for its single-place idele. Then $\chi(g)=\eta(a/\bar a)$. The ratio is a unit at every place and its component at each place of $I$ is $1$, because $v,\bar v$ both lie outside $I$. These are sufficient conditions for triviality of $\eta$, giving $\chi(g)=1$. [`exists_localArtin_eq`](/proof/notes?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean#l146-isplaceoverexists_localartin_eq) · [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FConjugation.lean&view=source&end=95#L91)
