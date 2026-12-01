# Galois groups, valuations, inertia, and Frobenius

### L15 Ω

Choose a fixed algebraic closure of $\mathbb Q$. Its field structure, algebraic closedness, and characteristic zero are inherited from the algebraic closure construction. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L15)

### L17 Typeclass instance L17

Every element of the fixed algebraic closure $\Omega$ of $\mathbb Q$ is algebraic over $\mathbb Q$, by `AlgebraicClosure.isAlgebraic`. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L17)

### L21 ClosurePlace

Represent a place of $\Omega$ by a valuation subring. This includes the trivial valuation, whose valuation ring is all of $\Omega$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L21)

### L25 IsComplexConj

Require an embedding $j:\Omega\to\mathbb C$ for which the action of $c$ agrees with complex conjugation in $\mathbb C$. Thus $j(cx)=\overline{j(x)}$ for every $x$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L25)

### L31 DiscreteUnits

Take the unit group of $\Omega$ in additive notation, so addition corresponds to multiplication of the original units. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L31)

### L33 Typeclass instance L33

Give the additively written unit group the discrete topology. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L33)

### L35 Typeclass instance L35

The topology in L33 is discrete by definition. The instance follows by reflexivity. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L35)

### L39 IsProGalois

This class gives an action of $\Gamma$ as the Galois group of the Galois extension $\Omega/K$, with faithfulness, the fixed-field condition, and compatibility with scalars. The group is compact and totally disconnected, and the stabilizer of every field element is open. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source&end=41#L39)

### L44 Typeclass instance L44

When the valuation ring $A$ is used as a function, use its associated multiplicative valuation $A(x)$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L44)

### L50 decompGroup

For the action of $\Gamma$ on valuation rings, take the stabilizer of $A$, consisting of the group elements that carry $A$ onto itself. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L50)

### L54 valuationVia

Embed $x\in K$ in $\Omega$ and apply the multiplicative valuation associated to $A$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L54)

### L57 valRingBelow

Pull the valuation back along $K\to\Omega$ and take its valuation ring. Identifying $K$ with its image, this is $A\cap K$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L57)

### L61 IsLocalGalois

Keep the structure of `IsProGalois` and require $\Omega$ to be algebraically closed of characteristic zero. Also require that $\Gamma$ stabilize $A$ and that $A\cap K$ be a discrete valuation ring with finite residue field. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source&end=65#L61)

### L71 unitsRep

Each group element acts on $\Omega^\times$ by a field automorphism. It preserves multiplication and integer powers, giving a $\mathbb Z$-linear representation on the additively written unit group. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source&end=72#L71)

### L76 IsFrob

Require that $\sigma$ stabilize $A$ and that for every $x\in A$ the element $\sigma x-x^q$ belong to its maximal ideal. Thus its residue action raises elements to the $q$th power. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L76)

### L80 IsPlaceOver

Require that the contraction of the maximal ideal of $A$ to the ring of integers of $K$ be exactly $v$. Elementwise this is the equivalence of $A(x)<1$ and $x\in v$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L80)

### L85 mem_decompGroup_iff

A field automorphism $\sigma$ carries $A$ onto itself exactly when $\sigma x\in A$ and $x\in A$ are equivalent for every $x$. Apply extensionality of the valuation rings as sets. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source&end=86#L85)

### L88 smul_eq_comap

An element belongs to $gA$ exactly when its image under $g^{-1}$ belongs to $A$. This is the membership condition for the pullback of the valuation ring along $g^{-1}$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L88)

### L90 conj_mem_decompGroup_smul

If $\sigma A=A$, then $(g\sigma g^{-1})(gA)=g(\sigma A)=gA$. Hence the conjugate belongs to the decomposition group of the transported place. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source&end=91#L90)

### L93 isEquiv_comap

The valuation associated to $(j^{-1}A')$ and the pullback along $j$ of the valuation of $A'$ define the same valuation ring. By `Valuation.isEquiv_of_val_le_one`, they give the same valuation comparisons. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source&end=94#L93)

### L96 val_comap_lt_one

Equivalent valuations agree on strict comparison with one. Apply L93 and write the pullback value at $x$ as $A'(j(x))$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L96)

### L100 val_smul_lt_one

By L88, express $gA$ as the pullback along $g^{-1}$. Then L96 makes the strict inequality $A(g^{-1}gx)<1$, which is $A(x)<1$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L100)

### L104 decompGroup.map

An element $x$ is in the pullback valuation ring exactly when $j(x)\in A'$. Equivariance rewrites $j(\varphi(s)x)$ as $s\,j(x)$. Since $s$ stabilizes $A'$, membership before and after this action is equivalent. Thus $\varphi(s)$ stabilizes the pullback valuation ring. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L104)

### L106 IsFrob.map

Membership in the decomposition group is L104. If $x$ belongs to the pullback valuation ring, then $j(x)\in A'$. By equivariance and preservation of powers, $j(\varphi(s)x-x^q)=s\,j(x)-j(x)^q$, which lies in the maximal ideal of $A'$. Apply L96 to pull back this condition. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L106)

### L111 IsFrob.conj

By L88, $gA$ is the pullback along $g^{-1}$. Apply L106 using $g^{-1}$ and conjugation, with equivariance equation $g^{-1}(g\sigma g^{-1}x)=\sigma(g^{-1}x)$. This gives the Frobenius element at the transported place. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L111)

### L115 IsFrob.mul_iff

Since $\sigma$ lies in the decomposition group, so does $\sigma\tau$ exactly when $\tau$ does. For each $x\in A$, the term $\sigma(x^{q'})-x^{q q'}$ lies in the maximal ideal. Write $\sigma\tau(x)-x^{q q'}$ as the sum of that term and $\sigma(\tau(x)-x^{q'})$. The automorphism $\sigma$ preserves the maximal ideal, so the sum lies in it exactly when $\tau(x)-x^{q'}$ does. This is the Frobenius condition at exponent $q'$ for $\tau$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source&end=117#L115)

### L119 IsFrob.pow

For $n=0$ the identity induces the identity residue action, with exponent $1$. By L115 each multiplication by $\sigma$ multiplies the exponent by $q$. Induct on $n$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L119)

### L124 inertiaGroup

Take Frobenius elements of exponent $1$, namely the decomposition-group elements acting trivially on the residue field. The identity has this property. L115 with both exponents $1$ gives closure under multiplication. Since $\sigma\sigma^{-1}=1$ satisfies it, L115 also gives closure under inverses. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source&end=125#L124)

### L127 IsFrob.inv_mul

If $\sigma,\tau$ are Frobenius elements of the same exponent $q$, write $\tau$ as $\sigma(\sigma^{-1}\tau)$. The reverse implication in L115 gives exponent $1$ for $\sigma^{-1}\tau$, so it lies in inertia. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L127)

### L133 cycChar

View the action of $\Gamma$ as a homomorphism into the automorphisms of $\Omega$ and compose with the $\ell$-adic cyclotomic character. It records the compatible action exponents on roots of unity of $\ell$-power order. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L133)

### L137 cycCharIn

From the $\mathbb Z_\ell^\times$-valued character of L133, map the units along $\mathbb Z_\ell\to O$. This gives the $O^\times$-valued homomorphism. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FGaloisDefs.lean&view=source#L137)
