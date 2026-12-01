# Decomposition groups, inertia groups, and cyclotomic characters

### L17 isClosed_decompGroup

The decomposition group consists of the elements such that $\sigma x\in A\iff x\in A$ for every $x\in\Omega$. The action on a fixed $x$ is locally constant, so each condition defines a closed set. Intersecting them gives a closed decomposition group. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=18#L17)

### L23 decompGroup.val_smul

If $\sigma$ stabilizes $A$, pulling back the valuation along $\sigma$ gives the same valuation ring. The two valuations are therefore equivalent and preserve all comparisons and equalities between values. The orbit of $x$ under the decomposition group is finite. Thus $\sigma$ induces an order-preserving permutation of the finite totally ordered set of its valuation values. Such a permutation fixes every value, giving $A(\sigma x)=A(x)$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=27#L23)

### L29 isClosed_inertiaGroup

Intersect the closed decomposition group with the sets defined by $\sigma x-x\in\mathfrak m_A$ for each $x\in A$. Local constancy of the action on $x$ makes each such set closed, so their intersection is closed. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=30#L29)

### L34 eq_of_pow_eq_one_of_val_sub_lt

Put $a=x-y$. The inequality $A(a)<A(N)\le1$ gives $a\in A$ and shows that the image of $N$ in the field is nonzero, so $N>0$. Since $y^N=1$, $y$ is a unit of $A$. Expanding the difference of the powers gives $0=(y+a)^N-y^N=Ny^{N-1}a+a^2Q$ with $Q\in A$. If $a\ne0$, divide by $a$ and take valuations to obtain $A(N)=A(a)A(Q)\le A(a)$. This contradicts the strict inequality, so $a=0$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=38#L34)

### L40 eq_of_val_sub_lt_one

Substitute $A(N)=1$ in L34. Its strict inequality is then exactly $A(x-y)<1$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=41#L40)

### L49 cycCharMod_spec

Regard $\zeta$ with $\zeta^N=1$ as an element of $\mu_N$. By definition, the cyclotomic character modulo $N$ describes the action of $g$ on this group by raising to the power given by the standard representative of the character value. Taking underlying elements of $\Omega$ gives the stated equation. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=50#L49)

### L52 cycCharMod_eq_of_isPrimitiveRoot

Let $\chi_N(g)$ be the cyclotomic character value modulo $N$. By L49 and the hypothesis, $\zeta^{\operatorname{val}(\chi_N(g))}=\zeta^a$. The root $\zeta$ has order exactly $N$, so the exponents are congruent modulo $N$. Thus $\chi_N(g)=a$ in $\mathbb Z/N$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=54#L52)

### L56 cycCharMod_eq_iff

If $\chi_N(g)=a$, replace the exponent in L49 by the congruent exponent $a$ for any $N$th root of unity. Conversely choose a primitive $N$th root of unity in the algebraically closed field. Apply the assumed action formula to that root and use L52. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=58#L56)

### L60 cycCharMod_eq_of_dvd

If $N=Md$, every $M$th root of unity is an $N$th root of unity. Restrict the action formula for the character modulo $N$ to those roots. The reverse implication of L56 yields the equality modulo $M$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=61#L60)

### L63 cycCharMod_eq_one_of_dvd

Set $a=1$ in L60. Equality of the underlying ring values of units is equivalent to equality of the units, giving the desired unit equality. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=64#L63)

### L66 cycCharMod_eq_iff_unitsRep

In additive notation for units, $N u=0$ is equivalent to $u^N=1$. Likewise the action formula $\operatorname{unitsRep}(g)u=a u$ is equivalent to $g(u)=u^a$. Every $N$th root of unity is a unit, so both directions follow from L56. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=68#L66)

### L70 cycCharMod_eq_one_iff

Set $a=1$ in L66. Multiplication by the integer $1$ is the identity, and equality of units is tested on their underlying values. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=71#L70)

### L74 IsFrob.cycCharMod_eq

Take any $\zeta^N=1$. It belongs to $A$. By the Frobenius condition, $\sigma\zeta$ and $\zeta^q$ agree in the residue field, so their difference has valuation less than $1$. Both are $N$th roots of unity. Since $A(N)=1$, L40 gives $\sigma\zeta=\zeta^q$. By L56, $\chi_N(\sigma)$ is the residue class of $q$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=76#L74)

### L81 IsFrob.mem_ker_cycCharMod_iff

By L74 the underlying ring value satisfies $\chi_N(\sigma)=q$. Membership in the kernel is equivalent to that value being $1$, which says $q\equiv1\pmod N$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=82#L81)

### L84 cycCharMod_of_mem_inertiaGroup

An inertia element acts as the identity on the residue field, hence is a Frobenius of exponent $1$. Apply L81 with $q=1$ to find that the cyclotomic character modulo $N$ equals $1$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=85#L84)

### L87 zmod_eq_natCast_val

The value $\operatorname{val}(g)$ is the standard natural-number representative of the element $g$ of $\mathbb Z/N$. Its image under the natural-number map to $\mathbb Z/N$ is $g$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source#L87)

### L89 map_cycCharMod_mul

Write $\mu:\mathbb Z/N\to\Omega^\times$ additively. Since $N a=0$, we have $N\mu(a)=0$. By L66, the action of $g$ on $\mu(a)$ is multiplication by the natural-number representative of $\chi_N(g)$. Move this scalar multiplication inside the additive homomorphism $\mu$ and use L87 for the desired identity. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=91#L89)

### L93 cycCharMod_prime_pow_eq

Evaluate at each $\sigma$. The identity `cyclotomicCharacter.toZModPow` says that projection of the $\ell$-adic cyclotomic character to $\mathbb Z/\ell^r$ is the character modulo $\ell^r$. Equality of the underlying ring elements gives equality of the units. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=94#L93)

### L96 pow_dvd_cycChar_sub_iff

The kernel of $\mathbb Z_\ell\to\mathbb Z/\ell^r$ is generated by $\ell^r$. Thus $\ell^r$ divides $\chi_\ell(\sigma)-q$ exactly when their projections agree. Identify the cyclotomic projection using L93. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=97#L96)

### L102 map_cycChar_smul

Let $b$ be the standard natural-number representative of the cyclotomic character value modulo $\ell^r$. By L96, $\chi_\ell(\sigma)=b+\ell^r t$ for $t\in\mathbb Z_\ell$. Additivity gives $f(\chi_\ell(\sigma)x)=b f(x)+\ell^r f(tx)$. The hypothesis kills the second term, leaving $b f(x)$ as required. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=106#L102)

### L110 IsFrob.cycChar_eq

If $A(\ell)=1$, every $A(\ell^r)=1$. By L74 the cyclotomic character of $\sigma$ modulo $\ell^r$ is the projection of $q$. By L93 these are precisely the projections of the $\ell$-adic cyclotomic character. All the projections together separate elements of $\mathbb Z_\ell$, so the underlying character value is $q$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=111#L110)

### L113 cycChar_of_mem_inertiaGroup

An inertia element is a Frobenius of exponent $1$. Apply L110 to its underlying character value to get $\chi_\ell(\sigma)=1$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=114#L113)

### L116 cycCharMod_eq_of_equivariant

Let $a$ be the natural-number representative of the cyclotomic character of $g'$ modulo $N$. For any $\zeta^N=1$, the homomorphism $j$ sends the root to an $N$th root of unity, so $g'j(\zeta)=j(\zeta)^a$. By equivariance and injectivity of $j$, we have $g\zeta=\zeta^a$. By L56 and L87 the two cyclotomic character values agree as ring elements, hence agree as units. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=118#L116)

### L120 cycChar_eq_of_equivariant

Apply L116 for every $N=\ell^r$. By L93 this means that the two $\ell$-adic characters have the same reductions at every finite level. The projections from $\mathbb Z_\ell$ are jointly injective, so the characters agree. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=122#L120)

### L125 continuous_cycChar

Use the natural homomorphism $\Gamma\to\operatorname{Gal}(\Omega/K)$ induced by the action. It is equivariant for the identity field embedding and is continuous by `continuous_of_equivariant_emb`. The usual $\ell$-adic cyclotomic character is continuous by `cyclotomicCharacter.continuous`. Their composition is the character in question and is continuous. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=127#L125)

### L129 isOpen_ker_cycCharMod

Choose a primitive $N$th root of unity $\zeta$. Its stabilizer is open by local constancy of the action on each algebraic element. By L52, every element fixing $\zeta$ lies in the kernel of the character modulo $N$. A subgroup containing an open subgroup is open. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=131#L129)

### L137 rootPowHom

Choose a primitive $N$th root of unity $\zeta$ and define the additive homomorphism $a\mapsto\zeta^a$, with the units on the right written additively. The integer powers descend to $\mathbb Z/N$ since $\zeta^N=1$. The order of $\zeta$ is $N$, giving injectivity. Every $N$th root of unity is a power of $\zeta$, so the image consists exactly of the units killed by $N$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=140#L137)

### L142 isPrimitiveRoot_rootPowHom_one

The element $1$ in $\mathbb Z/N$ has additive order $N$. The injection of L137 preserves order, so its image as a multiplicative unit has order $N$ and is a primitive $N$th root of unity. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=143#L142)

### L147 cycloGalGroup

Take the kernel of the character modulo $N$ on $\operatorname{Gal}(\overline{\mathbb Q}/\mathbb Q)$. By L70 it consists of the automorphisms fixing every $N$th root of unity. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source#L147)

### L150 cycloField

Take the fixed field in $\overline{\mathbb Q}$ of the subgroup in L147. The next proof identifies it with the usual $N$th cyclotomic field. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source#L150)

### L152 Typeclass instance L152

Choose a primitive $N$th root of unity $\zeta$. The kernel of the character modulo $N$ is exactly the subgroup fixing $\zeta$ because $\zeta$ generates all $N$th roots of unity. Fixing $\zeta$ is equivalent to fixing $\mathbb Q(\zeta)$ pointwise. By Galois correspondence, $\operatorname{cycloField}(N)=\mathbb Q(\zeta)$. This is generated by a primitive $N$th root of unity and is therefore the claimed cyclotomic extension. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=156#L152)

### L158 cycCharMod_surjective

The size of the image is the index of the kernel, identified by Galois correspondence with $[\operatorname{cycloField}(N):\mathbb Q]$. By L152 and `Rat.finrank`, that degree is $\varphi(N)$, the order of $(\mathbb Z/N)^\times$. The image is a subgroup of the finite target of the same order, so the character is surjective. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean&view=source&end=159#L158)
