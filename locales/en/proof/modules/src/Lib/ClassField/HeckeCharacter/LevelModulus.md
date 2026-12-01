# Tame moduli for Hecke characters and determinant polarization

### L24 exists_reductionK₀_eq

Let $K_0$ be the standard level. Use `reduction_surjective` entry by entry to lift $g$ to a matrix $M$ over the integral finite adeles. For each $w\mid\mathfrak m$, the residue of the component of $M$ at $w$ is the image of $g$ under `modulusResidue`. This image is invertible. By `isUnit_of_mapMatrix`, the local component is invertible over the local ring of integers. The places of the modulus are disjoint from their conjugates, so `atSplits` assembles these local matrices into a finite adelic unitary element. Its support is confined to those places and their conjugates, and `atSplits_mem_Kf` places it in $K_0$. At each $w\mid\mathfrak m$ its entries agree with those of $M$. By `reduction_congr`, each reduced entry is the original $g_{ij}$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source&end=32#L24)

### L36 liftMod

Choose a lift from `exists_reductionK₀_eq`. It belongs to the standard level and has the stated support and reduction by the properties of the chosen witness. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source#L36)

### L38 reductionK₀_liftMod

By definition, `liftMod` is the element chosen by `exists_reductionK₀_eq`. The required equality is its reduction property. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source&end=39#L38)

### L41 reductionK₀_surjective

For each target element $g$, take `liftMod g` as a preimage. Its reduction is $g$ by `reductionK₀_liftMod`. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source&end=42#L41)

### L46 Modulus.levelOfSubgroup

Take the inverse image of $H\subseteq\mathrm{GL}_n(\mathcal O_E/\mathfrak m)$ under reduction $K_0\to\mathrm{GL}_n(\mathcal O_E/\mathfrak m)$, then its image under the inclusion $K_0\hookrightarrow G_f$. Both operations preserve the subgroup structure. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source&end=47#L46)

### L49 Modulus.principalLevel_le_levelOfSubgroup

Take $k$ in the principal level of $a$. Since $a\in\mathfrak m$, its reduction is zero. By `map_eq_one_of_principalLevel`, $k$ reduces modulo $\mathfrak m$ to the identity matrix, which belongs to every subgroup $H$. Regard $k$ as an element of $K_0$ and apply the inclusion to obtain membership in the level defined by the subgroup. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source&end=51#L49)

### L53 Typeclass instance L53

The image under the inclusion of $K_0$ lies in $K_0$. The absolute norm $N\mathfrak m$ belongs to $\mathfrak m$ and is nonzero because the modulus is nonzero. By `principalLevel_le_levelOfSubgroup`, the subgroup contains the principal level of $N\mathfrak m$, which is open by `isOpen_principalLevel`. The subgroup is a union of open cosets of this principal level and is therefore open. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source&end=55#L53)

### L57 Modulus.stdLevelIndex_levelOfSubgroup

Using the injective inclusion of $K_0$, compute the relative index of this level in $K_0$ as the index of the inverse image of $H$ under reduction. By `reductionK₀_surjective` the reduction is surjective, so `index_comap_of_surjective` identifies this with the index of $H$ in the target group. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source&end=59#L57)

### L64 Modulus.mem_principalLevel_iff

For $k\in K_0$, the reduction is the identity matrix if and only if every entry of $k-1$ reduces to zero. By `reduction_eq_zero_iff` and $\mathfrak m=(a)$, this is equivalent to all those entries being divisible by $a$ in the integral finite adele ring, which is exactly the principal-level condition. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source&end=66#L64)

### L70 Modulus.charOfTamePart

On $\mathcal O_E/\mathfrak m$ take the function $x\mapsto\prod_{w\mid\mathfrak m}\psi_w(x\bmod w)$. Every reduction map and local character preserves multiplication and $1$, so the product does as well. If $x$ is a nonunit, choose a maximal ideal $M$ containing it. The inverse image of $M$ under the quotient map is a nonzero maximal ideal containing $\mathfrak m$, corresponding to some $w\mid\mathfrak m$. The residue of the element at that place is zero, so the corresponding character factor vanishes and the entire product is zero. This is the nonunit condition required by `MulChar.mk`. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source&end=74#L70)

### L78 IsTameFor

The modulus $\mathfrak m$ must have at least one prime divisor. There must be residue-field characters $\psi_w$ such that $\nu$ has weight $e$ and tame part $\psi$. The local character $\psi_w$ is nontrivial exactly when $w\mid\mathfrak m$. The character $\chi$ on the quotient ring is the product over those places defined by `Modulus.charOfTamePart`. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source&end=80#L78)

### L82 AutChar.HasWeight.apply_det_eq_charOfTamePart

By `HasWeight.apply_det_eq_prod`, the value on the finite determinant of a standard-level element $k$ is $\prod_{w\mid\mathfrak m}\psi_w(\det(k\bmod w))$. The product can be restricted to those places since the other $\psi_w$ are trivial and all residue determinants are units. Reduction commutes with determinants, so this is exactly the value of `charOfTamePart` on $\det(k\bmod\mathfrak m)$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source&end=86#L82)

### L88 IsTameFor.inv

Keep the modulus and take the new local family $(\psi_w^{-1})_w$. By `HasWeight.inv`, the inverse character has weight $-e$ and this tame part. Inversion preserves the set of places with nontrivial character. Expanding `charOfTamePart_apply`, the product of the inverses of the local values is the inverse of their product. Thus the new quotient-ring character is $\chi^{-1}$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source&end=90#L88)

### L92 IsTameFor.mul

By `HasWeight.mul`, the weight of $\nu\mu$ is $e+d$ and the tame part is pointwise $\psi_w\cdot 1=\psi_w$. The original modulus still has a prime divisor, its prime divisors are precisely the nontrivial places, and the product formula still gives $\chi$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source&end=94#L92)

### L96 IsTameFor.apply_det

Take the local family $\psi$ from `IsTameFor`. Its support condition gives $\psi_w=1$ for each $w\nmid\mathfrak m$. Apply `HasWeight.apply_det_eq_charOfTamePart` and replace `charOfTamePart` by the defining character $\chi$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source&end=99#L96)

### L106 pairedDetProd

Map the coefficients of each complex matrix $\eta_{\tau k}$ into $S$ via the algebra map, then multiply by $Y_\tau$ to obtain a square matrix. Take the determinants and multiply over the finite pairs $(\tau,k)$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source#L106)

### L111 fockPairing_polarisation

Let $Z_\tau$ be a generic square matrix and put $Q(Z)=q((Z_\tau^{\mathsf T}Y_\tau)_\tau)$, a polynomial with coefficients in $S$. By `algebraTensorAlgEquiv`, write $Q$ as a finite sum $\sum_l s_l P_l(Z)$ with $s_l\in S$ and $P_l$ complex polynomials. Set $Q_M(Z)=\sum_l M(s_l)P_l(Z)$. Complex linearity gives $Q_M(z)=M(q((z_\tau^{\mathsf T}Y_\tau)_\tau))$ for every complex matrix tuple $z$. The hypothesis gives $Q_M(u)=K(u)$ for every unitary tuple. By `PolyRep.zariski_dense_unitary`, the polynomials are equal.

Set $P(Z)=\prod_{\tau,k}\det(\eta_{\tau k}Z_{\tau,:,r})$, where $Z_{\tau,:,r}$ selects the columns numbered $r(j)$. Extension of coefficients in the Fock pairing and bilinearity give
$$
\langle K,P\rangle_{\mathbb C}
=M\bigl(\langle Q,P\rangle_S\bigr).
$$
By `fockPairing_linSubst`, a linear substitution in the first argument can be moved to the second argument by transposing the substitution matrix. In the second argument, this replaces $Z_{\tau,c,i}$ by $\sum_jY_{\tau,c,j}X_{\tau,i,j}$, where $X$ denotes the variables of $q$. Thus $Z_{\tau,:,r}$ is replaced by $Y_\tau X_{\tau,r,:}^{\mathsf T}$. Multiplicativity and transpose invariance of the determinant make each factor $\det(\eta_{\tau k}Y_\tau)\det(X_{\tau,r,:})$. Multiply over $(\tau,k)$ and take the product of the constant determinants outside the pairing using linearity in the second argument. This gives
$$
\langle K,P\rangle_{\mathbb C}
=M(\operatorname{pairedDetProd}(Y,\eta))\,
\Bigl\langle q,\prod_\tau\operatorname{letterMinor}(\tau,r,\mathrm{id})^{|\iota_\tau|}\Bigr\rangle_{\mathbb C}.
$$
This is the required identity. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source&end=130#L111)

### L134 prod_places_le_iff

Since $w$ is a prime ideal, a finite product of ideals is contained in $w$ exactly when at least one factor is contained in $w$. Each $(u(i))$ is maximal and $w$ is proper, so containment is equivalent to equality of the ideals, that is, to $u(i)=w$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source&end=135#L134)

### L139 LevelPlaces.levelModulus

Write $M,Q$ for the ideal products over the two families of primes. Take $M^cQ$ if $b$ is true and $M^c$ if $b$ is false. The primes are nonzero and finite products and powers of nonzero ideals are nonzero in the ring of integers. By `prod_places_le_iff` and the test for containment in a prime ideal, a prime containing the product belongs to the first family with $c>0$ or to the second family with $b$ true. When $c=0$ the first factor is the unit ideal, and when $b$ is false the second factor is the unit ideal. By `IsConjApart` the union of the two families contains no place together with its conjugate. The ideal therefore satisfies the modulus conditions. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source&end=142#L139)

### L144 places_levelModulus

By default $b$ is true, so the ideal is $M^cQ$. A prime place $w$ contains this product exactly when $w$ contains $M^c$ or $Q$. Since $c>0$, containment of $M^c$ is equivalent to containment of $M$. Apply `prod_places_le_iff` to $M,Q$ to obtain the asserted equivalence with membership in the union of the images of the two families. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source&end=146#L144)

### L150 levelResidueAt

By `places_levelModulus`, the place indexed by $i$ divides the modulus. Use this membership to define `modulusResidue`, the reduction map from $\mathcal O_E/(M^cQ)$ to the residue field at that place. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source&end=151#L150)

### L155 Modulus.matrix_ext_modulusResidue

Matrix equality is entrywise. Choose representatives $a,b$ in $\mathcal O_E$ for a pair of entries. Their classes modulo $\mathfrak m$ agree exactly when $a-b\in\mathfrak m$. Since $u$ is injective, the prime ideals are distinct. By the given product identity and `mem_prod_finPlace_iff`, the membership condition is equivalent to $a-b$ lying in each $(u(i))$. This is exactly equality of the two entries in every corresponding residue field. Applying the equivalence to every entry yields the result. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source&end=160#L155)
