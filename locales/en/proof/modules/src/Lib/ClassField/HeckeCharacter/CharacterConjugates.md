# Automorphic characters of the norm-one torus

Let $E$ be a CM field with CM type $(\Phi_v)_v$ and put $G=U(1)(\mathbb A)=\{u:u\bar u=1\}$. Write $R$ for the image of $U(1)(E)$ in $G$ and $K_\varnothing$ for the subgroup with integral finite part at every place. For a finite set $S$ of finite places, $K_S$ is the subgroup whose reduction at each place in $S$ is $1$. An automorphic character $\mu$ is a continuous homomorphism $G\to\mathrm U(1)$ that is trivial on $R$. To say that $\mu$ has archimedean weight $e=(e_v)_v$ and tame part $\psi=(\psi_w)_w$ means that $\psi$ has finite support and that for $u\in K_\varnothing$ we have

$$
\mu(u)=A_e(u)\prod_w\psi_w(u_w\bmod w),\qquad
A_e(u)=\prod_v u_v^{e_v}.
$$

Only the finitely many places in the support contribute to the tame product. [Finite part of a Hecke character (`HeckeChar.finPart`)](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterDefs.lean#l34-heckecharfinpart) · [The norm-one quotient (`divStar`)](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterDefs.lean#l43-divstar) · [Formula for the quotient (`coe_divStar`)](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterDefs.lean#l46-coe_divstar) · [Base change (`AutChar.baseChange`)](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterDefs.lean#l50-autcharbasechange) · [Automorphic characters (`AutChar`)](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterDefs.lean#l27-autchar) · [Evaluation on a uniformizer (`HeckeChar.atUnif`)](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterDefs.lean#l39-heckecharatunif) · [Weight and tame part (`AutChar.HasWeight`)](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterDefs.lean#l56-autcharhasweight) · [Proof · The tame level subgroup and finiteness of the class group](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterLevels.lean)

## Reduction, integral elements of norm one, and operations on weights

### L18 isUnit_reduceAt_unitary

For $u\in K_\varnothing$, its finite part and its conjugate are integral. Since $u\bar u=1$, the inverse of the finite part is integral, so each local coordinate is an integral unit. Reduction is a ring homomorphism, so $u_w\bmod w$ is a unit in the residue field. [Lean source · Reduction takes values in the residue-field unit group](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=19#L18)

### L21 norm_map_unitary

Under any complex embedding $\phi:E\hookrightarrow\mathbb C$, CM conjugation becomes complex conjugation. The equation $\gamma\bar\gamma=1$ therefore gives $|\phi(\gamma)|^2=1$, so $|\phi(\gamma)|=1$. [Lean source · Embed the norm-one element by a map preserving conjugation](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source#L21)

### L23 norm_unitary_fst

For $u\in G$, the equation $u\bar u=1$ at each infinite place reads $u_v\bar u_v=1$. Every infinite component thus has complex absolute value $1$. [Lean source · Take the equation at one infinite coordinate](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=24#L23)

### L28 pow_torsionOrder_eq_one

Let $\gamma\in\mathcal O_E$ satisfy $\gamma\bar\gamma=1$. Since $\bar\gamma$ is integral, $\gamma$ is an integral unit. Its absolute value under every complex embedding is $1$. By Kronecker's theorem, $\gamma$ belongs to the finite group of roots of unity $\mu(E)$. With $n=|\mu(E)|$, the order of this finite group gives $\gamma^n=1$. [Lean source · Use group membership and raise to the group order](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=30#L26)

### L32 finprod_tame_eq_prod_reduceU1

Assume $\psi_w=1$ for $w\notin S$ and $u\in K_\varnothing$. Each residue of a component is a unit. For $w\notin S$ the corresponding factor is $1$, so the finite-support product over all finite places equals $\prod_{w\in S}\psi_w(u_w\bmod w)$. [Lean source · Restrict the product to a finite set containing the support](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=34#L32)

### L42 exists_unitary_of_mem_rationalU1

For $u\in R$, take $y\in E$ whose diagonal adele is $u$. The diagonal embedding is injective and commutes with conjugation, so $u\bar u=1$ implies $y\bar y=1$. Thus $y$ is a norm-one element of the field. [Lean source · Pull the norm-one equation back through the diagonal embedding](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=44#L42)

### L48 AutChar.eq_of_mem_integralU1

Assume $f(u)=g(u)\prod_w\psi_w(u_w\bmod w)$ on $K_\varnothing$, with $\psi$ supported on $S$. On $K_S$ all residues at places in $S$ are $1$, and the characters outside $S$ are trivial. The product is $1$, so $f(u)=g(u)$. [Lean source · Eliminate all finite factors on the tame-level subgroup](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=50#L48)

### L52 AutChar.HasWeight.one

For the trivial automorphic character the infinite factor is $A_0(u)=1$, and the tame part is trivial everywhere with empty support. Its weight is $0$, and its tame part is $1$. [Lean source · The weight of the trivial character](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source#L52)

### L54 AutChar.HasWeight.mul

Let $\mu,\nu$ have weight data $(e,\psi)$ and $(e',\psi')$, respectively. The support of $\psi\psi'$ lies in the union of the two finite supports. For an element $u$ with integral finite part, multiply the two evaluations. Since $u_v\ne0$, we have $A_e(u)A_{e'}(u)=A_{e+e'}(u)$, and the finite factors multiply place by place. Thus $\mu\nu$ has weight data $(e+e',\psi\psi')$. [Lean source · Unite the supports and multiply the factors](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=56#L54)

### L58 AutChar.HasWeight.inv

If $\mu$ has weight data $(e,\psi)$, invert the evaluation at $u$ with integral finite part. The infinite factor becomes $A_{-e}(u)$, and the residue-field factors become $\psi_w^{-1}(u_w\bmod w)$. The support remains within the original finite set, so $\mu^{-1}$ has weight data $(-e,\psi^{-1})$. [Lean source · Invert the infinite and finite factors](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=59#L58)

### L61 AutChar.HasWeight.zpow

For $n\ge0$, start with the trivial character and apply the product formula repeatedly. This gives $\mu^n$ weight $ne$ and tame part $\psi^n$. If $n<0$, apply the same calculation to the $-n$th power of $\mu^{-1}$. The formula is the same. [Lean source · Induction for nonnegative and negative integers](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=62#L61)

## Extension and finiteness

### L67 AutChar.exists_hasWeight

Let $\chi:G\to\mathbb C$ be a multiplicative homomorphism, trivial on $R$, with the prescribed weight and tame evaluation on $K_\varnothing$ and $\psi$ supported on $S$. From $\chi(u)\chi(u^{-1})=1$, every value is nonzero. On $K_S$ all finite factors are $1$, so $\chi|_{K_S}=A_e|_{K_S}$. In particular, $\lvert\chi\rvert$ equals $1$ on $K_S$ and $1$ on $R$. [Lean source · Restrict to the infinite factor on the tame-level subgroup](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=71#L64)

Thus $\lvert\chi\rvert$ factors through $G/(R K_S)$. The quotient is finite, and the multiplicative group of positive reals has only the identity as a finite-order element. Hence $\lvert\chi\rvert\equiv1$. The subgroup $K_S$ is open, and $A_e$ is continuous there. It follows that $\chi$ is continuous at the identity and therefore everywhere. Restricting its codomain to the unit circle gives an automorphic character equal to $\chi$ pointwise and with the prescribed data. [Proof · Finiteness of the tame-level class group](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterLevels.lean#l52-finite_u1_classgroup) · [Lean source · A finite quotient gives unit modulus and an open subgroup gives continuity](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=74#L67)

### L82 AutChar.exists_hasWeight_of_prod_eq_one

Let $e$ be the weight and let the tame part $\psi$ be supported in $S$. On $K_\varnothing$ use the formula

$$
\theta(u)=A_e(u)\prod_{w\in S}\psi_w(u_w\bmod w)
$$

to define a homomorphism to $\mathbb C^\times$. The elements of $K_\varnothing\cap R$ come from integral norm-one elements of $E$. The hypothesis makes their $\theta$ values equal to $1$. Thus $\theta$ descends to the subgroup $K_\varnothing R/R$ of $G/R$. The multiplicative group of complex numbers is divisible, so this homomorphism extends to $G/R$. Pull it back to get $\chi$, trivial on $R$ and equal to $\theta$ on $K_\varnothing$. The preceding result gives unit modulus and continuity, producing the desired automorphic character. [Proof · Extend a homomorphism with divisible target](/proof/notes?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean#l128-exists_monoidhom_extend) · [Lean source · Extend from compatibility on integral norm-one elements](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=88#L76)

### L92 AutChar.tameChars

Take all pairs $(\mu,\psi)$ of weight $0$ and tame part supported on $S$. The trivial pair belongs to this set. The inverse and product formulas show that the componentwise quotient of two such pairs has weight $0$ and tame part $1$ outside $S$. These pairs therefore form a group. [Lean source · Construct the group using the identity and closure under division](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=93#L90)

### L97 AutChar.exists_mem_tameChars

Let $\chi$ be a complex multiplicative character of the finite quotient $G/(R K_S)$ and pull it back to a homomorphism on $G$. Its restriction to $K_\varnothing$ is trivial on $K_S$. The residue map

$$
r_S:K_\varnothing\longrightarrow\prod_{w\in S}\kappa(w)^\times
$$

has kernel $K_S$, so the restriction induces a homomorphism on $\operatorname{im}r_S$. Divisibility of $\mathbb C^\times$ allows extension to the full finite product. Restrict the extension to each factor to get the characters $\psi_w$. An element of the product factors into elements supported in single coordinates, so the extension evaluates as $\prod_{w\in S}\psi_w$. Set each $\psi_w$ outside $S$ to the trivial character. [Lean source · Descend to the image of reduction and extend to the product](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=102#L95)

On $K_\varnothing$, the pullback of $\chi$ equals that tame product. It is trivial on $R$. The unit-modulus and continuity result gives an automorphic character of weight $0$ with tame part supported in $S$. [Lean source · Install the extended tame part and weight zero](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=104#L101)

[Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=104#L97)

### L107 AutChar.finite_tameChars

For $(\mu,\psi)$ of weight zero, the automorphic character equals $1$ on $K_S$, so $\mu$ descends to a character of $G/(R K_S)$. Record that character and $\psi_w$ for each $w\in S$. The first determines every value of $\mu$. The local data and triviality outside $S$ determine all of $\psi$. Recording these data is therefore injective. A finite group has only finitely many complex multiplicative characters, since their values are roots of unity of order dividing the group order. The local residue-field unit groups are also finite and $S$ is finite. Thus the set of possible records is finite. [Lean source · Inject into the finite product of quotient characters and local characters](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=110#L106)

## Powers of finite components, local absolute values, and conjugation

### L115 AutChar.HasWeight.exists_pow_eq_prod

Let $\mu$ have archimedean weight $e$ and tame part $\psi$. Suppose the infinite component of $u\in G$ is $1$. Take a finite $S$ containing the support of $\psi$. Let $n=|G/(R K_S)|>0$. Then $u^n\in R K_S$. Write $u^n=a b$ with $a\in R$ and $b\in K_S$. Choose a norm-one element $\gamma$ of the field whose diagonal image is $a^{-1}$. Then $b=u^n\gamma$. The finite part of $b$ is an integral unit, with all multiplicative valuations equal to $1$. [Proof · Finiteness of the tame-level class group](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterLevels.lean#l52-finite_u1_classgroup) · [Lean source · Use the order of the quotient to factor the power](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=121#L115)

Since $\mu(a)=1$ and $b\in K_S$, we have $\mu(u)^n=\mu(b)=A_e(b)$. The condition on the infinite component of $u$ gives $b_v=\Phi_v(\gamma)$, so

$$
\mu(u)^n=\prod_v\Phi_v(\gamma)^{e_v}.
$$

[Lean source · Cancel the tame factors and substitute the infinite coordinates](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=121#L117)

### L127 AutChar.HasWeight.norm_padic_eq_prod

Let $\mu$ have archimedean weight $e$ and a tame part, and suppose that the infinite component of $u$ is $1$. Fix a field embedding $\iota:\mathbb C\hookrightarrow\mathbb C_p$. Write $\rho_v=\iota\circ\Phi_v$ and let $x_v$ be the component of the finite part of $u$ at the place induced by $\rho_v$, mapped by the extension of the embedding to that completion. Take $n$ and $\gamma$ from the preceding result. The finite part of $u^n\gamma$ is an integral unit everywhere, so its absolute value under the local extension is $1$. Thus

$$
|x_v|^n|\rho_v(\gamma)|=1.
$$

Apply $\iota$ and take absolute values in the power identity to obtain

$$
|\iota(\mu(u))|^n
=\prod_v|\rho_v(\gamma)|^{e_v}
=\left(\prod_v|x_v|^{-e_v}\right)^n .
$$

Both bases are positive and $n>0$. Taking $n$th roots gives the desired product over the places. [Definition of the extension of a local embedding to the finite adeles](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FUnramifiedCharacters.lean#l79-adeleextension) · [Lemma · The absolute value after extension and its relation to the valuation](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FUnramifiedCharacters.lean#l87-norm_adeleextension_eq_iff) · [Lean source · Take the $p$-adic absolute value of the power identity](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=133#L125)

### L140 AutChar.HasWeight.norm_map_eq_one

Suppose $\mu$ has the specified weight and tame part and the infinite component of $u$ is $1$. For a ring homomorphism $\sigma:\mathbb C\to\mathbb C$, apply $\sigma$ to both sides of the formula for $\mu(u)^n$. Since $\sigma\circ\Phi_v$ is still a complex embedding of $E$, the norm-one element $\gamma$ has absolute value $1$ under that embedding. Thus $|\sigma(\mu(u))|^n=1$, and $n>0$ gives $|\sigma(\mu(u))|=1$. [Lean source · Use the absolute value of a norm-one element under each complex embedding](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=143#L138)

### L148 AutChar.HasWeight.exists_conj

Let $\mu$ have archimedean weight $e$ and tame part $\psi$. Let $\sigma\in\operatorname{Aut}(\mathbb C)$ and a permutation $p$ of the places satisfy $\sigma\circ\Phi_v=\Phi_{p(v)}$. Set $e'=e\circ p^{-1}$ and $\psi'_w=\sigma\circ\psi_w$. Construct the homomorphism

$$
\chi(u)=A_{e'}(u)\,\sigma\!\left(\frac{\mu(u)}{A_e(u)}\right).
$$

At a norm-one field element $\gamma$, we have $\mu(\gamma)=1$. The equality $\sigma(A_e(\gamma))=\prod_v\Phi_{p(v)}(\gamma)^{e_v}=A_{e'}(\gamma)$ gives triviality of $\chi$ on $R$. [Lean source · Reindex the infinite factors and verify triviality on rational points](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=152#L145)

For $u\in K_\varnothing$, the quotient $\mu(u)/A_e(u)$ is the tame product. Applying $\sigma$ replaces each local character by $\psi'_w$. Thus $\chi$ has evaluation $A_{e'}(u)\prod_w\psi'_w(u_w\bmod w)$ on $K_\varnothing$. The preceding extension result gives a continuous unitary character $\nu=\chi$. If every infinite component of $u$ is $1$, both factors denoted by $A$ equal $1$, so $\nu(u)=\sigma(\mu(u))$. [Lean source · Use the tame evaluation to obtain the character and restrict to the finite components](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=154#L148)
