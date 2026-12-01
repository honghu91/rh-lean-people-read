# The local Artin map, norms, and tame inertia

### L21 isOpen_of_forall_pow_mem

Over the complete normed field $K_w$ of characteristic zero, $y\mapsto y^n$ has the nonzero strict derivative $n$ at $1$. The local inverse theorem `HasStrictDerivAt.map_nhds_eq` puts a neighborhood of $1$ in the range. Pull it back along $K_w^\times\to K_w$. Every point has an $n$th root, which is nonzero since its $n$th power is nonzero. The neighborhood is therefore contained in $T$, so `Subgroup.isOpen_of_mem_nhds` makes $T$ open. [Lean source](/?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean&view=source&end=24#L21)

### L28 continuous_hom_locField_units

By `continuous_iff_isOpen_ker`, for each continuous finite-order character $\chi$ it suffices to show that $\chi\circ f$ has open kernel. The induced character $\bar\chi$ on the target has open kernel because its values are discrete. Compactness of the target gives the kernel finite positive index $n$, so it contains every $n$th power. The map $f$ preserves powers. Hence the kernel of $\chi\circ f$ contains every $n$th power in the source. Apply `isOpen_of_forall_pow_mem`. [Lean source](/?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean&view=source&end=32#L28)

### L38 inertiaAbove

An element belongs to `inertiaAbove S` exactly when some $v\in S$ has a valuation ring $A$ of $\Omega$ above $v$ and the element lies in the inertia group of $A$. [Lean source](/?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean&view=source&end=39#L38)

### L50 IsPlaceOver.isLocalArtin_localArtin

Put $D=\operatorname{Dec}_\Gamma(A)$, $F_0=\Omega^D$, and $W=K_w$, and write $c_{F_0},c_W$ for `classOfInv`. By `classOfInv_bijective` and `exists_hom_abelianLift_eq`, the pairing $-c_W^{-1}((\chi,y)_W)$, additive in both $(\chi,y)$, is evaluation of $\chi$ at $f(y)\in D^{\mathrm{ab}}$ for a homomorphism. Thus $c_W(\chi(f(y)))=-(\chi,y)_W$.

For $x\in K^\times$, use $j$ to send the cyclic class over $F_0$ to the class over the completion. Equivariance and agreement of the embeddings on $K$ identify the images of the cocycle values with those of $(\chi,x)_W$. A uniformizer in $K$ of valuation $\exp(-1)$ at $w$ has normalized order $1$ in both $F_0$ and $W$, by `exists_uniformiser` and `IsPadicAt.isUniformiser_iff`, respectively. Both residue fields have size $w.q$. Hence `pairMapH2_classOfInv` sends $c_{F_0}(r)$ to $c_W(r)$. Write $-(\chi,x)_{F_0}$ as $c_{F_0}(r)$ and compare over $W$. Injectivity of $c_W$ gives $r=\chi(f(x))$, so $f$ satisfies the $F_0$ formula on $K^\times$.

This supplies a witness for the choice predicate defining `localArtin`, so the chosen homomorphism also satisfies the formula over $F_0$. Injectivity of $c_{F_0}$ and `abelianization_ext` make the chosen map agree with $f$ on $K^\times$. Both are continuous by `continuous_hom_locField_units`, and $K^\times$ is dense in $W^\times$. Hence the maps agree. This proves both the completion and the decomposition-field formulas. [Lean source](/?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean&view=source&end=68#L50)

### L76 IsPlaceOver.localArtin_adeleNorm

Put $u=w|_k$, $V=k_u$, and $W=K_w$, with the local embeddings forming a tower. The natural map $V\otimes_{\mathbb A_{k,f}}\mathbb A_{K,f}\to W$ evaluates at $w$ and takes $1\otimes\operatorname{singleAdele}_w(x)$ to $x$, so is surjective. Let $M$ be multiplication by the idèle with component $y$ at $w$ and one elsewhere. As $\mathbb A_{k,f}\to V$ is onto, any tensor is $1\otimes z$. If it lies in the evaluation kernel then $z_w=0$, so $M(1\otimes z)=1\otimes z$ since the other idèle components are $1$. The quotient identifies with $W$, on which $M$ is multiplication by $y$. By `det_eq_det_mul_det` and `det_baseChange`, $\operatorname{localNorm}(y)$ is the field norm $N_{W/V}(y)$. This quotient also shows that $W/V$ is finite.

Take the completion embedding $W\hookrightarrow\overline{\mathbb Q}_p$ and $i:\Omega\to\overline{\mathbb Q}_p$. Restrict the former to $V$ and replace the latter by $i\circ j$. By `v_locMap_le_one` the pulled-back integer ring is $\mathcal O_u$. The embeddings are compatible on $k$, and the pulled-back place $A'=j^{-1}(A)$ lies over $u$. Thus `nonempty_isCompletionEmb_of_isPadicAt` provides the completion data for $V$. The decomposition groups $D,D'$ act as the Galois groups over $W,V$ on $\overline{\mathbb Q}_p$. By `exists_galois_restrict` take a continuous map $\phi:D\to D'$ giving the same automorphism of $\overline{\mathbb Q}_p$. Its image $I$ is the pointwise fixing group of $W$ and is open. Injectivity of $i,j$, equivariance of the embeddings, and $j(\psi(g)x)=g\,j(x)$ show that $\psi(g)$ and $\phi(g)$ agree on $\Omega$, so they are equal.

Take a character $\chi$ of $D'$. By `exists_resH2_classOfInv_eq`, the cyclic class $(\chi|_I,y)$ on $I$ is the restriction of a class $c_V(r)$ over $V$. Put $d=[D':I]=ef$, using `IsLocalGalois.of_finite`. Apply `cyclicClass_corestrictH0` and `corestrictH0_ofBase_eq_norm` to obtain $(\chi,N_{W/V}y)=c_V(dr)$. Also `pairMapH2_classOfInv` sends $c_V(r)$ to $c_W(dr)$, since a base uniformizer has order $e$ in $W$ and the residue field size is raised to the power $f$. Pullback along $\phi$ is restriction to $I$ followed by $D\simeq I$, so $(\chi\circ\phi,y)=c_W(dr)$. The two Artin formulas and injectivity of $c_V,c_W$ give value $-dr$ for $\chi$ on both the symbol of $N_{W/V}y$ and the class of $\phi(g)$. Continuous characters separate points of the topological abelianization, so the symbols agree.

Finally, if $\ker\chi=I$ and $\chi$ kills the symbol of $x$, the Artin formula over $V$ gives $(\chi,x)=0$. Since $W$ is the fixed field of $I$, `cyclicClass_eq_zero_iff_norm` gives $x=N_{W/V}y$. By the first norm identity this is a preimage under the local norm. [Lean source](/?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean&view=source&end=120#L76)

### L124 IsPlaceOver.denseRange_localArtin

Choose a completion embedding inducing $A$. By `mem_of_forall_abelianLift`, it suffices to show that any continuous character $\chi$ trivial on the closure of the image is trivial. For every $y\in K_w^\times$ it vanishes on $\operatorname{Art}(y)$. By `isLocalArtin_localArtin`, $(\chi,y)=0$. Then `char_eq_zero_of_cyclicClass_eq_zero` gives $\chi=0$, proving density in the topological abelianization. [Lean source](/?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean&view=source&end=128#L124)

### L132 IsPlaceOver.exists_frob_inv_eq_localArtin

In the completion embedding, `IsPadicAt.isUniformiser_iff` turns $v(x)=\exp(-1)$ into the uniformizer condition. By `IsLocalArtin.exists_frob_of_isUniformiser` the symbol of $x$ is the inverse of an arithmetic Frobenius $s$. Pull back the Frobenius property along the equivariant embedding using `IsFrob.map`. The pullback of valuation rings and `IsPadicAt.residueCard_eq` make $s$ a $w.q$-Frobenius at $A$. [Lean source](/?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean&view=source&end=135#L132)

### L139 IsPlaceOver.exists_inertia_eq_localArtin

Let $\pi$ be a uniformizer in the completion. Since $v(x)=1$, the element $x\pi$ is also a uniformizer. By `exists_frob_inv_eq_localArtin` the symbols of $\pi,x\pi$ are $[\phi^{-1}],[\psi^{-1}]$, with $\phi,\psi$ both $w.q$-Frobenius elements. Multiplicativity gives symbol $[\psi^{-1}\phi]$ for $x$. Their residue actions agree, so this representative acts trivially on the residue field and belongs to inertia. [Lean source](/?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean&view=source&end=142#L139)

### L146 IsPlaceOver.exists_localArtin_eq

Choose $\pi$ with symbol $[\phi^{-1}]$ for a $w.q$-Frobenius $\phi$. Set $s=g\phi^n$. Both $g^{-1}$ and $\phi^n$ act on the residue field by raising to the $w.q^n$th power, so $s$ lies in inertia. Let $H$ be the Artin image of the integral local units. Every such unit is the local component of an everywhere integral unit idèle. Conversely the component at $w$ of such an idèle is an integral unit. By `isCompact_idelesUnitOff_empty` and continuity of the component and Artin maps, $H$ is compact and closed.

Let $\chi$ be a continuous character trivial on $H$. Use `existsUnique_unramified_char` to obtain $\psi$ trivial on inertia and agreeing with $\chi$ at $\phi$. The characters agree on the symbol of $\pi$. Both are trivial on integral-unit symbols, using `exists_inertia_eq_localArtin` for $\psi$. Every element of $K_w^\times$ is an integral unit times an integer power of $\pi$, so the characters agree on the Artin image. They agree everywhere by `denseRange_localArtin` and continuity. Thus $\chi([s])=\psi([s])=0$. The character criterion for a closed subgroup gives $[s]\in H$. Choose an integral unit $a$ with symbol $[s]$. Then $a\pi^n$ has valuation $\exp(-n)$ and symbol $[s][\phi]^{-n}=[g]$. [Lean source](/?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean&view=source&end=159#L146)

### L163 IsPlaceOver.artinAt_eq_of_localArtin_eq

By `IsPlaceOver.exists_smul` choose $t\in\Gamma$ carrying $A$ to the chosen place $A_w$ over $w$. By `smul_eq_comap`, $A_w$ is the pullback of $A$ along $t^{-1}$. Apply `localArtin_adeleNorm` with $k=K$, $j=t^{-1}$, and $\psi(g)=tgt^{-1}$. Equivariance follows from group multiplication. The local norm to the same field is the identity by the local component of `adeleNorm_finAdeleIncl` in degree $1$. Thus the symbol of $x$ at $A_w$ is $[tgt^{-1}]$. Conjugates have the same image in the topological abelianization of $\Gamma$, giving $\operatorname{artinAt}(w,x)=[g]$. [Lean source](/?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean&view=source&end=170#L163)

### L172 IsPlaceOver.abelianLift_artinAt

Choose a representative $g$ in the decomposition group of the local symbol. By `artinAt_eq_of_localArtin_eq`, $\operatorname{artinAt}(w,x)$ also is represented by $g$ in the abelianization of $\Gamma$. Both values are $\chi(g)$ in multiplicative notation. [Lean source](/?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean&view=source&end=174#L172)

### L176 IsPlaceOver.abelianLift_artinAt_principal

By `abelianLift_artinAt` compute the character value on the left in the decomposition group of $A$. Choose an `IsCompletionEmb` and apply the decomposition-field formula in `isLocalArtin_localArtin` to $x\in K^\times$. Its principal idèle has component the image of $x$ at $w$. A cyclic class uses the character and a coefficient cocycle. Restriction to the decomposition group uses the restricted character and the same $x$, so the formula gives the negative of the restricted class. [Lean source](/?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean&view=source&end=180#L176)

### L182 IsPlaceOver.abelianLift_artinAt_eq_one_iff

By `IsClassOfInv`, applying `classOfInv` to the additive character value gives zero exactly when the original multiplicative value is $1$. By `abelianLift_artinAt_principal`, that resulting class is the negative of the restriction, and vanishes exactly when the restriction vanishes. [Lean source](/?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean&view=source&end=185#L182)

### L192 IsPlaceOver.localArtin_tame_symbol

Take $i:K_w\to\overline{\mathbb Q}_p$ and $j:\Omega\to\overline{\mathbb Q}_p$ and write $B$ for the target valuation. Take the images of $\pi,u,y$ in the target. Compatibility on $K$ and `IsPadicAt.isUniformiser_iff` show the image of $\pi$ in $K_w$ remains a uniformizer. Put $q=w.q$ and $n=q-1$. By the residue field size and `valuation_residueCard_lt_one`, $B(q)<1$, so $B(n)=1$. Since $q>1$, we have $n>0$. The identity $j(y)^n=i(\pi)$ gives $j(y)\ne0$.

By `IsLocalArtin.exists_frob_of_isUniformiser` take a $q$-Frobenius $\phi$ such that $\pi$ has symbol $[\phi^{-1}]$. The cyclotomic character modulo $n$ is $1$ on inertia because $n$ is a valuation-ring unit, and is $1$ on $\phi$ because $q\equiv1\bmod n$. By `frobenius_spec`, products of powers of Frobenius with elements of inertia are dense. The kernel of the character is open and closed, so the character is trivial everywhere. Then `exists_kummer_cocycle` gives a Kummer character $f_z$ for every $z\in K_w^\times$, with value at $g$ corresponding to $g(r_z)/r_z$ for $r_z^n=i(z)$. Choosing another root gives the same ratio since the group fixes the relevant roots of unity.

Write $\chi_z$ for the character obtained from $f_z$ by $\mathbb Z/n\hookrightarrow\mathbb Q/\mathbb Z$. The Kummer formula `kummer_cup_eq_neg_cyclicClass` gives $f_u\cup f_\pi=-(\chi_\pi,u)$ and $f_\pi\cup f_u=-(\chi_u,\pi)$, pairing by multiplication in $\mathbb Z/n$ followed by the root-of-unity map. Symmetry and `cupProduct_flip` make the two cup products negatives of each other. Substitute the Artin invariant formula with $\operatorname{Art}(u)=[s]$ and $\operatorname{Art}(\pi)=[\phi^{-1}]$. Injectivity of `classOfInv` and $\mathbb Z/n\hookrightarrow\mathbb Q/\mathbb Z$ gives $f_\pi(s)=f_u(\phi)$. Hence $s(j(y))/j(y)=\phi(r_u)/r_u$. [Sign in the Kummer cup-product formula for cyclic classes](/proof/notes?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean#l113-kummer_cup_eq_neg_cyclicclass)

Since $B(i(u))=1$ and $n>0$, the valuation of $r_u$ is $1$. The Frobenius condition gives valuation less than $1$ for $\phi(r_u)-r_u^q$. Divide by $r_u$ and use $r_u^{q-1}=i(u)$ to get $s(j(y))/j(y)\equiv i(u)$ modulo the target maximal ideal. Elements of valuation less than $1$ form an additive subgroup. Subtract the common element $i(x)=j(x)$, so the two differences belong to the subgroup together. The valuation pulled back by $i$ is equivalent to that on $K_w$ and the pullback by $j$ gives $A$. Equivariance of $j$ then gives the equivalence. [Lean source](/?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean&view=source&end=220#L192)

### L234 IsPlaceOver.exists_tameGenerator

Fix a uniformizer $\pi$ in $K$. For each $n$ with $A(n)=1$, choose $y_n$ with $y_n^n=\pi$. Then $n$ is positive and $y_n\ne0$. Let $C_n$ consist of the elements $g$ for which $g(y_n)/y_n$ is a primitive $n$th root of unity. The value of $g$ acting on $y_n$ is continuous for the discrete topology. By `isClosed_setOf_smul`, $C_n$ is closed. The inertia group is closed and compact.

For any finite family of exponents take their product $N$, so $A(N)=1$. Choose a primitive $N$th root $\zeta$. Both $\zeta y_N$ and $y_N$ are $N$th roots of $\pi$. By `exists_inertia_smul_eq_of_pow_eq` choose $s$ in inertia with $s(y_N)=\zeta y_N$. For $n$ in the family write $N=kn$, so $y_N^k$ and $y_n$ are both $n$th roots of $\pi$. By `smul_root_eq_ratio_mul` inertia gives the same ratio on both, hence $s(y_n)/y_n=\zeta^k$ has order $n$. Thus $s$ lies in every $C_n$ of the family. Compactness and the finite intersection property give a common inertia element $\gamma$ for all exponents. With the chosen $\pi,y_n$ this proves the assertion. [Lean source](/?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean&view=source&end=245#L234)

### L249 IsPlaceOver.tameGenerator

Choose the inertia element supplied by `exists_tameGenerator`. Its witness gives the primitive-root condition for every positive integer exponent that is a unit at $A$. [Lean source](/?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean&view=source#L249)

### L254 IsPlaceOver.tame_inertia

For an exponent invertible at the place, the chosen tame generator supplies $\pi,y$ with $y^n=\pi$ and primitive $n$th-root ratio on $y$. By `decompGroup_spec`, $\pi$ is still a uniformizer in the decomposition field. Restrict $f$ to inertia inside the decomposition group. Triviality near $1$ pulls back along the inclusion, so its kernel is open, and $f^n=1$ still holds there. Apply `IsLocalGalois.tame_inertia` over the decomposition field. The primitive-root property makes each $f(s)$ a natural power of the chosen generator's image. If $\phi$ is a $q$-Frobenius it lies in the decomposition group, and the conjugation formula gives $f(\phi s\phi^{-1})=f(s)^q$. [Lean source](/?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean&view=source&end=261#L254)

### L265 IsPlaceOver.exists_localArtin_eq_tameGenerator

Write $\gamma$ for the tame generator and $q=w.q$. Since $\gamma^{-1}$ is inertial, its residue action is the identity. Apply the $n=0$ case of `exists_localArtin_eq` to get $u$ of valuation $1$ and symbol $[\gamma]$. The valuation condition puts it in $\mathcal O_w^\times$. The inequality $A(q)<1$ implies $A(q-1)=1$. Use the tame-generator property to take a uniformizer $\pi$ and a root $y^{q-1}=\pi$ with $\zeta=\gamma(y)/y$ a root of unity of order $q-1$.

Let $r$ be the residue of $u$ and $d$ its order. Then $u^d$ is congruent to $1$ at $w$ and has symbol $[\gamma^d]$. By `localArtin_tame_symbol` and `inertia_pow_smul_div`, $\zeta^d=\gamma^d(y)/y\equiv1$ modulo the maximal ideal of $A$. Since $q-1$ is a unit at $A$, `eq_of_val_sub_lt_one` makes congruent roots of unity of order dividing $q-1$ equal. Thus $\zeta^d=1$ and primitivity gives $q-1\mid d$. The multiplicative residue group has size $q-1$, and the subgroup generated by $r$ has size $d$, so $r$ generates the whole group. [Lean source](/?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean&view=source&end=276#L265)
