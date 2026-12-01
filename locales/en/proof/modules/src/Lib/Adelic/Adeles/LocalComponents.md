# Local components and support decomposition of the finite adelic unitary group

Let $E$ be a CM number field, $G_f$ the standard unitary group over its finite adeles, and $K_f$ its integral subgroup. Write $g_w$ for the component of $g$ at the finite place $w$ and $\bar w$ for the conjugate place. The unitary condition relates $g_w$ to $g_{\bar w}$ by inverse conjugate transpose. This allows decomposition by conjugate pairs of places and the prescription of one component at a split place by an arbitrary local general linear group element. [The finite adelic unitary group and its local components](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l147-gfatplace)

### L17 exists_congruenceGL_subset

Take a neighborhood of the identity in $\operatorname{GL}_n(\mathbb A_{E,f})$. The general congruence-topology lemma gives inclusion of the congruence subgroup in that neighborhood once the neighborhood of zero for the difference entries is sufficiently small. The sets $M\widehat{\mathcal O}_E$, with $M$ ranging over the nonzero integers, form a neighborhood basis at zero in the finite adeles. So one of these ideals can be used for the difference entries. [Lean source · Applying the congruence-topology lemma to integer multiples of the integral adeles](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=20#L14) · [The congruence-topology lemma for the general linear group](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l61-eventually_congruencegl_subset)

### L24 map_evalAt_cutGL

Let $e$ be the characteristic idempotent of $S$. The cut-off matrix is $eg+(1-e)I$. For $w\in S$, we have $e_w=1$ and the component is $g_w$. For $w\notin S$, we have $e_w=0$ and the component is $I$. [Lean source · Evaluating the idempotent restriction at each place](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=25#L24)

### L27 mem_intGL_Ô

A finite adelic matrix is invertible over the integral adeles exactly when every entry of the matrix and its inverse is in $\widehat{\mathcal O}_E$. This means that the two matrices are integral at every finite place. Taking a component commutes with taking the inverse, so the condition is precisely $g_w\in K_w$ for every $w$. [Lean source · Testing both the matrix and its inverse for integrality at each place](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=28#L27)

### L30 isOpen_Kw

The local ring of integers is open in the completion. Applying the general openness lemma for integral invertible matrices gives openness of $K_w=\operatorname{GL}_n(\mathcal O_w)$. [Lean source · Applying the integral-matrix lemma to the open local ring](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source#L30) · [General openness of the integral general linear group](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l45-isopen_intgl)

### L32 isCompact_Kw

The local ring of integers is compact. Record an element of $K_w$ as a pair of integral matrices $(g,g^{-1})$. The equations making the two matrices inverse to one another cut out a closed subset of the product of two compact spaces of integral matrices. The topology on the invertible group is the one induced by this pair, so the subgroup is compact. [Lean source · Applying the integral-matrix lemma to the compact local ring](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source#L32) · [General compactness of the integral general linear group](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l50-iscompact_intgl)

### L38 Set.conjClosure

The conjugation closure of $S$ is $S\cup\bar S$, where $\bar S=\{w:\bar w\in S\}$. Since conjugation is an involution, this union is stable under conjugation. [Lean source · Defining the union with the inverse image under conjugation](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=38#L37)

### L40 Set.Finite.cj

Conjugation is a bijection, so the conjugate of a finite set is finite. The union of the two sets gives a finite conjugation closure. [Lean source · Taking the union of a finite set and its conjugate](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source#L40)

### L44 Set.IsConjDisjoint

The condition $S\cap\bar S=\varnothing$ means that no place of $S$ is self-conjugate and at most one place in each conjugate pair belongs to the set. [Lean source · Defining disjointness from the conjugate set](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=44#L42)

### L46 Gf.continuous_atPlace

To take a local component, view the group element as a finite adelic matrix and evaluate its entries at $w$. The coordinate maps for both the matrix and its inverse are continuous, giving continuity of the component map on the invertible group. [Lean source · Expressing the component map as a composition of continuous maps](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=47#L46)

### L49 Gf.ext

If all local components of two elements agree, every adele coordinate of every matrix entry agrees. By extensionality for restricted products and matrices, the underlying invertible matrices agree, so the unitary elements agree. [Lean source · Reducing extensionality for the unitary group to the underlying invertible matrices](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source#L49)

### L51 Gf.atPlace_star

Suppose $w=\bar u$. The unitary equation gives $g=(g^{-1})^*$. At $w$, conjugation takes the inverse matrix at $u$ to $w$ via the local field isomorphism, and the transpose completes the adjoint operation. Thus

$$
g_w=\bigl(\operatorname{conj}_{u,w}(g_u^{-1})\bigr)^{\mathsf T}.
$$

[Lean source · Combining the unitary inverse identity with the local formula for conjugation](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=52#L51)

### L54 Gf.eventually_atPlace_mem_Kw

Every entry of $g$ and $g^{-1}$ is a finite adele, hence can be nonintegral only at finitely many places. Take the union of the exceptional sets for the finitely many entries of the two matrices. Outside it, both $g_w$ and $g_w^{-1}$ are integral, which means $g_w\in K_w$. [Lean source · Combining the exceptional sets for the entries of the matrix and its inverse](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=55#L54)

### L57 mem_Kf_iff

The subgroup $K_f$ consists of the finite adelic unitary elements whose underlying matrices belong to the integral general linear group. Apply L27 to the underlying matrix to obtain the criterion that every component belongs to its $K_w$. [Lean source · Restricting the componentwise integrality criterion to the unitary group](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source#L57)

### L61 Gf.atPlace_star_mem_iff

By L51 the conjugate component is obtained by local field conjugation, inversion, and transposition. All three preserve integral invertibility and are reversible. Therefore $g_{\bar w}\in K_{\bar w}$ if and only if $g_w\in K_w$. [Lean source · Checking integrality under conjugation, inversion, and transposition](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=62#L61)

### L64 Gf.mem_supportedOn

The support subgroup is the intersection of the kernels of the component maps at all $w\notin S\cup\bar S$. Membership is thus equivalent to the component being $I$ at each such place. [Lean source · Expanding the intersection of component kernels](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=65#L64)

### L67 Gf.mem_trivialOn

The subgroup trivial on $S$ is the intersection of the kernels of the component maps for $w\in S$. The membership criterion is therefore $g_w=I$ for every $w\in S$. [Lean source · Expanding triviality on the specified set](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source#L67)

### L69 Gf.atPlace_star_eq_one_iff

If one component is $I$, then L51 shows that the component at the conjugate place is also $I$. Interchanging the places and using the same formula gives the reverse implication. [Lean source · Applying the unitary equation in both directions at conjugate places](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=70#L69)

### L75 Gf.supportedOn_mono

If $S\subseteq T$, then $S\cup\bar S\subseteq T\cup\bar T$. An element trivial outside the smaller set is trivial outside the larger one. Hence the support subgroup grows with the set. [Lean source · Comparing the support conditions using set inclusion](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source#L75)

### L77 Gf.atPlace_eq_one_or

Assume $g$ is supported on $S\cup\bar S$ and $k$ is trivial on $S$. At a place $u$ outside the support set, $g_u=I$. If $u$ lies inside the set, L69 extends triviality of $k$ from $S$ to $\bar S$, so $k_u=I$ at $u$. [Lean source · Considering places inside and outside the conjugation closure](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=78#L77)

### L80 Gf.supportedOn_compl

The set $(S\cup\bar S)^c$ is stable under conjugation. Being supported on it is equivalent to being trivial on $S\cup\bar S$. By L69 this is equivalent to being trivial on $S$. [Lean source · Using the complement of the conjugation closure to compare the membership conditions](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source#L80)

### L82 Gf.commute_supportedOn_trivialOn

By L77 at each place at least one of $g_w,k_w$ is the identity, so the components commute. By L49, comparing components gives $gk=kg$. [Lean source · Deducing global commutation from local triviality of one factor](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=83#L82)

### L85 Gf.eq_of_supportedOn

If two elements supported on $S\cup\bar S$ agree on $S$, then by L51 they also agree on $\bar S$. Outside the support they both equal $I$. Hence by L49 the elements agree. [Lean source · Recovering the element from its support and the conjugation formula](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=86#L85)

### L88 Gf.mem_Kf_iff_of_supportedOn

Outside $S$, integral invertibility at the places of $\bar S$ follows from that at the conjugate places of $S$ by L61. The remaining components are identities. Hence for an element supported on $S\cup\bar S$, the criterion in L57 requires checking only the components at $S$. [Lean source · Reducing the integrality check to the chosen places](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=89#L88)

### L91 star_idem_conjClosure

Conjugation sends a characteristic idempotent to that of the conjugate set. Since $S\cup\bar S$ is stable under conjugation, its characteristic idempotent is self-adjoint. [Lean source · Using conjugation to exchange the two sets in the union](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=92#L91)

### L97 Gf.componentOn

For the characteristic idempotent $e$ of $S\cup\bar S$, define the map $g\mapsto eg+(1-e)I$. The identities $e^2=e=e^*$ make the mixed terms vanish, so the map preserves multiplication and the unitary condition. [Lean source · Cutting off a unitary element by a self-adjoint idempotent](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=98#L94)

### L100 Gf.atPlace_componentOn

Apply L24 to the operation in L97. At $w\in S\cup\bar S$, the component remains $g_w$. At the other places it is $I$. [Lean source · Evaluating the idempotent restriction at each place](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=101#L100)

### L103 Gf.componentOn_mem_supportedOn

By L100, every component outside $S\cup\bar S$ becomes $I$. Thus the cut-off element lies in the required support subgroup. [Lean source · Checking triviality outside the support set](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source#L103)

### L105 Gf.componentOn_mem_Kf

If $g\in K_f$, each component after restriction is its original integral invertible value or the integral invertible matrix $I$. Thus by L57 the result is in $K_f$. [Lean source · Checking the componentwise integrality of the restriction](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=106#L105)

### L108 Gf.exists_supportedOn_mul_trivialOn

Take $a=\operatorname{componentOn}(S,g)$ and $b=a^{-1}g$. The element $a$ is supported on $S\cup\bar S$ and satisfies $a_w=g_w$ on $S$, so $b_w=I$ there. By definition $g=ab$. If $g$ is integral, L105 gives integrality of $a$ and the subgroup property of $K_f$ gives integrality of $b$. [Lean source · Taking the supported part and then forming the complementary factor](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=110#L108)

### L114 Gf.mem_of_Kf_le_of_supportedOn_le

Suppose $H$ contains $K_f$ and the support subgroup for each single conjugate pair. By L54 an element $g$ can be nonintegral at only finitely many places. Induct on this set. In the absence of exceptional places, $g\in K_f$. Otherwise choose a nonintegral place $w$ and use L108 to write $g=ab$ with $a$ supported on $\{w,\bar w\}$, hence in $H$. The element $b$ is trivial on that pair and agrees with $g$ elsewhere, so it has fewer exceptional places. By induction $b\in H$, giving $g\in H$. [Lean source · Inducting on the finite set of nonintegral places](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=119#L112)

### L124 atPlace_atSplit_of_ne

The split embedding is the single-place insertion at $w$ multiplied by the inverse of its conjugate. For $u$ different from both $w,\bar w$, both factors at $u$ are $I$, so the result there is $I$. [Lean source · Evaluating both factors outside the conjugate pair](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=125#L124)

### L127 atSplit_mem_supportedOn

By L124 the split embedding is trivial outside $\{w,\bar w\}$. This is precisely membership in the support subgroup for one conjugate pair. [Lean source · Reading the component formula as a support condition](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source#L127)

### L131 range_atSplit

The image of the split embedding is contained in the support subgroup for $\{w,\bar w\}$. Conversely, for an element $g$ supported there, apply the embedding to $g_w$. The resulting element agrees with $g$ at $w$ and is supported on the same pair. It therefore agrees everywhere by L85. [Lean source · Constructing a preimage from the local component at $w$](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=132#L129)

### L134 atSplit_mem_Kf

The split embedding is supported on one conjugate pair, so L88 reduces the integrality check to the place $w$. The component there is the prescribed local element. Hence the image lies in $K_f$ exactly when the local element lies in $K_w$. [Lean source · Checking integrality at the specified component of the split embedding](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=135#L134)

### L137 continuous_atSplit

Inserting the variable local matrix at one place and the fixed matrix $I$ elsewhere is continuous in the restricted product. The same component formula for the inverse proves continuity into the invertible group. Composing with conjugation, inversion, and multiplication gives continuity of the split unitary embedding. [Lean source · Using single-place insertion for both the matrix and its inverse](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=139#L137)

### L143 atSplits

Let a finite set $S$ be disjoint from its conjugate. Use the split embedding at each $w\in S$ to make an element supported on its conjugate pair. The pairs for distinct factors are disjoint. By L82 the factors commute, so their product defines a homomorphism from the product of the local groups to $G_f$. [Lean source · Multiplying the commuting images of the single-place split embeddings](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=145#L141)

### L147 atPlace_atSplits

Take the component at a prescribed $w\in S$. The factor for $w$ contributes $g_w$. The conjugate pairs belonging to the other factors avoid $w$, so those factors give $I$ by L124. Thus the product has component $g_w$. [Lean source · Selecting the unique factor that contributes at the given place](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=149#L147)

### L151 atSplits_mem_supportedOn

Each factor is supported on $S\cup\bar S$, and that support condition defines a subgroup. Their finite product satisfies the same condition. [Lean source · Combining the supports of the factors in the product](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=152#L151)

### L154 atSplits_mem_Kf

By L151, to check integral invertibility of the whole element it suffices to test the places of $S$. By L147 these components are precisely the specified local elements. Therefore the whole element belongs to $K_f$ exactly when each local element belongs to its $K_w$. [Lean source · Applying the support-based integrality criterion to the prescribed components](/?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean&view=source&end=155#L154)
