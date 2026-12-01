# Correspondence, embeddings, and restriction for abstract profinite Galois groups

### L13 The algebraic closure instance

The field $\Omega$ is algebraically closed. Since it is algebraic over $\mathbb Q$, it is algebraic over the characteristic-zero field $K$ by the tower property. Together with the given $K$-algebra structure this gives the algebraic closure instance. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source&end=14#L13)

### L17 Ω.fieldEmb

A number field is finite over $\mathbb Q$, so it embeds into the fixed algebraic closure $\Omega$ of $\mathbb Q$. Choose one such embedding. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source#L17)

### L25 Openness of an open subgroup

An open subgroup includes a proof that its underlying subgroup is open. Use this proof to supply the `Fact` instance. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source#L25)

### L27 The Krull topology and open stabilizers

The usual Galois group with the Krull topology is a compact, totally disconnected topological group. Every algebraic element has open stabilizer by `stabilizer_isOpen_of_isIntegral`. This gives `IsProGalois`. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source#L27)

### L29 Open subgroups are closed

Every coset of an open subgroup is open, and the complement of the subgroup is the union of the other cosets. Thus the subgroup is closed. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source#L29)

### L31 Compactness of closed subgroups

A closed subset of a compact space is compact. With its subspace topology, $H$ is therefore compact. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source#L31)

### L39 Galois action over the fixed field of a closed subgroup

The closed subgroup $H$ acts faithfully on $\Omega$ with fixed field $\Omega^H$ by definition. The extension $\Omega/\Omega^H$ is Galois, and the subspace topology of $H$ gives a compact, totally disconnected topological group. The stabilizer in $H$ of an element is the preimage of its original stabilizer under inclusion and is open. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source#L39)

### L43 isLocallyConstant_smul

The orbit map $g\mapsto gx$ is constant on the left cosets of the stabilizer. That subgroup is open, so the coset space is discrete and the orbit map is locally constant. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source&end=44#L43)

### L47 isClosed_setOf_smul

The preimage of any predicate under the locally constant orbit map from L43 is open. Apply this to the complement of $P$ to see that the preimage of $P$ is closed. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source&end=48#L47)

### L55 continuous_of_equivariant_emb

Let $j:\Omega\hookrightarrow\Omega'$ be a field embedding and $\varphi:\Gamma'\to\Gamma$ be compatible with the actions. Give $\Omega$ the discrete topology. Faithfulness embeds $\Gamma$ continuously and injectively into the function space $\Omega^\Omega$, with coordinates $g\mapsto gx$ continuous by L43. The source is compact and the target Hausdorff, so this is a closed embedding. It suffices to check continuity of each coordinate composed with $\varphi$. For fixed $x$, the map $g\mapsto g\,j(x)$ is locally constant. By $j(\varphi(g)x)=g\,j(x)$ and injectivity of $j$, the map $g\mapsto\varphi(g)x$ is constant on the same neighborhoods and hence continuous. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source&end=59#L55)

### L63 toAlgAut_surjective

The action gives a homomorphism $\Gamma\to\operatorname{Gal}(\Omega/K)$, continuous by L55. Its image is compact and therefore closed. It has the same fixed field $K$ as $\Gamma$. By the closed-subgroup Galois correspondence, the closed subgroup fixing exactly $K$ is the whole group, so the homomorphism is surjective. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source&end=65#L63)

### L67 DiscreteUnits.ofBase_bijective

The embedding $K\hookrightarrow\Omega$ is injective, hence so is the map on units. A unit of $\Omega^\times$ fixed by $\Gamma$ lies in the image of some $x\in K$ by the fixed field condition. Its image is nonzero, so $x\ne0$ and it comes from $K^\times$. This proves surjectivity. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source&end=69#L67)

### L73 exists_smul_emb_eq

View $\Omega'$ as an extension of $K$ via $j$. Since $j'$ agrees with $j$ on $K$, the map $j'$ is a $K$-embedding for this structure. Normality and `Normal.algHomEquivAut` give an automorphism $a$ of $\Omega/K$ with $j'=j\circ a$. By L63, an element of $\Gamma$ realizes $a$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source&end=77#L73)

### L82 exists_galois_restrict

For each $g\in\Gamma'$, the map $x\mapsto g\,j(x)$ is an embedding agreeing with $j$ on $K$. By L73 choose $\varphi(g)$ with $j(\varphi(g)x)=g\,j(x)$. Injectivity of $j$ and faithfulness of the $\Gamma$-action give uniqueness. Apply the equivariance identity twice to a product and use uniqueness to get $\varphi(gh)=\varphi(g)\varphi(h)$. L55 gives continuity. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source&end=86#L82)

### L94 isClosedEmbedding_galois_restrict

Compatibility and L55 give continuity of $\varphi$. Faithfulness of the $\Gamma'$-action gives injectivity of $\varphi$. The source is compact and the target Hausdorff, so this is a closed embedding. Every element in its image fixes $L$. Conversely, for $g\in\Gamma$ fixing $L$, the embedding $x\mapsto gx$ agrees with the identity on $L$. Apply L73 to the action of $\Gamma'$ to realize this embedding as the action of an element of $\Gamma'$. Faithfulness then puts $g$ in the image of $\varphi$, so the image is the subgroup fixing $L$ pointwise. The surjection from $\Gamma$ to the ordinary Galois group in L63 preserves the index when pulling back its pointwise stabilizer. The index there equals $[L:K]$, with the Lean convention that both natural-number values are zero in the infinite case. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source&end=101#L94)

### L105 isOpenEmbedding_galois_restrict

By L94 the image is closed of index $[L:K]$. Since the extension is finite, the index is finite and its complement is a finite union of closed cosets. Thus the image is open, giving an open embedding by L94. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source&end=107#L105)

### L109 fixedFieldOf_fixingSubgroup

By L63 the elements of $\Gamma$ fixing $L$ pointwise act as exactly the subgroup fixing $L$ pointwise in the usual Galois group. Their fixed fields coincide, and `fixedField_fixingSubgroup` identifies this fixed field with $L$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source&end=111#L109)

### L115 eq_fixingSubgroup_of_isProGalois

Use the subgroup inclusion $V\hookrightarrow\Gamma$ as the map $\varphi$ in L94. It has image $V$ and is compatible with the restricted action, so L94 gives both the fixing subgroup identity and the index identity. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source&end=117#L115)

### L121 fixingSubgroup_fixedFieldOf

By L39 the closed subgroup $H$ is the abstract Galois group for $\Omega/\Omega^H$. Apply L115 to this action to identify $H$ with the subgroup fixing $\Omega^H$ pointwise. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source&end=122#L121)

### L124 finrank_fixedFieldOf

Equip $H$ with the Galois structure from L39. The index identity of L115 gives $[\Omega^H:K]=[\Gamma:H]$ in the same natural-number convention as L94. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source&end=125#L124)

### L127 finiteDimensional_fixedFieldOf

Since $U$ is open, $\Gamma/U$ is finite and nonempty, so the index is positive. L124 gives a positive finite rank for the fixed field. Thus the extension is finite dimensional. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source&end=128#L127)

### L130 The fixed field of an open subgroup is a number field

The field $K$ is finite dimensional over $\mathbb Q$. By L127 the fixed field of $U$ is finite dimensional over $K$. By the tower formula it is finite dimensional over $\mathbb Q$ and is a number field. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean&view=source#L130)
