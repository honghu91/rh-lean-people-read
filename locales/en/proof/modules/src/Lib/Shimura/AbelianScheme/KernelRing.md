# Linearity, translations, and finite kernels of group schemes

### L17 abbrev

A commutative additive group object is an `AddGrpObj` whose addition satisfies `IsCommAddMonObj`. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source#L17)

### L25 ModuleObj

Put an $O$-module structure on the additive group $\operatorname{Hom}(T,A)$ for every test scheme $T$. Take any $a:T'\to T$ and require precomposition by $a$ to commute with scalar multiplication by $O$. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source&end=27#L25)

### L33 IsAbelianScheme

Require $A$ to be a commutative group object with smooth, proper structure morphism. Also require multiplication $[m]$ for each nonzero natural number $m$ to be surjective on the underlying schemes. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source&end=34#L33)

### L41 IsGroupBaseChange

Require $p:B\to A$ and the structure maps to form a pullback square along $b:S'\to S$. For each $S'$-scheme $U$, view the $U$-points of $B$ as morphisms over $S$ and compose with $p$. This assignment must be $R$-linear. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source&end=44#L41)

### L48 IsAdditive

Additivity of $f$ means it is a morphism of additive monoid objects and therefore preserves addition and the zero morphism. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source#L48)

### L51 abbrev

An isogeny is an additive homomorphism $f$ whose underlying scheme morphism is finite, flat and surjective. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source#L51)

### L55 IsLinear

Require $f$ to be additive. For each $c\in R$, multiplication by $c$ on $A$ followed by $f$ must agree with scalar multiplication of the morphism $f$ by $c$. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source#L55)

### L59 IsLinear.smul_comp

Precompose the scalar identity of L55 with $t$. By `ModuleObj.comp_smul`, precomposition commutes with the scalar actions on both sides, giving $f\circ(ct)=c(f\circ t)$. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source&end=60#L59)

### L67 isAdditive_of_universal

The given equality asserts preservation of addition on the two universal points of $A\times_S A$. The product universal property gives the same equality for any pair of points. Use the two zero points to get $f(0)=f(0)+f(0)$. Cancellation in the target group gives $f(0)=0$. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source&end=68#L67)

### L70 Typeclass instance L70

Give each group of points its standard $\mathbb Z$-module structure. Precomposition preserves addition and hence natural multiples, negation and integer multiples, giving the required compatibility. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source#L70)

### L72 Typeclass instance L72

On the two universal points of $A\times_S A$, use additivity of $f$ and distributivity of $c$ in the target module of points. This proves that $cf$ preserves their sum. By L67 it is additive. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source&end=73#L72)

### L75 pullbackAddObj

The pullback functor pulls back the group object. Its tensor comparison commutes with the symmetry by `LaxBraided.braided_assoc`. Thus the diagram for commutativity of addition is the pullback of the same diagram for $A$, which commutes. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source&end=76#L75)

### L78 Typeclass instance L78

By the base change adjunction, points of $b^*A$ over $S'$ correspond to the associated points of $A$ over $S$. Addition on the pullback is obtained by the functor and its product comparison, so this correspondence is additive. Transport the $R$-module structure back along the additive equivalence. Naturality of the adjunction in the test object then makes precomposition commute with scalars. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source&end=81#L78)

### L85 Typeclass instance L85

Apply the forgetful functor from the over category to the isomorphism. Its underlying scheme map is an isomorphism by `map_isIso`. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source#L85)

### L87 Typeclass instance L87

Suppose $X\to Y\to S$ is proper and $Y\to S$ is separated. The lemma `IsProper.of_comp` gives properness of $X\to Y$. Equivalently, the graph of $f$ is closed in $X\times_S Y$, which is proper over $Y$. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source#L87)

### L89 Typeclass instance L89

The second projection of the pullback is the base change of $f$ along $g$. Smoothness of the specified relative dimension is stable under this base change by `smoothOfRelativeDimension_isStableUnderBaseChange`. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source&end=91#L89)

### L94 specOver

Take the spectrum map $\operatorname{Spec}B\to\operatorname{Spec}R$ of the structure homomorphism $R\to B$ and use it as the structure map of the object. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source&end=95#L94)

### L98 translation

Add the identity point of $A$ to the constant point given by the map to the terminal object followed by section $z$. On any point $x$, this is $x+z$. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source#L98)

### L100 Typeclass instance L100

Translation by $-z$ is the inverse. The composites add $z$ and then $-z$, or add them in reverse order. In both cases the additive group identities recover the starting point. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source#L100)

### L105 Pic.atPoint

Pull the Picard class $c$ back along the underlying morphism of point $x$ to obtain a Picard class on its source scheme. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source#L105)

### L109 Pic.pairing

Take the classes from L105 at $x+y,x,y,0$ and combine with signs to get $(x+y)^*c-x^*c-y^*c+0^*c$. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source#L109)

### L113 Pic.ParallelogramLaw

For every test scheme $T$ and points $x,y$, require the classes of L105 to satisfy $(x+y)^*c+(x-y)^*c+2\cdot0^*c=2(x^*c+y^*c)$. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source&end=114#L113)

### L123 specOver.map

Take spectra of the $R$-algebra map $\phi:C\to D$ to obtain $\operatorname{Spec}D\to\operatorname{Spec}C$. Compatibility of $\phi$ with the two $R$-structure maps gives a commuting structure triangle on spectra, so this is a morphism over $\operatorname{Spec}R$. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source&end=124#L123)

### L126 specOver.map_comp

The spectrum functor takes $\psi\circ\phi$ to the composite of spectrum maps in reverse order. The underlying morphisms are equal by `Spec.map_comp`, so they agree in the over category by `OverMorphism.ext`. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source&end=127#L126)

### L129 specOver.map_id

By `Spec.map_id` the spectrum map of the identity algebra map is the identity. The underlying map determines a morphism of the over category, proving equality. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source#L129)

### L131 specOver.map_bijective

Identify the usual $R$-algebra homomorphisms with arrows in the category of commutative $R$-algebras, then reverse their direction in the opposite category. The equivalence of hom-sets from `algSpec.fullyFaithful` identifies them bijectively with the scheme morphisms over $\operatorname{Spec}R$. The forward map of the bijection is L123. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source&end=132#L131)

### L136 locallyOfFinitePresentation_left

Choose compatible affine opens in source and target of $f$. The structure hypotheses and commutativity over the base give finite type for the map from $R$ to the coordinate ring of the target open, and finite presentation for the composite to the coordinate ring of the source open. By `of_comp_finiteType` the map between these two coordinate rings is finitely presented. This verifies the local finite presentation of the underlying $f$ on the affine opens. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source&end=139#L136)

### L141 exists_isPullback_SpecMap

Pull back the affine morphism $f:X\to Y$ along $i:\operatorname{Spec}C\to Y$. The resulting map to $\operatorname{Spec}C$ is affine, so its affine base makes the pullback a spectrum $\operatorname{Spec}P$. Under this identification the projection to $\operatorname{Spec}C$ comes from a ring map $C\to P$ by `Spec.map_preimage`. Transport the pullback square along the isomorphism. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source&end=143#L141)

### L145 eq_zero_iff_factors_zero_section

If $f=0$, the definition expresses it as the structure map followed by the zero section. Conversely, suppose the underlying $f=\zeta_B\circ l$. Composing with the structure map of $B$ and using the section identity shows that $l$ is the structure map of $A$. Thus $f$ is the zero morphism. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source&end=146#L145)

### L150 Typeclass instance L150

The zero section is a section of the separated structure morphism. Their composite is the identity, which is a closed immersion. The cancellation property `of_postcomp` for closed immersions after a separated map proves that the section is a closed immersion. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source#L150)

### L155 exists_finite_kernel_ring

Pull back the finite map $f$ along the zero section. Since a finite map is affine, L141 identifies the pullback with $\operatorname{Spec}S$, whose map to $\operatorname{Spec}R$ gives the $R$-algebra structure. Finiteness survives base change and for this affine map means that $S$ is a finite $R$-module. If $f$ is flat, so is the base change, making $S$ flat over $R$ by `Flat.SpecMap_iff`. The other projection $\iota$ is the base change of the zero section and hence is a closed immersion by L150. The square gives $f\circ\iota=0$. If $f\circ y=0$, the pullback universal property applied to $y$ and its source structure map gives the required $z$. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean&view=source&end=160#L155)
