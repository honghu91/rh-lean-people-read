# Functoriality and comparison maps for Ext

### L18 abbrev

An exact functor here is additive and preserves finite limits and finite colimits. In the abelian categories in question these conditions preserve short exact sequences. [Lean source · definition](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source#L18)

### L20 H.smul_eq_push

The coefficient action sends $r$ to a natural endomorphism of $F$. The scalar action on Ext is defined by pushforward along this endomorphism in the second variable. The equality follows from that definition. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source&end=22#L20)

### L27 Typeclass instance

Filtered colimits and exactness in the abelian-group-valued functor category are computed objectwise, so AB5 follows from AB5 for abelian groups. Free abelian groups on representables detect natural transformations by evaluation at each object, giving a family of generators for a separator. The implementation transfers the separator of the presheaf category along the equivalence induced by `opOpEquivalence`. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source&end=28#L27)

### L33 H.dimension_shift_induction

Induct on the degree. In degree zero each class comes from a morphism by `mk₀_bijective`, so the initial hypothesis applies. For $x\in\operatorname{Ext}^{n+1}(N,F)$, embed $F$ into an injective object $I$ and take the cokernel $Q$, giving $0\to F\to I\to Q\to0$. Injectivity of $I$ gives $\operatorname{Ext}^{n+1}(N,I)=0$. Exactness yields $y\in\operatorname{Ext}^n(N,Q)$ with connecting image $x$. The connecting map is Yoneda composition with the extension class of the short exact sequence. Induction gives $P(y)$, and the hypothesis that this property passes to connecting images gives $P(x)$. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source&end=36#L33)

### L43 mapExactFunctor_mapExactFunctor

Use dimension-shifting induction. In degree zero both sides apply the same composite functor to the original morphism. In the induction step exact functors preserve Yoneda composition and send a short exact sequence's extension class to the extension class of its image sequence. Applying two functors successively to the sequence gives its image under their composite. The two images of the lower-degree class agree by induction, so the two images of the higher-degree class agree. [Dimension-shifting induction for Ext classes](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean#l33-hdimension_shift_induction) · [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source&end=44#L43)

### L46 mapExactFunctor_naturality

In degree zero the equality is the naturality square for $\eta$. Use L33 to express the higher-degree class as Yoneda composition of a lower-degree class with the extension class of a short exact sequence. The components of $\eta$ on its three terms give a map of the two exact image sequences. By `extClass_naturality`, pullback of one extension class equals pushforward of the other. Combine this equality with lower-degree naturality and associativity of Yoneda composition. This gives naturality in the higher degree. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source&end=49#L46)

### L53 H.map_id

Pullback precomposes with the degree-zero Ext class of the source arrow. The class of the identity arrow is the unit for Yoneda composition, so its pullback fixes $x$. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source#L53)

### L55 H.map_comp

The degree-zero class of a composite is the Yoneda composite of the two degree-zero classes. Associativity identifies pulling back first along $\alpha$ and then along $\alpha'$ with pulling back once along $\alpha'\gg\alpha$. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source#L55)

### L57 H.push_comp

Pushforward postcomposes with the degree-zero class of the coefficient arrow. A composite coefficient arrow corresponds to composition of the two degree-zero classes. Associativity identifies successive pushforwards along $\beta$ and $\beta'$ with the pushforward along their composite. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source#L57)

### L60 H.mapHom

With coefficients and degree fixed, send a source arrow to the pullback it induces. Both the degree-zero inclusion `mk₀` and Yoneda composition are additive in that arrow. Thus this is an additive map from the category's Hom group to the group of additive homomorphisms. [Lean source · definition](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source#L60)

### L62 H.map_push

Pullback precomposes with the degree-zero class of $\alpha$, and pushforward postcomposes with the degree-zero class of $\beta$. Associativity of Yoneda composition allows these operations in either order. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source#L62)

### L66 H.mapₗ

Besides additivity of `H.map`, we need commutation with scalar multiplication by $R$. By L20 express scalar multiplication as pushforward on coefficients. Then L62 commutes this pushforward with pullback and proves linearity. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source&end=67#L66)

### L69 H.mapExactFunctor_restrictAlong_id

Restriction along the identity functor fixes objects and arrows. Apply L33. In degree zero use this directly on the underlying morphism. In the induction step the extension class of the same short exact sequence is preserved, as is Yoneda composition. Induction therefore shows that every Ext class is fixed. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source&end=70#L69)

### L74 IsCohomEquiv.of_isIso

If $\alpha$ is an isomorphism, pullback along $\alpha^{-1}$ is a two-sided inverse for pullback along $\alpha$. Apply L55 and L53 to the two compositions. Thus pullback is bijective in every degree. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source&end=75#L74)

### L77 Comparison.pull_push

Expand comparison as restriction, pushforward on coefficients, and pullback in the first variable. Restriction takes pushforward along $\gamma$ to pushforward along $\phi^*\gamma$. By the assumed coefficient square and L57, the resulting coefficient operations agree with first applying the coefficient map of $c$ and then pushing forward along $\gamma'$. Apply L62 to move this last pushforward past the pullback. The result is the right-hand side. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source&end=78#L77)

### L80 Comparison.id_pull

Use the identity comparison for $F$. The restriction fixes Ext classes by L69, and pushforward along the identity coefficient map also fixes them. Only pullback along $\alpha$ remains, so the maps agree in each degree. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source&end=81#L80)

### L85 Comparison.trans

Compose $\phi':C''\to C'$ before $\phi:C'\to C$. Restrict the coefficient arrow of the first comparison along $\phi'$ and follow it by the coefficient arrow of the second comparison. This gives the natural transformation from the restriction of $F$ to $C''$ into $F''$. [Lean source · definition](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source#L85)

### L89 IsCohomEquiv.comp_iff

In each degree use L55 to express pullback along $\alpha'\gg\alpha$ as pullback along $\alpha$ followed by pullback along $\alpha'$. The latter is bijective in every degree by hypothesis. Hence the composite is bijective exactly when the pullback along $\alpha$ is. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source&end=90#L89)

### L94 Comparison.pull_id_eq_push

Restriction is along the identity on the test category, so L69 removes it. The comparison arrow in the first variable is also the identity, so L53 removes its pullback. The comparison reduces to pushforward along $\beta$. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source&end=95#L94)

### L97 Comparison.pull_whiskerRight

Apply L46 to the natural transformation between restriction functors induced by $\eta:\phi\to\psi$. It identifies the use of $\eta$ for pushforward on the restricted coefficients with its use for pullback on the restricted first argument. Then apply pushforward along $\beta$ and pullback along $\alpha$. The composition and commutation rules L57, L55, and L62 give the asserted identity. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source&end=99#L97)

### L101 Comparison.map_pull_eq_pull_map

Expand the comparison on the left. The subsequent pullback along $a'$ combines with the first-variable pullback in the comparison to give pullback along $a'\gg a$. By the given square this composite is $b$ followed by $\phi^*\alpha$. Pullback along $\phi^*\alpha$ is restriction of the original pullback along $\alpha$ and commutes with pushforward on coefficients. Move it to the first step. The remaining operations form the comparison along $b$. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source&end=102#L101)

### L104 Comparison.pull_trans

For two successive comparisons, restrict the first comparison's three operations along the second test functor. Combine the restrictions by L43 and the coefficient pushforwards by L57, giving the coefficient arrow in L85. By L62 commute pullback and pushforward on the two sides, then combine the first-variable pullbacks by L55. The resulting first-variable arrow is $\alpha'$ followed by the restriction of the first arrow. This is exactly the composite comparison on the right. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source&end=105#L104)
