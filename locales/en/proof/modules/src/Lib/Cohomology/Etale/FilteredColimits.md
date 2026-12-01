# Filtered colimits and continuity via Čech covers

### L21 IsFilteredColimit

A cocone over a filtered diagram of abelian groups satisfies two elementwise conditions here. An element from a stage that becomes zero at the vertex already becomes zero along an arrow to some stage. Every element at the vertex comes from a stage. [Lean source · definition](/?file=src%2FLib%2FCohomology%2FEtale%2FFilteredColimits.lean&view=source&end=22#L21)

### L26 cohFunctor

For the family of functors $\Phi$, send each object $t$ to $\operatorname{Ext}^n(\Phi(t),F)$. An arrow induces pullback in the first variable, reversing its direction. Identity is preserved, and pullback reverses composition by `H.map_comp`. This gives the contravariant functor. [Lean source · definition](/?file=src%2FLib%2FCohomology%2FEtale%2FFilteredColimits.lean&view=source&end=27#L26)

### L31 ContinuousUpTo

For a cone $c$ over a cofiltered diagram, apply the free abelian group functor and then cohomology to the stages and vertex. Contravariance gives a filtered cocone and hence a comparison from the colimit to the vertex cohomology in every degree. By `BijectiveUpTo`, in degree $n$ the comparison must be injective when $2n<r$ and surjective when $2n+1<r$. [Lean source · definition](/?file=src%2FLib%2FCohomology%2FEtale%2FFilteredColimits.lean&view=source&end=32#L31)

### L39 isFilteredColimit_iff_bijective

Let $\eta$ be the comparison from the colimit of the diagram to the given cocone vertex. Every element of a filtered colimit has a stage representative, so surjectivity of $\eta$ is exactly the second condition of L21. Injectivity of $\eta$ is equivalent to zero kernel. An element represented at stage $j$ is zero in the colimit exactly when it already becomes zero along a map out of $j$, by the elementwise equality criterion for filtered colimits. Thus the kernel is zero exactly when the first condition holds. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FFilteredColimits.lean&view=source&end=43#L39)

### L48 ContinuousUpTo.of_cech

Take a functor $N$ from the arrow category to abelian-group-valued functors. Form the filtered colimit of the stage cohomology groups of degree $n$. There is a natural comparison $\eta_N^n$ to cohomology of the cone vertex in that degree. Apply `cech_descent_step` to these comparisons. [Čech descent lemma](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean#l191-cech_descent_step)

Verify the stepwise four-lemma hypothesis using a short exact sequence in the first variable of Ext with fixed coefficients. Each side has a contravariant long exact sequence. On the stage side take the sequences pointwise and pass to the filtered colimit. Filtered colimits of abelian groups are exact, so the sequence stays exact, including the initial injection in degree zero. The comparison commutes with pullbacks by naturality of $\eta$ and with connecting maps by `pull_hom_contravariant`. This gives a map of long exact sequences. By `LongExactSeq.Hom.four_lemma`, level $r$ for the middle term and level $r-1$ for the kernel imply level $r$ for the quotient. [The contravariant long exact sequence](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean#l67-longexactseqcontravariant) · [Naturality of the connecting map](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean#l127-comparisonpull_hom_contravariant) · [The stepwise four lemma](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean#l105-longexactseqhomfour_lemma)

The covering source $E$ satisfies level $r$, and every Čech fiber power with at least one factor satisfies level $r-1$. The descent lemma gives level $r$ on the image of the cover. The cover hypotheses at every stage and at the vertex make cohomological pullback from the target to the image an isomorphism. Stage isomorphisms remain isomorphisms on filtered colimits. The natural comparison square therefore transfers level $r$ from the image to the target. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FEtale%2FFilteredColimits.lean&view=source&end=68#L48)
