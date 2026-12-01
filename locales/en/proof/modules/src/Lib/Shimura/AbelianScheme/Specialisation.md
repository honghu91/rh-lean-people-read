# Points over algebraically closed fields and fibers of group schemes

### L16 exists_point_mem

Since $X$ is locally of finite type over the algebraically closed field $k$, its underlying space is Jacobson. A nonempty locally closed subset therefore contains a closed point. Its residue field is finite over $k$. Since $k$ is algebraically closed, the residue field equals $k$. Use `pointOfClosedPoint_comp` to regard this point as a section over $\operatorname{Spec}k$, with image in the given subset. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FSpecialisation.lean&view=source&end=18#L16)

### L22 exists_point_over

Pull back $f$ along the given $k$-point $t$. The lemma `range_snd` gives that the fiber is nonempty because the closed-point image of $t$ belongs to the image of $f$. The fiber is locally of finite type over $k$, so L16 supplies a $k$-point in it. Composing with the first projection gives a point in $X$. Commutativity of the pullback square gives $y\gg f=t$. [A rational point in a nonempty locally closed subset](/proof/notes?file=src%2FLib%2FShimura%2FAbelianScheme%2FSpecialisation.lean#l16-exists_point_mem) · [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FSpecialisation.lean&view=source&end=25#L22)

### L29 IsDenseFamily.of_fibres

The smooth morphism $f$ is open, so the preimage of the dense set of images of the $\eta_i$ is dense in $A$. Take $x$ in this preimage so that $f(x)$ is the image of some $\eta_i$. For any open neighborhood $U$ of $x$, the image of $\eta_i$ belongs to the image of $U\to S$. By L22 take a complex point in $U$ over $\eta_i$. Seen as a point of $A$, it equals some $\xi_z$ by hypothesis. Each such $x$ therefore lies in the closure of the images of the $\xi_z$, proving density. [Lifting a point of the base to a point in its fiber](/proof/notes?file=src%2FLib%2FShimura%2FAbelianScheme%2FSpecialisation.lean#l22-exists_point_over) · [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FSpecialisation.lean&view=source&end=33#L29)

### L38 AddObj.of_chart

Let $P$ be a morphism property induced by a ring homomorphism property. By L16, the image of the nonempty open subscheme of the commutative group scheme contains a $k$-point $y$. For every $k$-point $z$ of $X$, translate the open chart by $z$. If their union had a nonempty complement, that complement would be closed and would contain a $k$-point $x$ by L16. But translation by $x-y$ sends $y$ to $x$, a contradiction. The translated charts cover $X$. Each translation is an isomorphism over $k$, so each translated chart still has property $P$ over the base. Apply `IsZariskiLocalAtSource.of_openCover` to obtain $P(s)$. [Finding rational points in closed subsets over an algebraically closed field](/proof/notes?file=src%2FLib%2FShimura%2FAbelianScheme%2FSpecialisation.lean#l16-exists_point_mem) · [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FSpecialisation.lean&view=source&end=44#L38)

### L49 AddObj.smoothOfRelativeDimension_of_fibres

Near an arbitrary point of $A$, take an affine chart from `Smooth.exists_isStandardSmooth` and let $n$ be the relative dimension of its standard smooth presentation. Density of the $y_i$ gives one $y_i$ in the source chart. After base change to $\eta_i$, the chart is a nonempty open subscheme of the complex fiber, with $y_i$ witnessing nonemptiness. The original affine chart has relative dimension $n$ over the affine open in the base, and the open immersion of that affine open into $S$ has relative dimension zero. Smoothness of relative dimension $n$ is preserved by this composition and by base change, so the open chart of the fiber has relative dimension $n$. The fiber inherits its group structure by base change, so L38 extends the property to the whole fiber. The hypothesis on the fiber gives $n=g$. Thus the original standard smooth chart near each point has relative dimension $g$. [Extending a property of an open chart by translation](/proof/notes?file=src%2FLib%2FShimura%2FAbelianScheme%2FSpecialisation.lean#l38-addobjof_chart) · [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FSpecialisation.lean&view=source&end=59#L49)

### L65 AllSpecializeTo

For each point $s$ of the underlying space of $S$, require an algebraically closed field $k$ and a $k$-point $t$ such that $s$ specializes to the image of the closed point under $t$ and $t$ satisfies $Q$. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FSpecialisation.lean&view=source&end=66#L65)

### L68 Typeclass instance L68

The natural morphism from the spectrum of a stalk to the scheme factors through an affine open containing the given point. The morphism to the affine open is induced by localization of its coordinate ring at the point, so it is flat. Inclusion of the affine open is an open immersion and is also flat. Flatness is preserved by composition, giving the requested instance. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FSpecialisation.lean&view=source&end=69#L68)

### L71 stalkMap_injective_of_flat

At $y$, the stalk map of a flat morphism is a flat local ring homomorphism. By `of_flat_of_isLocalHom` it is faithfully flat. A faithfully flat ring homomorphism is injective, which gives the conclusion. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FSpecialisation.lean&view=source&end=72#L71)
