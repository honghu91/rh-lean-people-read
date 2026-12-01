# Segre products, Veronese powers, and coordinates for projective embeddings

### L14 Typeclass instance L14

The witness for `HasProjEmbedding` specifies a line bundle which gives a projective embedding for the morphism. Its `IsProjEmbedding` data include properness of the morphism. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FTensorPowers.lean&view=source#L14)

### L16 LineBundle.IsProjEmbedding.ext

Check equality of the two morphisms on the pullback cover for $L$ along $a$. Equality of the pulled-back bundles puts the images of each test point under $a$ and $b$ in the same chart with equal transition coordinates. The two composites to $S$ agree, so separation of test points in each chart by the projective embedding gives equality of these images. By `hom_ext_of_cover` we obtain $a=b$. [Equality of morphisms from test points on a cover](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FPointFunctions.lean#l33-hom_ext_of_cover) · [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FTensorPowers.lean&view=source&end=18#L16)

### L23 LineBundle.IsProjEmbedding.comp

Pull back the linear system along the closed immersion $p$. The composite of a closed immersion with a proper morphism is proper. Two test points with equal coordinates in a pullback chart and the same base point have equal images under $p$ by the original embedding property. Cancel the monomorphism $p$ to obtain equality of the test points. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FTensorPowers.lean&view=source&end=25#L23)

### L29 LineBundle.IsProjEmbedding.mul

Pull back the linear system $N$ and multiply it by $L$. The composite morphism is proper. For two test points with the same product coordinates, fix the index for $L$ at the chosen chart index, whose transition value is $1$. Varying the index of $N$ recovers the $N$ coordinates of the images in $S$. Since the base points in $Y$ agree, the embedding property of $N$ gives equality of these images. Now fix the index of $N$ and recover the $L$ coordinates. The embedding property of $L$ over $S$ gives equality of the original test points. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FTensorPowers.lean&view=source&end=31#L29)

### L36 LineBundle.IsProjEmbedding.exists_isClosedImmersion

The lemma `exists_hom_projSpace` gives $j:X\to\mathbb P^\iota\times S$ over $S$ pulling the hyperplane bundle back to $L$. Since $X\to S$ is proper and the target is separated over $S$, the composite criterion makes $j$ proper. If composing with $j$ makes two morphisms equal, their maps to $S$ and pullbacks of $L$ agree. L16 gives equality of the original morphisms, so $j$ is a monomorphism. By `IsClosedImmersion.iff_isProper_and_mono`, $j$ is a closed immersion. [The projective-space morphism of a linear system](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean#l290-linebundleislinearsystemexists_hom_projspace) · [Equality criterion from the projective embedding](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FTensorPowers.lean#l16-linebundleisprojembeddingext) · [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FTensorPowers.lean&view=source&end=40#L36)

### L44 LineBundle.IsProjEmbedding.exists_affine_chart

By L36, embed $X$ as a closed subscheme of $\mathbb P^\iota\times\operatorname{Spec}R$. The inverse image $U_i$ of a standard affine chart is a closed subscheme of that chart, hence affine. Use the transition coordinates $g_{ij}$ at the canonical point with values in the coordinate ring of $U_i$ as the variable values, and the structure map on the coefficients, to define $\phi:R[X_j]\to\Gamma(U_i,\mathcal O)$. On constants it induces the structure morphism of the chart. Each ring-valued point of the chart factors through this canonical point via a ring map. Regularity of the transition functions then identifies the value of $\phi(P)$ at the point with evaluation of the polynomial at its coordinates.

For surjectivity, take the point of the target projective chart over the polynomial ring with coordinate $1$ at $i$ and coordinates $X_j$ elsewhere. Applying $\phi$ gives the same base point and coordinates as the image of the coordinate-ring-valued point of $U_i$ under the closed immersion. Separation by projective coordinates shows the two points agree. Restriction of sections from the target affine chart to $U_i$ is surjective. Lift a section on $U_i$ to that chart and evaluate it at the polynomial-ring-valued point to obtain a polynomial. Its image under $\phi$ is the value of the original section at the coordinate-ring-valued point of $U_i$, which equals the original section. [Realization as a closed immersion](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FTensorPowers.lean#l36-linebundleisprojembeddingexists_isclosedimmersion) · [Separation by projective coordinates](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean#l253-isprojembedding_projspace) · [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FTensorPowers.lean&view=source&end=60#L44)

### L66 LineBundle.pi

For each tuple of indices take the intersection of its charts. Between two such charts, multiply the factor transition functions over the chosen finite set $s$. Use the line bundle constructor `mk` with these data to form the tensor product, taking the full index set by default. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FTensorPowers.lean&view=source&end=67#L66)

### L71 LineBundle.pow

Take the L66 tensor product indexed by $\operatorname{Fin}(m)$ with every factor equal to $L$. The charts are indexed by tuples of length $m$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FTensorPowers.lean&view=source#L71)

### L76 LineBundle.picClass_pi

Induct on the finite set $s$. For the empty set all transition functions are $1$, giving the class of the trivial bundle by common refinement. On adding $a$, the charts from L66 refine the charts for the product of $N_a$ with the previous tensor product, and the transition functions agree on the refinement. By `picClass_eq_of_le` the Picard classes agree. The class of the binary product is the sum of the two classes, so induction completes the calculation. [Picard classes under refinement](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean#l95-linebundlepicclass_eq_of_le) · [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FTensorPowers.lean&view=source&end=78#L76)

### L80 LineBundle.IsLinearSystem.pi

The transition functions are regular and so are their finite products. Outside an intersection chart at least one factor vanishes, making the product zero. On the source intersection, the transition value into a target chart is a unit exactly when all factors are units, which means the point lies in every target factor chart. The coordinate ratio law in each factor multiplies to the ratio law for the product coordinates. These give the linear-system conditions. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FTensorPowers.lean&view=source&end=84#L80)

### L86 LineBundle.pull_pi

Pullback takes inverse images of the charts, and inverse images preserve intersections. Pullback of the transition functions preserves their finite products. Thus the pulled-back data agree in every field with the tensor product of the pullbacks. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FTensorPowers.lean&view=source#L86)

### L91 LineBundle.isProjEmbedding_pi

Use L80 and pullback of linear systems to construct the product linear system. Properness of $W$ over $S$ is given. Take two test points in the same product chart with equal coordinates and the same base point. Keep every chart index at its base value except the $l$th, so every other transition value is $1$. Equality of the product coordinates gives equality in each coordinate of the $l$th factor. By the embedding property of $N_l$, the two images in $Z_l$ agree. This holds for every $l$, so joint separation implies equality of the test points. [Pullback of linear systems](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean#l197-linebundleislinearsystempull) · [Product of linear systems](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FTensorPowers.lean#l80-linebundleislinearsystempi) · [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FTensorPowers.lean&view=source&end=96#L91)

### L98 LineBundle.picClass_pow

Expand $L^m$ as the tensor product of $m$ copies of $L$. By L76 its Picard class is the sum of the same class over $\operatorname{Fin}(m)$, which is $m[L]$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FTensorPowers.lean&view=source#L98)

### L100 LineBundle.IsProjEmbedding.pow

In L91, take all $m$ linear systems to be $L$ and all morphisms to be the identity of $X$. Properness follows from the embedding property of $L$. Since $m>0$, one of the identity maps is available, so the maps jointly separate morphisms. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FTensorPowers.lean&view=source&end=102#L100)
