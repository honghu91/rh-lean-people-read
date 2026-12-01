# Composition of splittings, zero terms, and hyperbolic decomposition

### L25 Space.ratMap_mul_toAdele

The adelic coordinates of the rational matrix $i$ are $X_V^{-1}iX_{V_0}$. Multiplication by $X_{V_0}^{-1}k$ cancels the intermediate frame and gives $X_V^{-1}(ik)$, with the rational matrices embedded entrywise in the adeles. [Lean source · Canceling the intermediate frame](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdaptedSplitting.lean&view=source&end=26#L25)

### L28 Space.ratMap_mul_ratMap

On multiplying the adelic matrices for two rational linear maps, the intermediate frame cancels its inverse. Thus composing in rational coordinates and then changing frames gives the same matrix as changing frames first and then composing. [Lean source · Adelization of the composite](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdaptedSplitting.lean&view=source#L28)

### L30 Space.map_mulVec_mem_ratVectors

Embed the rational vector $v$ entrywise in the adeles. For a rational matrix $c$, the embedding preserves the additions and multiplications of the matrix action, so the adelic matrix associated to $c$ sends this vector to the adelic image of $cv$. [Lean source · Compatibility of the embedding with matrix multiplication](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdaptedSplitting.lean&view=source&end=31#L30)

### L38 Space.Splitting.comp_kAdelic

The rational $k$ frame of the composite consists of the columns of the first $k$ followed by the columns of $k'$ mapped into the ambient space by the complement embedding $i$. Changing each block to standard adelic coordinates gives the concatenation of $k_{\mathbb A}$ and $i_{\mathbb A}k'_{\mathbb A}$. [Lean source · Change of coordinates for the two blocks](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdaptedSplitting.lean&view=source&end=39#L37)

### L44 Space.Splitting.zeroTerm_comp

At fixed coordinates in the final complement, the zero term of the composite averages over the additive quotient in the directions $k_{\mathbb A}b+i_{\mathbb A}k'_{\mathbb A}b'$. The rational period lattice is the product of the two rational lattices in these coordinates. The quotient is a product with product Haar probability measure, so one can average first in $b$ and then in $b'$. Hence $Z_{D\circ D'}=Z_{D'}Z_D$. [Iterated averaging on a product of quotients](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPeriodicMean.lean#l60-quotmean_quotmean) · [Lean source · Expressing the composite zero term in quotient coordinates](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdaptedSplitting.lean&view=source&end=47#L41)

### L52 Space.Splitting.zeroTerm_congr

Assume the complement embeddings coincide and $k^*Jk'=0$. In the first splitting, orthogonality to $k$ eliminates the $l$ coordinates of $k'$, and orthogonality to the common complement eliminates the complement coordinates of $k'$. Thus the columns of $k'$ lie in the span of the columns of $k$. Conjugate transpose gives the opposite orthogonality condition, so interchanging the two splittings yields equality of the spans. The invertible rational change of coordinates identifies the rational period lattices. At the same complement parameter the induced isomorphism of additive quotients preserves Haar probability measure, so the two zero-term operators agree. [Change of coordinates for rational quotient averages](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPeriodicMean.lean#l70-quotmean_comp) · [Lean source · Coordinates from mutual orthogonality](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdaptedSplitting.lean&view=source&end=58#L49)

### L65 Space.exists_splitting

Let $k$ be a totally isotropic rational frame with $p$ columns and a left inverse. At an archimedean place write $X$ for the matrix of $k$ in standard coordinates. It has rank $p$ and satisfies $X^*\varepsilon_V X=0$. Separate the rows into the positive and negative blocks $X_+,X_-$. Isotropy gives $X_+^*X_+=X_-^*X_-$, and the sum of these Gram matrices is $X^*X$, of rank $p$. Each row block must therefore have at least $p$ rows. [Lean source · Rank bounds for both signs](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdaptedSplitting.lean&view=source&end=75#L63)

Choose $p$ coordinates of each sign. Take $p$ hyperbolic planes and the standard space with the remaining signs. This has the same signatures as $V$, so Landherr's theorem gives a rational isometry with $V$ and hence an initial hyperbolic frame. Its isotropic block $k_0$ and the given $k$ both have independent columns and zero Gram matrix. Witt extension carries $k_0$ to $k$. Transporting the dual frame and the orthogonal complement gives the splitting with isotropic frame $k$. [Landherr isometry for equal signatures](/proof/notes?file=src%2FLib%2FAdelic%2FLandherr%2FLandherr.lean#l82-spacelandherr) · [Witt extension](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean#l58-spacewitt) · [Lean source · Transporting a hyperbolic frame](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdaptedSplitting.lean&view=source&end=84#L76)

[Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdaptedSplitting.lean&view=source&end=84#L65)

### L88 IsBaseAdapted

Concatenate the adelic columns of $l,k,\iota$. A splitting is adapted to the standard coordinates if this matrix has orthonormal columns for the standard Euclidean inner product at each archimedean place and integral entries at each finite place. [Lean source · Orthogonality and integrality of the combined frame](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdaptedSplitting.lean&view=source&end=90#L86)

### L93 removePlanes

For the direct sum of $p$ standard hyperbolic planes and $V$, use the two hyperbolic coordinate blocks for $k,l$ and the inclusion of the second summand for $\iota$. Both diagonal Gram blocks of the hyperbolic frame vanish, the cross block is the identity, and the hyperbolic planes are orthogonal to $V$. These give the splitting with complement $V$. [Lean source · Constructing the three frames](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdaptedSplitting.lean&view=source&end=94#L92)

### L96 Standard removal of hyperbolic planes is adapted

The adelic frame of the standard hyperbolic space and its inverse are orthogonal at archimedean places and integral at finite places. Taking the direct sum with the identity for $V$ and permuting the columns into splitting order preserves both properties. Thus the standard splitting that removes the hyperbolic planes is adapted. [Orthogonality and integrality of the hyperbolic frame and its inverse](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FHyperbolicSpace.lean#l34-isorthointegral "Starts at the first subsection for these definitions or lemmas") · [Lean source · Combining the hyperbolic and identity blocks](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdaptedSplitting.lean&view=source&end=98#L96)
