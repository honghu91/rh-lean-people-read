# Archimedean and finite frames for the standard hyperbolic space

### L14 hypSigns

Assign the sign $+1$ to the first copy of the index set and the sign $-1$ to the second. The index set has cardinality $|p|$, so these are the standard signs for $|p|$ hyperbolic planes. [Lean source · defining the two sign blocks](/?file=src%2FLib%2FWeil%2FMixedModel%2FHyperbolicSpace.lean&view=source&end=14#L13)

### L23 hypSpace

Use the rational form $J=\begin{pmatrix}0&I\\ I&0\end{pmatrix}$. At every infinite place choose the same frame

$$
X_v=2^{-1/2}\begin{pmatrix}I&-I\\ I&I\end{pmatrix}.
$$

Its inverse is its adjoint and $X_v^*JX_v=\operatorname{diag}(I,-I)$. At the finite places take integral adeles $c,\eta$ satisfying $c\bar c=-1$ and $\eta+\bar\eta=1$. Interpret each scalar block as that scalar times $I$ and define

$$
X_f=\begin{pmatrix}1&-c\\ \eta&c\bar\eta\end{pmatrix},
\qquad
X_f^{-1}=\begin{pmatrix}\bar\eta&1\\ \bar c\eta&-\bar c\end{pmatrix}.
$$

The two displayed matrices multiply to the identity. In the product $X_f^*JX_f$ both off-diagonal blocks cancel. The diagonal blocks are respectively $\eta+\bar\eta=1$ and $-c\bar c(\eta+\bar\eta)=1$. The finite form is therefore the identity. Combining the finite and archimedean frames gives the required framed space. [The integral finite idele of norm negative one](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean#l180-weilnormnegone) · [The norm identity](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean#l186-star_normnegone_mul_self) · [Finite integrality of the trace-one element](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean#l49-traceoneadele_mem) · [The trace-one identity](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean#l52-traceoneadele_add_star) · [Lean source · verifying both frames, their inverses, and the Gram identity](/?file=src%2FLib%2FWeil%2FMixedModel%2FHyperbolicSpace.lean&view=source&end=28#L20)

### L30 signs_comp_refl

Pulling back the sign function along the identity bijection leaves the sign at each index unchanged. [Lean source · invariance under the identity reindexing](/?file=src%2FLib%2FWeil%2FMixedModel%2FHyperbolicSpace.lean&view=source#L30)

### L34 IsOrthoIntegral

For an adelic matrix $A$, the condition requires orthonormal columns at each infinite place, meaning $A_v^*A_v=I$, and requires each finite component of each entry to belong to the integral adele ring. [Lean source · defining orthogonality at infinity and integrality at finite places](/?file=src%2FLib%2FWeil%2FMixedModel%2FHyperbolicSpace.lean&view=source&end=36#L32)

### L38 isOrthoIntegral_hypSpace

The archimedean matrix of the standard hyperbolic frame is unitary, and so is its inverse. The finite matrix and its inverse have explicit expressions using only $0,1,c,\eta$, their conjugates, and ring operations. Because the ring of integral finite adeles is stable under conjugation, both matrices are entrywise integral. [Integral finite adeles are preserved by conjugation](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l161-star_mem_%C3%B4) · [Lean source · orthogonality and integrality of the frame and its inverse](/?file=src%2FLib%2FWeil%2FMixedModel%2FHyperbolicSpace.lean&view=source&end=39#L38)

### L42 IsOrthoIntegral.of_stdForm

At infinity the standard form is diagonal with entries $\pm1$, so its columns are orthonormal. At finite places it is the identity and is entrywise integral. [Lean source · evaluating the two components of the standard form](/?file=src%2FLib%2FWeil%2FMixedModel%2FHyperbolicSpace.lean&view=source&end=43#L41)

### L46 IsOrthoIntegral.one

The columns of the identity matrix form the standard orthonormal basis. Its finite entries are all $0$ or $1$, so it satisfies the stated orthogonality and integrality conditions. [Lean source · verifying the two conditions for the identity](/?file=src%2FLib%2FWeil%2FMixedModel%2FHyperbolicSpace.lean&view=source&end=46#L45)

### L56 IsOrthoIntegral.mul

If $A_v^*A_v=1$ and $B_v^*B_v=1$, then $(A_vB_v)^*(A_vB_v)=B_v^*B_v=1$. At finite places each matrix entry of the product is a sum of products of integral entries, and hence is integral. Thus multiplication preserves the condition. [Lean source · composing the Gram identities and taking integral sums](/?file=src%2FLib%2FWeil%2FMixedModel%2FHyperbolicSpace.lean&view=source&end=57#L54)

### L60 IsOrthoIntegral.block_diag

For the block diagonal sum of two matrices satisfying the condition, the Gram matrix is the block diagonal sum of their Gram matrices and is therefore the identity. The finite part consists of two integral blocks and zero blocks, so it is integral. [Lean source · checking a block diagonal sum](/?file=src%2FLib%2FWeil%2FMixedModel%2FHyperbolicSpace.lean&view=source&end=61#L59)

### L64 IsOrthoIntegral.of_eq_submatrix_mul

Select columns of $A$ along an injective index map. The selected columns remain orthonormal, and the finite entries remain integral. Multiply on the right by $C$, which satisfies the condition, and apply the multiplication lemma. The given equality identifies the product with $B$. [Products preserve the orthogonality and integrality conditions](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FHyperbolicSpace.lean#l56-isorthointegralmul) · [Lean source · selecting distinct columns and using the multiplication lemma](/?file=src%2FLib%2FWeil%2FMixedModel%2FHyperbolicSpace.lean&view=source&end=66#L63)
