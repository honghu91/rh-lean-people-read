# Generalized indices, conjugation, and lattice indices

### L10 IsIntMatrix.det_mem

View every entry of $M$ as an element of $R$ by hypothesis, obtaining a matrix over $R$. The inclusion preserves determinants, so the determinant of $M$ is the image of this determinant over $R$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FGeneralisedIndex.lean&view=source&end=11#L10)

### L13 IsIntMatrix.adjugate

Take the same lift to a matrix over $R$. The adjugate is computed from cofactors by ring operations. By `map_adjugate` its image is the adjugate of $M$, so all its entries lie in $R$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FGeneralisedIndex.lean&view=source&end=14#L13)

### L19 one_le_genIndex

Since $a$ belongs to the compact open subring $R$ and is a unit of the ambient ring, `genIndex_eq_card` expresses $\operatorname{genIndex}(a)$ as the cardinality of $R/aR$. The lemma `genIndex_pos` makes it strictly positive, hence at least $1$. [Quotient cardinality formula for the generalized index](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean#l85-genindex_eq_card) · [Positivity of the generalized index of a unit](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean#l78-genindex_pos) · [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FGeneralisedIndex.lean&view=source&end=20#L19)

### L24 genIndex_star

Suppose the compact open subring $R$ is stable under conjugation. If $a$ is a nonunit, its conjugate is also a nonunit and both generalized indices are zero. For a unit, `genIndex_eq_inv_distribHaarChar` and the formula for a compact open lattice express the indices as the ratios of the two relative indices between $R$ and either $aR$ or $\bar aR$. Conjugation is an additive group isomorphism that preserves $R$ and carries $aR$ to $\bar aR$. It preserves both relative indices, so the ratios agree. [The generalized index as an inverse Haar modulus](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean#l75-genindex_eq_inv_distribhaarchar) · [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FGeneralisedIndex.lean&view=source&end=29#L24)

### L33 submoduleIndex_colLattice_div

Let $M\in\operatorname{GL}_n(A)$ and $L=MR^n$, under the local compactness conditions supplied by `IsAdelic` in Lean. Apply `inv_distribHaarChar_eq_relIndex_div` to the compact open additive subgroup $R^n$ and its image under $M$. The inverse Haar modulus is then $[R^n:R^n\cap L]/[L:R^n\cap L]$. Under the valuation-pair hypothesis, `distribHaarChar_GL_eq_det` identifies this modulus with $\operatorname{genIndex}(\det M)$. [The inverse Haar modulus as a ratio of relative indices](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean#l43-inv_distribhaarchar_eq_relindex_div) · [The Haar modulus is determined by the determinant](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean#l98-distribhaarchar_gl_eq_det) · [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FGeneralisedIndex.lean&view=source&end=36#L33)

### L38 submoduleIndex_colLattice_intVectors

Since the entries of the matrix lie in $R$, we have $L\subseteq R^n$. The denominator $[L:L\cap R^n]$ in L33 is therefore $1$, giving the desired equality. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FGeneralisedIndex.lean&view=source&end=41#L38)
