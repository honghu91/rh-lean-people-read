# Frobenius reciprocity for parabolic induction and block averages

### L15 Hall.simClassOf_out_eq_one_iff

A linear isomorphism intertwines the chosen representative and the original operator. If the representative is the identity, the original operator also fixes every vector. Conversely, every conjugate of the identity is the identity. [An intertwiner between an operator and its similarity-class representative](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean#l87-exists_equiv_simclassof_out) · [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FInductionMean.lean&view=source&end=16#L14)

### L18 Hall.rankInner_eq_classInner_simClassOf

Choose a basis of $V$. Linear conjugation then identifies the invertible endomorphisms of $V$ bijectively with those of the standard space of dimension $\dim V$. Conjugation preserves similarity classes, so the terms in the two character pairings match one by one. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FInductionMean.lean&view=source&end=20#L18)

### L24 Hall.classInner_evalGL

The general linear group of matrices is isomorphic to the group of invertible linear endomorphisms of the corresponding standard vector space. This isomorphism sends evaluation on a matrix to evaluation on the corresponding similarity class used in L18, so the uniform averages agree. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FInductionMean.lean&view=source&end=26#L22)

### L31 Hall.rankInner_mul_eq_sum_skew

Let the base field be finite and let $\langle-,-\rangle_n$ be the inner product defined by uniform averaging on the general linear group of rank $n$. Expand $(A*B)(g)$ in $\langle A*B,X\rangle_n$ as a sum over the subspaces preserved by $g$. Interchange the finite sums, first fixing a subspace $U$ and then taking $g$ in the stabilizer of $U$. Group the subspaces by $i=\dim U$. Each dimension forms a single orbit under the general linear group. By the orbit–stabilizer theorem, the number of subspaces in the orbit times the order of the stabilizer of a single $U$ is the order of the whole group. Thus the contribution for this dimension is the uniform average over the stabilizer of that $U$. [Lean source · Reordering the finite sums and choosing a subspace](/?file=src%2FLib%2FLocalGL%2FGreen%2FInductionMean.lean&view=source&end=44#L28)

Choose a complement to $U$. Each matrix in its stabilizer is determined by three independent pieces of data. These are an invertible restriction to $U$, an invertible map on the quotient and an arbitrary off-diagonal block from the quotient to $U$. First average over the off-diagonal block to obtain the block average of $X$. Then average over invertible quotient maps in rank $j=n-i$, weighting by $\overline B$, to obtain $\operatorname{skew}_j(B,X)$. Finally average over the invertible restrictions to $U$, weighting by $\overline A$, to obtain $\langle A,\operatorname{skew}_j(B,X)\rangle_i$. Summing over $i+j=n$ gives $\langle A*B,X\rangle_n$. [Similarity-class formula for the block average](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean#l253-hallblockaverage_simclassof) · [Lean source · Block decomposition and three successive averages](/?file=src%2FLib%2FLocalGL%2FGreen%2FInductionMean.lean&view=source&end=58#L43)

[Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FInductionMean.lean&view=source&end=58#L31)
