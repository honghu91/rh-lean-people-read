# Basic linear algebra instances and matrix identities

### L9 IsVoid

Define `IsVoid` for $\alpha$ to be `IsEmpty` for $\alpha$, meaning that $\alpha$ has no elements. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source#L9)

### L10 isEmpty_iff_isVoid

Unfolding L9 makes both sides of the equivalence the same proposition, so reflexivity proves it. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source#L10)

### L50 Typeclass instance L50

Use Mathlib's second-countability instance for the complex numbers. Real and imaginary parts identify the topology with the product topology on $\mathbb R^2$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source#L50)

### L51 Typeclass instance L51

Use Mathlib's Borel instance for finite products. Each coordinate space $\mathbb C$ is a second-countable Borel space. Thus the product measurable structure equals the Borel structure of the product topology. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source#L51)

### L52 Typeclass instance L52

Use second countability of a finite product. Products of basic open sets from the countable bases of the factors form a countable basis for the product topology. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source#L52)

### L53 Typeclass instance L53

Apply the general ring characteristic instance for `Lean.Grind.IsCharP` to the `ringChar` of the matrix ring itself. The characteristic parameter is therefore determined by the matrix ring. This also applies to the empty index set. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source&end=54#L53)

### L57 SubmoduleElem

Regard a submodule $S$ as the type of its elements, with an underlying element $x\in M$ and a membership proof $x\in S$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source#L57)

### L58 Typeclass instance L58

Use L57 for the coercion from submodules to types. Thus using $S$ as a type gives this subtype. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source#L58)

### L59 Typeclass instance L59

Use the multiplication and identity inherited by the subgroup. The two identity laws hold in the ambient group and hence in the subtype. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source#L59)

### L60 Typeclass instance L60

Restrict the monoid operations of the group by closure under multiplication and by membership of the identity. The inclusion transfers associativity and the identity laws. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source#L60)

### L61 Typeclass instance L61

Use closure of the subgroup under inversion and the inherited division and power operations. The group identities hold after inclusion into the ambient group, and subtype extensionality gives the `DivisionMonoid` instance. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source#L61)

### L101 alias L101

This is the zero-kernel-to-injectivity direction of `injective_iff_map_eq_zero`. Two elements with the same image have difference in the zero kernel because the map preserves subtraction. Hence the elements are equal. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source#L101)

### L102 alias L102

This is the direction of `Function.bijective_iff_existsUnique` from unique preimages to bijectivity. Existence gives surjectivity and uniqueness identifies any two elements with the same image. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source#L102)

### L103 alias L103

Take the direction of `isCompact_iff_compactSpace` from compactness of a set to compactness of its subspace. An open cover of the subspace is obtained by restriction of ambient opens, so compactness of the set gives a finite subcover. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source#L103)

### L104 alias L104

Use the reverse implication of `continuous_iff_continuousAt`. Pointwise continuity makes the preimage of each target open set a neighborhood of each of its points, so the preimage is open. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source#L104)

### L105 alias L105

Use the reverse implication of `Filter.eventually_all`. Each condition holds on a member of the filter, and a finite intersection of these members is still in the filter. Thus the conditions eventually hold simultaneously. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source#L105)

### L106 alias L106

Apply the reverse implication of `CharP.charP_iff_prime_eq_zero`. Under its hypotheses of primality and a nontrivial ring, vanishing of $p$ in the ring gives characteristic $p$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source#L106)

### L107 star_mulVec_dotProduct

By `star_mulVec`, applying the involution to the entries of $Bx$ gives the row vector $\operatorname{star}(x)B^\mathrm{H}$. Reassociate the finite sums by `dotProduct_mulVec` to obtain $\operatorname{star}(Bx)\cdot y=\operatorname{star}(x)\cdot(B^\mathrm{H}y)$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source&end=108#L107)

### L113 diagonal_classical

The diagonal matrix construction chooses each entry according to equality of its row and column indices. Decidable equality instances are unique, so the explicit and classical instances give the same matrix. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source#L113)

### L114 one_classical

Both identity matrices are computed by the same rule, with $1$ on the diagonal and $0$ elsewhere. The choice of decidable equality does not change these values. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source&end=115#L114)

### L116 fromBlocks_one'

Separate the entries into four blocks according to the sum of index types. The diagonal blocks give the entries of their identity matrices, and the off-diagonal entries vanish. This is the entrywise formula for the full identity matrix. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source&end=117#L116)

### L119 det_classical

The determinant sum uses the same square matrix and the same finite set of indices. Uniqueness of the decidable equality instance gives equality with the classically defined determinant. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source#L119)

### L120 det_fromBlocks_zero₁₂'

Apply `Matrix.det_fromBlocks_zero₁₂`. With zero upper-right block, the determinant is the product of the determinants of the two diagonal blocks. Use L119 to identify the expressions under the two decidable equality instances. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source&end=121#L120)

### L122 det_fromBlocks_zero₂₁'

Apply `Matrix.det_fromBlocks_zero₂₁` to express the determinant with zero lower-left block as $\det A\det D$. L119 removes the difference between the decidable equality instances. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source&end=123#L122)

### L124 det_fromBlocks_one₁₁'

Apply `Matrix.det_fromBlocks_one₁₁`. When the upper-left block is the identity matrix, its Schur complement is $D-CB$. The determinant of that complement gives the required determinant. L119 allows the change of decidable equality. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source&end=125#L124)

### L126 det_fromBlocks_one₂₂'

Apply `Matrix.det_fromBlocks_one₂₂`. When the lower-right block is the identity matrix, the Schur complement is $A-BC$, and the required determinant is its determinant. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source&end=127#L126)

### L128 charpoly_fromBlocks_zero₂₁'

Apply `Matrix.charpoly_fromBlocks_zero₂₁`. The characteristic matrix is still block upper triangular, with the characteristic matrices of $A,D$ on the diagonal. The determinant therefore factors as the product of their characteristic polynomials. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source&end=129#L128)

### L130 inv_fromBlocks_zero₂₁_of_isUnit_iff'

Pass $h$ to `Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff`. It says that the two diagonal blocks are invertible simultaneously. The formula for the inverse has lower-left block zero, diagonal blocks $A^{-1},D^{-1}$, and upper-right block $-A^{-1}BD^{-1}$. This uses Lean’s total matrix inverse, which vanishes on a noninvertible square matrix. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source&end=131#L130)

### L132 det_kronecker'

Apply `Matrix.det_kronecker`. For square matrices indexed by $m$ and $n$, the determinant is $\det(A)^{\#n}\det(D)^{\#m}$. This determinant identity holds with classical decidable equality as well. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source&end=133#L132)

### L134 twoBlockTriangular_det₀

The zero-block hypothesis gives a block triangular matrix after reordering the indices by $p$ and its complement. By `Matrix.twoBlockTriangular_det`, the determinant is the product of the determinants of the two diagonal blocks on these subsets. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source&end=136#L134)

### L138 isUnit_fromBlocks_zero₂₁'

Apply both directions of `Matrix.isUnit_fromBlocks_zero₂₁`. With zero lower-left block, the whole matrix is invertible exactly when both diagonal blocks are invertible. This criterion is independent of the decidable equality instance. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source&end=139#L138)

### L140 isUnit_fromBlocks_zero₁₂'

Apply `Matrix.isUnit_fromBlocks_zero₁₂`. With zero upper-right block, the whole matrix is invertible exactly when $A$ and $D$ are both invertible. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source&end=141#L140)

### L143 det_succ_row'

Expand along row $i$ by `Matrix.det_succ_row`. The term at column $j$ is the matrix entry times the minor obtained by deleting row $i$ and column $j$, multiplied by $(-1)^{i+j}$. The two applications of `succAbove` skip the deleted indices. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source&end=144#L143)

### L145 det_succ_column'

Expand along column $j$ by `Matrix.det_succ_column`. For each row $i$, take the entry $A_{ij}$ times the minor deleting row $i$ and column $j$, with sign $(-1)^{i+j}$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source&end=146#L145)

### L147 det_succ_row_zero'

Expand along the first row by `Matrix.det_succ_row_zero`. The successors of row indices omit the first row, and the `succAbove` map for $j$ omits column $j$. The sign is $(-1)^j$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source&end=148#L147)

### L149 det_succ_column_zero'

Expand along the first column by `Matrix.det_succ_column_zero`. The successors of column indices omit the first column, and the `succAbove` map for $i$ omits row $i$. The sign is $(-1)^i$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source&end=150#L149)

### L151 adjugate_fin_succ_eq_det_submatrix'

By `Matrix.adjugate_fin_succ_eq_det_submatrix`, the $(i,j)$ entry of the adjugate is obtained from the transposed cofactor. Delete row $j$ and column $i$, and use the sign $(-1)^{j+i}$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source&end=152#L151)

### L153 det_vandermonde_ne_zero_iff'

Apply `Matrix.det_vandermonde_ne_zero_iff`. The Vandermonde determinant is the product of the differences of the nodes in a domain. It is nonzero exactly when distinct indices have distinct nodes. This criterion also holds for the classical instances. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBase.lean&view=source&end=154#L153)
