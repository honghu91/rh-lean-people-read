# Block matrices, Bessel subgroups, and extending independent columns

### L18 Shape

A shape consists of the number $\varrho$ of hyperbolic planes, a finite basis index set $\kappa$ for the summand $X_0$, and an index $k_0$ in that set. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L18)

### L27 kroneckerPi

For a finite family of matrices $A_s$, take a row index $\beta=(\beta_s)_s$ and a column index $\alpha=(\alpha_s)_s$. The corresponding entry of the Kronecker product is $\prod_s(A_s)_{\beta_s,\alpha_s}$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L27)

### L29 kroneckerPi_mul

Fix the row and column $\beta,\gamma$. The entry on the left is $\prod_s\sum_{j_s}(A_s)_{\beta_s,j_s}(B_s)_{j_s,\gamma_s}$. Expanding this finite product gives a sum over all tuples of intermediate indices $j=(j_s)_s$. Since the coefficient ring is commutative, each summand can be rearranged as $\prod_s(A_s)_{\beta_s,j_s}$ times $\prod_s(B_s)_{j_s,\gamma_s}$. Summing gives the corresponding entry of the matrix product on the right. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source&end=30#L29)

### L32 kroneckerPi_one

Each factor is the Kronecker delta $\delta_{\beta_s,\alpha_s}$. The finite product is $1$ if all coordinates agree and $0$ otherwise. These are the entries of the identity on the product index set. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source&end=33#L32)

### L35 kroneckerPi_map

Compare entries. The ring homomorphism $\phi$ preserves finite products, so applying it to the entries of the factors and multiplying gives the image of their product. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source&end=36#L35)

### L39 wave

Set $\mathrm{wave}(c)=\exp(c-\bar c)$. Conjugation preserves addition and the complex exponential takes sums to products, so this function is an additive character. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L39)

### L41 norm_wave

The real part of $c-\bar c$ is zero. The formula $\|\exp z\|=\exp(\operatorname{Re}z)$ for the modulus of the exponential gives $\|\mathrm{wave}(c)\|=1$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L41)

### L44 SplitIndex

`SplitIndex` is the disjoint union of three blocks $\mathrm{Fin}(\varrho)\sqcup\mu\sqcup\mathrm{Fin}(\varrho)$ in that order. The first and last blocks are distinct copies. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L44)

### L47 Shape.MiddleIndex

The middle block has index set $\kappa\sqcup\{\ast\}$. The set $\kappa$ indexes the basis of $X_0$, and the extra index labels the vector $z$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L47)

### L51 Shape.BesselIndex

Use `MiddleIndex` as the middle block of `SplitIndex` to obtain the index set of the Bessel basis of the full space. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L51)

### L54 Shape.n

`Shape.n` is $\varrho+1$, the size of the frame consisting of the $\varrho$ basis vectors from the first block and the vector $z$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L54)

### L57 Shape.indexX₀

Send $j\in\kappa$ into the first part of the middle block, then include that block in the full disjoint union. This gives the index of the $j$th basis vector of $X_0$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L57)

### L60 Shape.z

Include the extra singleton of the middle block in the full disjoint union to obtain the basis index of $z$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L60)

### L63 Shape.top

`Shape.top` is the last element of $\mathrm{Fin}(\varrho+1)$, the position of $z$ in the frame. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L63)

### L66 Shape.Form

`Shape.Form R` is the type of square matrices over $R$ with rows and columns indexed by the middle block. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L66)

### L69 Shape.k

`Shape.k` is the cardinality of the finite index set $\kappa$, the size of the basis of $X_0$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L69)

### L73 Shape.r

`Shape.r` is the cardinality of `BesselIndex`, the rank of the full space. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L73)

### L77 FI.level

Give the $i$th position in the first block level $i$, every middle position level $\varrho$, and the $i$th position in the last block level $2\varrho-i$. This defines the function on all three summands. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L77)

### L80 eStar

`eStar a` is the image of the $a$th element of the final $\mathrm{Fin}(\varrho)$ block in the full disjoint union. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L80)

### L84 hyperbolicGram

Pair the first and last copies of $\sigma$ by identity blocks, put $T$ in the middle $\mu$ block, and put zeros in the other blocks. This gives the Gram matrix for the hyperbolic planes and the form on the middle summand. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source&end=85#L84)

### L88 Shape.besselFrame

Use the standard inclusion of the first block in the first $\varrho$ positions and apply `snoc` to append the full basis index of $z$ in the final position. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L88)

### L93 Shape.middleGram

Use a block-diagonal matrix on the middle index set $\kappa\sqcup\{\ast\}$, with the identity on $\kappa$ and the entry $-N$ in the extra block. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L93)

### L97 Shape.Form.splitGram

`splitGram` applies `hyperbolicGram` to the first and last $\mathrm{Fin}(\varrho)$ blocks and the middle Gram matrix $T$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source&end=98#L97)

### L102 parabolic

Take the invertible matrices that are block upper triangular for the level function $\mathrm{lev}$. The identity has this property. The lemma `BlockTriangular.mul` gives closure under multiplication, and `blockTriangular_inv_of_blockTriangular` gives closure under inversion. Hence these matrices form a subgroup. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source&end=103#L102)

### L107 blockHom

Restrict a block upper triangular element to its diagonal block at level $a$. For row and column indices $i,j$ at that level, the product term $g_{ik}h_{kj}$ has first factor zero if $\mathrm{lev}(k)<a$ and second factor zero if $\mathrm{lev}(k)>a$. Thus taking the diagonal block preserves multiplication and also preserves the identity. Apply the resulting monoid homomorphism to a group element and its inverse. Their diagonal blocks are mutual inverses, so the map takes values in the corresponding general linear group. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source&end=109#L107)

### L116 agreeWithOneOn

The identity satisfies the condition. Suppose $x,y$ agree with the identity at the prescribed positions and fix indices satisfying $r(i,j)$. Compare $(xy^{-1})_{ij}$ and $(yy^{-1})_{ij}$. For any intermediate index $k$ satisfying $r(i,k)$, we have $x_{ik}=y_{ik}$. For the remaining indices $k$, we claim $y^{-1}_{kj}=0$. Give the indices satisfying $r(i,-)$ level $0$ and the others level $1$. If row $k$ has level $1$ and column $l$ has level $0$, the premise of $r(i,l)Rightarrow r(i,k)lor r(k,l)$ holds and the first alternative fails, so $r(k,l)$ holds. The indices differ, so $y_{kl}=\delta_{kl}=0$. Thus $y$ and its inverse are both block upper triangular for these levels, giving the claimed vanishing. The summands in the two products now agree for every intermediate index $k$. Consequently $(xy^{-1})_{ij}=\delta_{ij}$, and closure under these quotients gives the subgroup. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source&end=119#L116)

### L122 unitriangular

In `agreeWithOneOn` take $r(i,j)$ to mean $\mathrm{lev}(i)\ge\mathrm{lev}(j)$. If this holds, comparing $\mathrm{lev}(k)$ and $\mathrm{lev}(i)$ gives $r(i,k)$ or $r(k,j)$. The resulting subgroup has zero blocks below the diagonal and identity diagonal blocks. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L122)

### L124 mem_agreeWithOneOn

Unfold the carrier of `agreeWithOneOn`. An element $x$ belongs to this subgroup exactly when each position satisfying $r(a,b)$ has $x_{ab}=\delta_{ab}$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source&end=125#L124)

### L132 conj_mem_unitriangular

For $\mathrm{lev}(i)\ge\mathrm{lev}(j)$, expand the entry as follows.
$$
(d^{-1}ud)_{ij}=\sum_{k,l}(d^{-1})_{ik}u_{kl}d_{lj}.
$$
Since `parabolic` is closed under inversion, $d^{-1}$ is block upper triangular. Both outer factors can be nonzero only if $\mathrm{lev}(l)\le\mathrm{lev}(j)\le\mathrm{lev}(i)\le\mathrm{lev}(k)$. In this case $u_{kl}=\delta_{kl}$. Substituting term by term gives the sum $(d^{-1}Id)_{ij}=\delta_{ij}$, which is the unitriangular condition. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source&end=135#L132)

### L137 det_eq_one_of_unitriangular

If the row level strictly exceeds the column level, the indices differ and the hypothesis gives zero. Thus $Z$ is block upper triangular. Within each level, the hypothesis gives the identity matrix entry by entry. By `Matrix.BlockTriangular.det`, the determinant is the product of the determinants of the diagonal blocks and equals $1$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source&end=139#L137)

### L142 leadingMinor

For $0\le l\le i$, use the natural inclusion of the first $l$ indices for both rows and columns of the square matrix $Z$ of order $i$. Take the determinant of this upper-left principal block of order $l$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L142)

### L145 Filling.scaleAt

Define a diagonal matrix with entry $p$ at index $k_0$, entry $1$ in every other diagonal position, and zero off the diagonal. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L145)

### L148 frameImage

Keep all the rows and select the columns indexed by `besselFrame`. These columns are the images under $\gamma$ of the frame basis vectors. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L148)

### L152 Shape.Form.frameGram

Form $J\gamma$ with $J=T.\mathrm{splitGram}$ and restrict both rows and columns along `besselFrame`. The $(j,l)$ entry is the pairing of the corresponding frame vector with $\gamma f_l$ under the Gram form. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source&end=153#L152)

### L156 Shape.Form.G

Apply `U` to the full-space Gram matrix `splitGram` to obtain the unitary group of invertible matrices preserving the form. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L156)

### L159 frameMatrix

Take the underlying matrix of the unitary element $\gamma$ and restrict its rows and columns along `besselFrame` to obtain the square block on the frame. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L159)

### L163 Shape.Form.besselU

Take the preimage of `unitriangular` for the level function `FI.level` in the unitary group of the full space. Its elements preserve the Gram form and are block upper triangular with identity diagonal blocks. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source#L163)

### L166 Shape.Form.besselU0

Intersect `besselU` with the subgroup whose frame columns agree with the corresponding columns of the identity. This column condition is equivalent to fixing every frame basis vector. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source&end=167#L166)

### L175 levi

If $\tau(i)\ne\tau(j)$, then for every intermediate index $k$ we have $\tau(i)\ne\tau(k)$ or $\tau(k)\ne\tau(j)$. Thus `agreeWithOneOn` applies. In a constrained position $i\ne j$, so the identity entry is zero. Equivalently the Levi subgroup consists of matrices whose entries vanish between distinct labels. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source&end=176#L175)

### L180 parahoric

Reduce matrix entries over the local ring $W$ to the residue field to obtain a homomorphism of general linear groups. Take the preimage of the parabolic subgroup for the reverse order on the labels $\tau$. When $\tau(i)<\tau(j)$, the residue of $g_{ij}$ is zero, so $g_{ij}$ lies in the maximal ideal. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source&end=181#L180)

### L183 inclMatrix_mulVecLin_injective

Column $j$ of the standard inclusion matrix is column $\iota(j)$ of the identity. The identity columns are linearly independent. Selecting them along the injective map $\iota$ still gives a linearly independent family. By `mulVec_injective_iff` the associated matrix-vector multiplication map is injective. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source&end=184#L183)

### L188 exists_GL_mul_inclMatrix

Let $A$ be the standard inclusion matrix. By the preceding lemma and the hypothesis, the multiplication maps for $A$ and $b$ are injective. Each identifies the common column-vector space with its image, giving an isomorphism $Ax\mapsto bx$ between the images. By `Submodule.exists_linearEquiv_restrict_eq` this extends to a linear automorphism of the ambient finite-dimensional space. Its matrix $u$ has unit determinant, so $u\in\mathrm{GL}_n(k)$. For each column vector $x$, we have $uAx=bx$, and consequently $uA=b$. [Lean source](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean&view=source&end=192#L188)
