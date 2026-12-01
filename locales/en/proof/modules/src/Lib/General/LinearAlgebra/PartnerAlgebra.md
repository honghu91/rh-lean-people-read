# Row and column partner identities for integral frames

Let $e:b\sqcup a\simeq n$ split the indices into two blocks and let $k$ be an invertible matrix of rank $n$. Write $Y_k$ for the first block of columns of $k$, $X_k$ for the last block of rows of $k^{-1}$, and $P_k$ for the first block of rows of $k^{-1}$.

### L20 invLastRows

Take the rows of $k^{-1}$ indexed by the second block of $e$, keeping all columns. This gives the $a\times n$ matrix $X_k$. [Lean source · Defining the last block of inverse rows](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean&view=source&end=20#L19)

### L23 firstCols

Take the columns of $k$ indexed by the first block of $e$, keeping all rows. This gives the $n\times b$ matrix $Y_k$. [Lean source · Defining the first column block](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean&view=source&end=23#L22)

### L27 IsPartner

Let $\mathcal O$ be a subring of the coefficient ring. The functions $\Phi$ and $\Psi$ are partners for $\chi$ if every nonzero value of $\Phi$ occurs on an $X_k$ from an integral invertible $k$, every nonzero value of $\Psi$ occurs on a $Y_k$ from an integral invertible $k$, and for every integral invertible $k$ we have

$$
\Phi(X_k)=\chi(\det k)\Psi(Y_k).
$$

[Lean source · The two support conditions and determinant relation](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean&view=source&end=30#L25)

### L38 invFirstRows

Take the rows of $k^{-1}$ indexed by the first block of $e$ to get $P_k$. This reads coordinates relative to the first column block. [Lean source · Defining the first block of inverse rows](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean&view=source&end=38#L36)

### L41 invFirstRows_mul_firstCols

The product $P_kY_k$ is the first diagonal block of $k^{-1}k=I$. It therefore equals $I_b$. [Lean source · Reading the first diagonal block of the inverse identity](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean&view=source&end=41#L40)

### L44 hasLeftInv_invLastRows_transpose

Write $Z_k$ for the last column block of $k$. The last diagonal block of $k^{-1}k=I$ gives $X_kZ_k=I_a$. Transposing gives $Z_k^{\mathsf T}X_k^{\mathsf T}=I_a$, a left inverse for $X_k^{\mathsf T}$. The formal proof uses L41 on the inverse transpose after exchanging the index blocks. [Lean source · Transposing and exchanging the first and last blocks](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean&view=source&end=45#L43)

### L47 IsPrimitiveMatrix.mul_iff

Let the integral matrix $Y$ have integral left inverse $P$. If $YX$ is integral and has integral left inverse $Q$, then $X=P(YX)$ is integral and $QY$ is an integral left inverse for $X$. Conversely, if $X$ is integral with integral left inverse $R$, then $YX$ is integral with left inverse $RP$. Hence $YX$ is primitive exactly when $X$ is primitive. [Lean source · Composing integral left inverses in both directions](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean&view=source&end=50#L47)

### L52 isPrimitiveMatrix_iff_mem_intGL

An invertible square matrix $k$ is primitive precisely when it and a left inverse are integral. The left inverse must be $k^{-1}$ since $k$ is invertible. This is the condition $k\in\operatorname{GL}_n(\mathcal O)$. [Lean source · Characterizing integral invertibility by the integral left inverse](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean&view=source&end=53#L52)

### L56 isPrimitiveMatrix_firstCols

If $k$ is integral invertible, both $Y_k,P_k$ are integral and L41 gives $P_kY_k=I$. Hence $Y_k$ is primitive. [Lean source · Obtaining an integral left inverse from the first inverse rows](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean&view=source&end=57#L55)

### L60 exists_invLastRows_iff_transpose

For integral invertible $k$, the matrix $X_k^{\mathsf T}$ is the first column block of $(k^{-1})^{\mathsf T}$ after exchanging the index blocks. Inverse transpose preserves the integral general linear group and applying it twice recovers $k$, giving the equivalence of the two existence statements about representations. [Lean source · Exchanging columns and rows by inverse transpose](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean&view=source&end=62#L59)

### L64 det_fromRows_invLastRows

Stack the rows of $s,X_k$ in the order prescribed by $e$ to form $B=[s;X_k]_e$. In block coordinates, the upper left block of $Bk$ is $sY_k$ and the upper right is $s$ times the last block of columns of $k$. The bottom row of blocks is $(0,I)$ from the last rows of $k^{-1}k$. The determinant of a block upper triangular matrix is the product of the diagonal determinants, so $\det B\det k=\det(sY_k)$. [Lean source · Computing the block upper triangular determinant after multiplication by $k$](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean&view=source&end=69#L64)

### L72 invLastRows_mul_firstCols

The product $X_kY_k$ is the off-diagonal block of $k^{-1}k$ between the last rows and first columns. The index blocks are disjoint, so the product is the zero matrix. [Lean source · Reading the off-diagonal block of the inverse identity](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean&view=source&end=72#L71)

### L76 firstCols_mul_invFirstRows

If $X_kY=0$, then $k^{-1}Y$ has first block $P_kY$ and last block zero. Multiplying by $k$ gives $Y=Y_k(P_kY)$. [Lean source · Expanding columns in the kernel of $X_k$ using the first column block](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean&view=source&end=78#L76)

### L80 exists_firstCols_eq_mul

Let $g,f$ be integral invertible on the first and last index blocks, respectively. Set $j=k\operatorname{diag}(g,f^{-1})$, with blocks ordered by $e$. The matrix $j$ is integral invertible and has first column block $Y_kg$. From $j^{-1}=\operatorname{diag}(g^{-1},f)k^{-1}$ its last inverse rows are $fX_k$. Multiplicativity gives $\det j\det f=\det k\det g$. [Lean source · Adjusting the first columns and last inverse rows by one block diagonal factor](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean&view=source&end=83#L80)

### L95 IsValuationPair.exists_firstCols_iff

If $Y$ is the first column block of an integral invertible matrix, it is primitive by L56. Conversely, assume $Y$ is primitive. Hermite form for a valuation pair gives $Y=Y_kD$ with $k$ integral invertible and $D$ square on the first block. Since $Y_k$ is primitive, L47 makes $D$ primitive and hence $D$ is integral invertible. Absorb $D$ into the first column block by L80. The resulting integral invertible matrix has first block $Y$. [Block Hermite form over a valuation pair](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean#l58-isvaluationpairhermite) · [Lean source · Absorbing the primitive square factor into an integral basis](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean&view=source&end=97#L93)

### L101 IsPartner.lift_of_reduction

Let $\pi:\mathcal O\to R$ be surjective and reflect units, and assume $\chi'$ is induced by $\pi$ on integral units. Given partner functions on $R$, lift them by evaluation on the reductions of integral matrices and by zero on other matrices.

If the lifted column function is nonzero at an integral matrix $Y$, then $\pi(Y)$ is the first column block of some invertible matrix over $R$. Keep the columns $Y$ and choose integral lifts of the remaining entries to form $J$. Its reduction is invertible and $\pi$ reflects units, so $\det J$ is an integral unit. Thus $J$ is integral invertible and keeps the given columns. For rows, use transpose and L60 to turn the problem into the first-column case. Lift there, then take inverse transpose. For any integral invertible $k$, reduction commutes with taking blocks, inversion, and determinant. Apply the partner identity over $R$ to $\pi(k)$ and use the reduction identity for $\chi'$. [Reflecting matrix invertibility through a ring map](/proof/notes?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean#l155-isunit_of_mapmatrix) · [Lean source · Completing prescribed columns and pulling back the partner relation](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean&view=source&end=112#L101)

### L118 IsPartner.left_mul

Let $g$ be integral invertible on the last block. If $x=X_k$, apply L80 to keep the first column block and adjust the last rows by $g$. This gives $X_j=gx$, $Y_j=Y_k$, and $\det j=\det k/\det g$. The partner relation yields $\chi(\det g)\Phi(gx)=\Phi(x)$. If $x$ is outside the last-row blocks of all integral invertible matrices, $gx$ is also outside, since applying $g^{-1}$ gives the reverse adjustment. Both sides then vanish by the support condition. [Lean source · Adjusting the last rows and applying the determinant character](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean&view=source&end=119#L116)

### L121 IsPartner.right_mul

Let $g$ be integral invertible on the first block. If $y=Y_k$, L80 keeps the last inverse rows and replaces the first columns by $yg$. The new determinant is the old one times $\det g$, while the $\Phi$ values agree. Since $\chi(\det k)$ is nonzero, cancel it to get $\Psi(yg)\chi(\det g)=\Psi(y)$. Outside the set of possible first column blocks, both sides vanish because $g^{-1}$ reverses the adjustment. [Lean source · Holding the last rows fixed and canceling the original character value](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean&view=source&end=123#L121)
