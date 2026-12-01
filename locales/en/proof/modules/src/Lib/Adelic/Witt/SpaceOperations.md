# Integral Witt extension in the finite adeles and operations on framed spaces

The standard integral form at the finite places is the identity form. At the infinite places the standard form is diagonal with the specified signs. Write $\widehat{\mathcal O}_E$ for the ring of integral finite adeles. The finite integral Witt extension uses the explicit hypothesis $\operatorname{StablyUnram}(E)$. [Mathematical explanation · The number-field hypothesis and the construction of a unit conjugate difference](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean#l231-stablyunram)

### L24 IsPrimitiveMatrix.exists_map_subtype_eq

If every entry of $X$ and its left inverse $L$ lies in the subring $\mathcal O$, regard both as matrices over $\mathcal O$. The inclusion is injective and preserves products, so $LX=I$ holds over the subring. Applying the inclusion entrywise to the matrix representing $X$ recovers the original matrix. [Lean source · Interpreting a primitive matrix and its integral left inverse over the subring](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=26#L24)

### L28 isPrimitiveMatrix_iff

For a square matrix, an integral left inverse forces its determinant to be a unit in the integer subring. Thus the matrix is invertible over that subring. Conversely, an integral invertible matrix and its inverse are integral, and the inverse supplies the integral left inverse. [Lean source · Passing between integral left invertibility and the integral general linear group](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=30#L28)

### L34 exists_isUnit_sub_star_Ohat

The number-field hypothesis gives an integer $z_0$ whose difference $z_0-\bar z_0$ is invertible in $\mathcal O_E$. The ring map from the integers to the integral finite adeles preserves inverses and commutes with conjugation. The image $z$ therefore has $z-\bar z$ a unit in the integral finite adeles. [Mathematical proof · Choosing an algebraic integer with unit conjugate difference](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean#l245-stablyunramexists_isunit_sub_star) · [Lean source · Preserving the unit under the integral-adele embedding](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=35#L34)

### L42 witt_Ô

Suppose primitive frames $X,Y$ have the same Gram matrix. Work over $\widehat{\mathcal O}_E$ by L24 and take integral left inverses $L X=I$ and $M Y=I$. Define

$$
a_0=YL+M^*X^*(I-XL).
$$

Then $a_0 X=Y$. Using $Y^*Y=X^*X$ and $Y^*M^*=I$ gives $Y^*a_0=X^*$. Put $u=L^*Y^*$ and $v=XM$. Since $(I-va_0)X=0$ and $Y^*(I-a_0u)=0$, for any integral matrix $c$ the matrix

$$
a=a_0+(I-a_0u)c(I-va_0)
$$

still satisfies $aX=Y$ and $Y^*a=X^*$. We choose $c$ to make $a$ invertible over the integral ring. [Lean source · Constructing corrections that preserve the two frame identities](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=56#L53)

Take a Smith form $a_0=P D Q$ with $P,Q$ integral invertible and $D$ diagonal. Choose a diagonal idempotent matrix $e$ with entry $1$ in each diagonal slot at each finite place where the residue of $D$ vanishes, and entry $0$ elsewhere. This choice is possible componentwise in the integral adeles. Set $c=P e Q$. In a fixed residue field put $U=QuP$ and $V=QvP$. The reductions of $D,e$ satisfy $De=eD=0$, so

$$
(I+DUe)P^{-1}aQ^{-1}(I+eVD)=D+e.
$$

All diagonal entries on the right are nonzero. Taking determinants proves invertibility of $a$ in every residue field. Thus $\det a$ is a unit of the integral finite adeles and $a$ is invertible over that ring. [Lemma · Smith form over a valuation pair](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean#l23-isvaluationpairsmith_normal_form) · [Lean source · Filling the vanishing diagonal entries in each residue field and proving invertibility](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=52#L44)

Put $B=a^*a$. It is Hermitian and integral invertible. The frame identities give $(B-I)X=0$. Integral orthonormalization gives $T=I+W(B-I)$ satisfying $T^*BT=I$. Hence $TX=X$. Take $g=aT$. It is integral unitary and satisfies $gX=aX=Y$. After mapping the subring matrices into the finite adeles, $g$ belongs to $K_f$. [Mathematical proof · Orthonormalizing by a correction divisible by $B-I$](/proof/notes?file=src%2FLib%2FGaloisRep%2FHilbert90%2FUnitaryHilbert90.lean#l79-exists_fixed_orthonormal_frame) · [Lean source · Preserving the frame while making the integral extension unitary](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=59#L53)

[Lean source](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=59#L42)

### L61 witt_Ohat_of_orthonormal

If two integral finite frames satisfy $X^*X=Y^*Y=I$, their conjugate transposes give integral left inverses. They are primitive frames with equal Gram matrices, so L42 supplies the integral unitary transformation. [Mathematical proof · Integral Witt extension in the finite adeles](#l42-witt_ô) · [Lean source · Obtaining integral left inverses from the conjugate transposes](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=63#L61)

### L67 exists_orthonormal_mul

Suppose $X$ has a left inverse. Pull the positive definite inner product back along $X$ to the column coordinate space. Injectivity of $X$ makes this an inner product. Order the column indices by weight $w$, breaking ties by a fixed order. Apply normalized Gram–Schmidt to the standard basis in that order. Each new vector is a linear combination of the current and earlier vectors, so the change-of-basis matrix $b$ is block upper triangular by weight. The resulting basis is orthonormal for the pulled-back inner product, hence $(Xb)^*(Xb)=I$. This gives a left inverse of $b$, so $b$ is invertible. [Lean source · Ordering by weight, pulling back the inner product, and applying Gram–Schmidt](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=77#L65)

### L83 exists_orthonormal_Ô

Regard the integral invertible Hermitian matrix $B$ as a matrix over the ring of integral finite adeles. Use the integral orthonormalization lemma with the identity as the additional ring automorphism. The unit conjugate difference comes from L34. This yields $k^*Bk=I$, giving an integral left inverse of $k$ and therefore membership in the integral general linear group. [Lemma · Integral orthonormalization of a Hermitian form](/proof/notes?file=src%2FLib%2FGaloisRep%2FHilbert90%2FUnitaryHilbert90.lean#l79-exists_fixed_orthonormal_frame) · [Lean source · Returning the Gram identity to the finite adeles by the subring inclusion](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=87#L81)

### L91 exists_norm_eq_Ô

Suppose the finite adele $u$ is fixed by conjugation and its component at each place is a unit of the local ring of integers. It and its componentwise inverse are then integral. Thus it is a conjugation-fixed unit in the integral finite adeles. The unit conjugate difference of L34 makes the conjugation action tame. The ring of integral finite adeles is profinite, so the norm-surjectivity lemma supplies an integral unit $x$ with $\bar x x=u$. [Lemma · Norms of units for a tame automorphism](/proof/notes?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean#l170-istameatlevelexists_norm) · [Lean source · Checking integrality of the unit and conjugation invariance before applying the norm lemma](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=94#L89)

### L110 blockGL

Place the two invertible matrices on the block diagonal. Putting their inverses on the same diagonal gives the inverse. Multiplication also acts blockwise, so this is a homomorphism from the product of general linear groups to that for the disjoint union of the indices. [Lean source · Constructing the block diagonal matrix and its block diagonal inverse](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=111#L108)

### L114 signMatrix_sum

The signs in the concatenated vector give the original diagonal entries within each index block, and the cross-block entries are zero. The resulting matrix is the block diagonal sum of the two sign matrices. [Lean source · Comparing the diagonal and cross-block entries](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=115#L113)

### L118 signMatrix_neg

Negating the signs negates every diagonal entry, and the off-diagonal entries remain zero. Thus $\operatorname{diag}(-s)=-\operatorname{diag}(s)$. [Lean source · Commuting negation with formation of the diagonal sign matrix](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=118#L117)

### L122 reindexGL

Reindex the rows and columns by the same bijection. Reindexing the finite sums for multiplication shows that it preserves multiplication, and the inverse bijection gives the inverse map. On invertible matrices this is a group isomorphism. [Lean source · Restricting the matrix reindexing isomorphism to the unit group](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=123#L120)

### L127 U.sum

If $g,h$ preserve $J,J'$ respectively, the form-preserving equation for $\operatorname{diag}(g,h)$ splits into their two equations. Thus it preserves $J\oplus J'$. Multiplicativity from L110 gives the homomorphism on the unitary groups. [Lean source · Restricting the block diagonal homomorphism to the isometries](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=128#L125)

### L132 U.blockSumOne

In L127 take both forms to be the identity. Their direct sum is also the identity form, giving the block diagonal homomorphism for standard finite adelic unitary groups. [Lean source · Specializing the direct sum to identity forms](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=132#L130)

### L136 U.reindex

Suppose a bijection reindexes $J$ as $J'$. Reindexing preserves multiplication and conjugate transpose, so it takes $g^*Jg=J$ to the corresponding equation for the new form. The inverse reindexing gives the reverse implication. Thus the group isomorphism of L122 restricts to $U(J)\simeq U(J')$. [Lean source · Reindexing both the matrices and the form while preserving the isometry condition](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=137#L134)

### L141 U.block

First take the block diagonal sum of the two isometries of identity forms, then reindex by the chosen bijection. The identity form remains the identity, so the composite is a unitary homomorphism. Recovering the original two blocks shows that it is an embedding. [Lean source · Composing the direct-sum homomorphism with reindexing](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=141#L139)

### L143 U.block_val

Expanding L141 first forms the block diagonal matrix and then reindexes its rows and columns. The underlying matrix is exactly the result of those two operations. [Lean source · Reading the matrix of the composite block embedding](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=144#L143)

### L151 G.sum

At each infinite place use L127 to put the two local isometries on the block diagonal. Their standard form is the concatenated sign form. At the finite places use the homomorphism for identity forms. Combining the two parts gives the adelic unitary direct sum, preserving multiplication at each place and in each block. [Lean source · Assembling the block diagonal action on the infinite and finite parts](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=153#L149)

### L155 G.mat_sum

At each component of the construction in L151, the matrix is the block diagonal sum of the two actions. The component maps respect the block operations, so the full adelic matrix is the same block diagonal sum. [Lean source · Identifying the matrix of the direct sum componentwise](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=155#L155)

### L159 G.neg

At infinity replacing $J$ by $-J$ multiplies both sides of the form-preserving equation by $-1$, so the same matrix still preserves the form. The finite standard form stays the identity. The componentwise identity thus identifies the adelic groups for the two sign choices. [Lean source · Negating the forms at infinity and using the same finite group](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=160#L157)

### L163 stdForm_sum

At each infinite place combine the signs by L114. At the finite places combine the two identity blocks into the larger identity form. Thus the block diagonal sum of standard forms is the standard form for the concatenated signs. [Lean source · Comparing the direct sum of standard forms at the two types of places](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=163#L162)

### L165 gram_mkAdelicGL

Take a family of invertible matrices at infinity and an invertible finite matrix. Assume that their Gram transformations of $J$ give the sign forms at infinity and the identity form at the finite places. Combine them into an adelic matrix. Component maps preserve conjugate transpose and multiplication, so its Gram transformation of $J$ has each of the prescribed standard components. Equality of all components gives the full adelic equality. [Lean source · Checking the Gram equation of the assembled matrix in each component](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=168#L165)

### L170 G.mat_neg

At every place the isomorphism from L159 uses the original matrix. Thus the underlying adelic matrix of the element with the reversed sign choice is the original matrix. [Lean source · Reading the matrix of the sign-change isomorphism at each place](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=170#L170)

### L174 G.reindex

A bijection carrying the sign vector $s$ to $t$ also carries the standard forms at each place to the new forms. Identify the adelic unitary group with the isometries of the full standard adelic form, use L136 to reindex, and then return to the product description by local parts. This gives the desired group isomorphism. [Lean source · Reindexing the isometries of the full standard adelic form](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=174#L172)

### L176 G.mat_reindex

In L174, rows and columns are reindexed by the same bijection. To read an entry with the new indices, first apply the inverse bijection to recover the old row and column. This gives the corresponding reindexed submatrix. [Lean source · Reading the reindexed adelic matrix](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=176#L176)

### L180 Weil.normNegOne

The fixed unit $-1$ satisfies L91. Choose an integral finite unit $\eta$ with $\bar\eta\eta=-1$. Then $\eta^{-1}=-\bar\eta$, so these values may be used for the chosen unit and its inverse in Lean. [Mathematical proof · Writing a fixed unit as an integral finite-adele norm](#l91-exists_norm_eq_ô) · [Lean source · Choosing a norm-minus-one unit and its inverse](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=182#L178)

### L186 star_normNegOne_mul_self

The choice in L180 gives $\bar\eta\eta=-1$ in the ring of integral finite adeles. Inclusion into the finite adeles preserves the equality. [Lean source · Reading the norm identity of the chosen unit](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=187#L184)

### L193 normNegOneIdele

Use $\eta$ for the finite component and $1$ at every infinite place. Every component is invertible and the finite component is an integral unit. This gives a full idele whose finite conjugate norm is $-1$. [Lean source · Appending the infinite identity components to the finite unit](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=193#L191)

### L203 signedSpace

Take rational Gram form $\operatorname{diag}(s_i)$. In the adelic frame put $1$ in the coordinates with $s_i=1$ and the idele of L193 in the coordinates with $s_i=-1$. The infinite frame components are all $1$, so the transformed form there is the sign form. At the finite places a positive sign contributes $1$. The contribution of a negative sign is the product of $-1$ with the chosen finite norm $-1$, also $1$. Thus the finite Gram form is the standard identity, giving the required framed space. [Lean source · Checking the two standard forms on positive and negative coordinates](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=204#L201)

### L212 Space.sum

Take the block diagonal sums of the rational forms and of the adelic frames. The direct-sum Gram equation splits into the two original equations, while L163 identifies the sum of the standard forms. This gives the framed direct sum with concatenated signs. [Lean source · Assembling the block diagonal sum of two framed spaces](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=212#L210)

### L216 Space.reindex

Reindex the rational form and the adelic frame on rows and columns by the same bijection. The Gram equation is preserved by reindexing, and the reindexing of the standard form replaces the signs $s$ by $t$. Thus the resulting data define the reindexed framed space. [Lean source · Reindexing both the form and the frame while preserving the Gram equation](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=216#L214)

### L220 Space.neg

Replace the rational form by $-J$ and multiply the frame $x$ by the idele from L193. The scale is $1$ at infinity, so the new Gram form is the negative of the previous sign form. At the finite places the negative sign on the form cancels the norm $-1$ of the scale and the form stays the identity. The signs of the new space are therefore $-s$. [Lean source · Using a finite scale of norm minus one to preserve the finite standard form](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=222#L218)

### L225 Space.move

Keep the rational form $J$ and replace the frame $x$ by $xg$. Since $x^*Jx=\varepsilon_s$ and $g$ preserves this standard form,

$$
(xg)^*J(xg)=g^*\varepsilon_sg=\varepsilon_s.
$$

Thus moving the frame again gives a framed space with the same signs. [Lean source · Composing the frame with an isometry of the standard form](/?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean&view=source&end=225#L224)
