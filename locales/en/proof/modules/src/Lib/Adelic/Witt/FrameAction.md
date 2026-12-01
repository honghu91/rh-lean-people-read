# Integral frames, Witt extension, and the action on Bessel frames

### L23 HasLeftInv

An $n\times k$ matrix $X$ has a left inverse if there is a $k\times n$ matrix $L$ with $LX=I_k$. The columns of $X$ then form a free frame whose coordinates are recovered by $L$. [Lean source · Defining a left inverse for a matrix](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=23#L22)

### L26 colSpan

View $X$ as the linear map that multiplies a column vector. Its image consists of the linear combinations of the columns and is the column span. [Lean source · Defining the column span as the image of the matrix map](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=26#L25)

### L29 IsPrimitiveMatrix

A matrix $X$ is primitive over the integer subring $\mathcal O$ if all its entries lie in $\mathcal O$ and it admits a left inverse $L$ with entries in $\mathcal O$. The coordinates of the frame can then be read within the integral module. [Lean source · Defining primitivity over the integer subring](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=29#L28)

### L31 Conjugation on the residue field

Conjugation is an automorphism of the local ring. It preserves units and therefore preserves the unique maximal ideal. It descends to an automorphism of the residue field. The addition, multiplication, and involution identities descend through the surjective residue map. [Lean source · Descending a ring involution to the residue field](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=32#L31)

### L34 star_form

Put $h(u,v)=u^*Jv$. Conjugating the scalar is taking the conjugate transpose of this $1\times1$ product, giving $v^*J^*u$. Since $J^*=J$, the result is $h(v,u)$. [Lean source · Moving conjugation through the dot product and matrix multiplication](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=35#L34)

### L39 quasiReflection

Let $\sigma$ be a unit with $\sigma+\bar\sigma=h(v,v)$ and define $q(x)=x-v\sigma^{-1}h(v,x)$. Expanding $h(q(x),q(y))$ gives $h(x,y)$ plus $\overline{h(v,x)}h(v,y)$ times

$$
-\sigma^{-1}-\bar\sigma^{-1}
+(\sigma\bar\sigma)^{-1}h(v,v)=0 .
$$

Hence $q$ preserves the form. When $J$ is invertible, the form-preserving condition gives a left inverse. A square matrix with a left inverse over a commutative ring is invertible, so $q$ belongs to the unitary group. The formula also shows that $q$ fixes every vector orthogonal to $v$. [Lean source · Expanding the rank-one perturbation and collecting the three scalar terms](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=42#L37)

### L47 transvectionGL_mem_intGL

If $i\ne j$, the matrix unit $E_{ij}$ has square zero. Thus $I+aE_{ij}$ has inverse $I-aE_{ij}$. When $a$ is integral, both matrices are integral, giving membership in the integral general linear group. [Lean source · Checking the integral inverse of an elementary matrix](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=48#L47)

### L50 isValuationPair_top

In a valuation ring the principal ideals of any two elements are comparable. If $(a)$ contains $(b)$, take the idempotent $e=0$. If $(b)$ contains $(a)$, take $e=1$. Then $(1-e)a+eb$ generates a principal ideal containing both elements, which gives the valuation-pair condition. [Lean source · Using the total order on divisibility to choose zero or one](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=51#L50)

### L58 IsValuationPair.hermite

Assume the column indices embed in the row indices by $\iota$, and let $w(j)$ be the weight of column $j$. The aim is to use integral invertible row operations so that the nonzero entries in each column are in already processed pivot rows of weight at most $w(j)$. Process columns in nondecreasing weight, with the processed columns supported in their pivot rows. For a new column $a$, eliminate using the pivot row $\iota(a)$ and any different row $i$ outside the pivot set for the processed columns. Both rows have zero entries in earlier columns, so the operations preserve the property for those columns.

If the two current entries are $u,v$, the valuation-pair condition provides an idempotent $e$ for which $d=(1-e)u+ev$ generates a principal $\mathcal O$-module containing $u,v$. Write $u=A d,\ v=B d$ with $A,B$ integral. An integral row operation changes the pivot to $u+e(1-A)v=d$. On the part given by $1-e$ the original entry is already $d$, and on the part given by $e$ the entry $v=d$ gives the identity. Then subtract $B$ times the new pivot row from row $i$ to clear its current entry. Both operations are invertible and integral.

Clear each disallowed row of the column, then continue to the next column. If $L$ is the product of all row operations, $Ly$ is supported in the rows labeled by $\iota$. Its square matrix $D$ in those rows is block upper triangular in the weight order. Put $U=L^{-1}$ to get $y=U_\iota D$ and $D=(U^{-1})_\iota y$, selecting columns of $U$ and rows of its inverse, respectively. [The idempotent generator condition for a valuation pair](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean#l382-isvaluationpair) · [Lean source · Processing columns by weight and clearing one entry by two integral elementary operations](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=69#L55)

### L74 IsValuationPair.exists_isPrimitiveMatrix_mul

Suppose $X$ has a left inverse. Append zero rows below $X$ so that the columns can be indexed by rows in the added block. Apply L58 to obtain $[X;0]=U_\iota D$. Taking the top rows expresses $X$ as the top block of the selected columns times $D$. A left inverse of $X$ gives a left inverse of the square matrix $D$, so it is invertible. Take $b=D^{-1}$, which is block upper triangular in the original weight order.

The matrix $Xb$ consists of the top rows of $U_\iota$ and is integral. Since $[Xb;0]=U_\iota$, select the corresponding rows of $U^{-1}$ and restrict to the original columns to obtain an integral left inverse of $Xb$. Thus $Xb$ is primitive. [Mathematical proof · Block Hermite form over a valuation pair](#l58-isvaluationpairhermite) · [Lean source · Adding zero rows and using the inverse of the square Hermite matrix as the right factor](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=80#L71)

### L85 IsValuationPair.exists_mul_clear_cols

Apply L58 to $M^{\mathsf T}$ to find an integral row operation $U^{-1}$ whose result has zero rows outside the selected row set. Transpose to obtain the integral right factor $(U^{-1})^{\mathsf T}$ for $M$, with zero result columns outside the selected column set. [Lean source · Transposing the Hermite row elimination into column elimination](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=88#L82)

### L94 HasLeftInv.mulVec_injective

If $LX=I$, multiplying $Xv=Xw$ on the left by $L$ gives $v=w$. Thus multiplication by $X$ is injective on vectors. [Lean source · Canceling the matrix with its left inverse](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=95#L94)

### L97 HasLeftInv.of_ker_le_bot

Over a field, a zero kernel makes the vector map injective. Take the inverse on its image and extend it linearly to the entire codomain by choosing a complement. Its matrix is a left inverse. [Lean source · Constructing a linear left inverse from the kernel condition](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=98#L97)

### L100 HasLeftInv.of_ne_zero

View the nonzero vector $x$ as a column. If $ax=0$, cancel a nonzero coordinate of $x$ in the field to get $a=0$. The column map has zero kernel and thus has a left inverse by L97. [Lean source · Using a nonzero coordinate to construct a left inverse for a one-column frame](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=101#L100)

### L103 Filling.exists_basis_matrix

Let $L$ be a subspace of a finite-dimensional coordinate space. Choose a linear isomorphism from a standard coordinate space of the same dimension to $L$, then compose with the inclusion of $L$ into the ambient space. This linear map is injective and has image exactly $L$. Its matrix has a left inverse and its columns span $L$. [Lean source · Representing the subspace coordinate isomorphism as a basis matrix](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=105#L103)

### L110 HasLeftInv.of_isUnit_gram

If $G=X^*JX$ is invertible, multiply $G^{-1}X^*J$ by $X$ to get $G^{-1}G=I$. Thus the frame $X$ has a left inverse. [Lean source · Constructing a left inverse from an invertible Gram matrix](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=111#L110)

### L118 witt_of_quasiReflection_mem

Let $J$ be an invertible Hermitian form over a field with nontrivial involution. Assume the two frames $X,Y$ of the same size have left inverses and the same Gram matrix. Let $H$ be a subgroup of the unitary group containing the quasi-reflections. Induct on the columns. Suppose $g\in H$ already sends some $X_i$ to $Y_i$. For the next column put $x=gX_j$ and $y=Y_j$. Form preservation and equality of Gram matrices give $h(x,x)=h(y,y)$ and $h(x-y,Y_i)=0$ on every matched column.

If $\sigma=h(y,y-x)\ne0$, put $v=x-y$. Then $h(v,x)=\sigma$ and $h(v,v)=\sigma+\bar\sigma$. The quasi-reflection of L39 sends $x$ to $y$ and fixes each matched $Y_i$. Left-multiplying by this quasi-reflection continues the induction. [Mathematical proof · A quasi-reflection preserves the form and fixes the orthogonal directions](#l39-quasireflection) · [Lean source · Matching a new column in the case of nonzero pairing](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=125#L115)

If $\sigma=0$, first apply a quasi-reflection to make the pairing nonzero. The left inverses for the two current frames give linear functionals $a,b$ vanishing on the matched columns and satisfying $a(x)=1$ and $b(y)=1$. Among $a,b,a+b$, choose $u$ with both $u(x),u(y)$ nonzero. If either row is already nonzero at both, use it. In the remaining case the cross-values both vanish, and the sum works. Since $J$ is invertible, write $u=h(v,\cdot)$. This vector $v$ is orthogonal to the matched columns. Choose $z$ in the field with $z\ne\bar z$, put $s=h(v,v)$, and define

$$
\tau=\frac{z(s-\bar z)}{z-\bar z}.
$$

Because $s=\bar s$ and $z\ne\bar z$, none of the factors defining $\tau$ vanish. Adding it to its conjugate gives $\tau+\bar\tau=s$. The associated quasi-reflection $q$ fixes the matched columns. For the new column $x'=q(x)$ we have

$$
h(y,y-x')=\sigma+h(y,v)\tau^{-1}h(v,x)\ne0.
$$

Now apply the preceding case to $x'$ and $y$. All quasi-reflections used belong to $H$, so their product lies in $H$. After matching all columns we have $gX=Y$. [Lean source · Choosing a nonzero direction from dual rows and constructing a preliminary quasi-reflection](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=133#L124)

[Lean source](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=133#L118)

### L140 witt

In L118 take $H$ to be the entire unitary group, which contains all quasi-reflections. Then any two frames with left inverses and the same Gram matrix are carried to one another by an isometry. [Lean source · Applying the extension by quasi-reflections to the entire unitary group](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=141#L135)

### L151 besselFrame_castSucc

The Bessel frame lists the first $\varrho$ isotropic standard vectors $e_a$ and then the final vector $z$. The inclusion $\operatorname{castSucc}$ selects the first $\varrho$ indices, giving the corresponding $e_a$. [Lean source · Reading the initial segment of the frame](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=151#L151)

### L153 besselFrame_last

By definition of the frame, its final vector is $z$. [Lean source · Reading the final member of the frame](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=153#L153)

### L155 level_besselFrame

For the first $\varrho$ frame vectors the isotropic index gives the level. The last vector $z$ lies in the middle block and has level given by the final index. Thus in both cases the level equals the frame index. [Lean source · Checking the levels of the initial segment and the final member](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=155#L155)

### L157 besselFrame_injective

The level recovers the frame index. If two frame vectors agree, so do their levels, hence their indices agree. [Lean source · Deducing injectivity by recovering the index](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=157#L157)

### L159 frameMatrix_unitriangular

A Bessel unipotent element is upper unitriangular for the given levels. On the Bessel frame the levels equal the indices, so each entry at $b\le a$ is still the corresponding entry of the identity. [Lean source · Restricting the triangular condition to the frame](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=160#L159)

### L162 mem_besselU0_iff

Membership in $U^0$ means membership in $U$ together with fixing each Bessel frame column. By the triangular condition the images of those columns lie in the span of the frame. Fixing them is therefore equivalent to the matrix restricted to the frame being the identity. [Lean source · Expressing the frame-column condition as identity of the restricted matrix](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=163#L162)

### L169 apply_inr_of_mem_besselU

Take a row $i$ outside the first isotropic block and a column $j$ outside the final dual block. By definition the level of the column is at most that of the row, so triangularity in $U$ forces the identity entry at this position. Thus the nonidentity entries in those rows can occur only in columns of the final dual block. [Lean source · Comparing the levels of the indicated row and column](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=170#L167)

### L174 eq_one_of_mem_besselU_of_fix

Suppose $u\in U$ fixes the columns of $B$ and the final dual row block of $B$ is the identity. By L169, the last two row blocks of $u-I$ have possible nonzero entries only in the final dual column block. Multiplying those rows by $B$ gives that deviation block itself because the final row block of $B$ is the identity. The fixed-column condition makes the block zero, so the last two row blocks of $u$ agree with the identity.

In the three-block decomposition we now have $u=\left(\begin{smallmatrix}A&P&Q\\0&I&0\\0&0&I\end{smallmatrix}\right)$. The last block row of the form-preserving identity gives $A=I$ and $P=0$ because the first block and last dual block pair by the hyperbolic identity. Then the first block row of $(u-I)B=0$ and the final identity block of $B$ give $Q=0$. Hence $u=I$. [Lean source · Detecting deviations with the final identity block and eliminating the first block by form preservation](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=178#L172)

### L180 submatrix_mul_besselFrame

For $u\in U$, its Bessel frame columns have nonzero entries only in frame rows, by the level condition and L169. Taking the frame columns of the product of any $M$ with $u$ therefore uses only the frame columns of $M$ and the frame restriction of $u$. Applying the chosen row map $e$ to both sides gives the stated identity. [Lean source · Expanding the matrix product and dropping the terms outside the frame](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=182#L180)

### L184 frameMatrix_mul

In L180 take $M$ to be the matrix of the other group element and the row map to be the frame indices. The resulting identity says that the frame restriction preserves products. [Lean source · Applying the multiplication identity on the selected frame rows](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=185#L184)

### L187 frameGram_inv_mul_mul

Write $J$ for the full form. Form preservation gives $Jx'^{-1}=(x')^*J$, hence $Jx'^{-1}\gamma x=(x')^*(J\gamma)x$. Restrict to the frame rows and columns. Since $x,x'$ both lie in $U$, L180 and its conjugate-transpose identity restrict multiplication on either side to the frame. The result is $\operatorname{frameMatrix}(x')^*\operatorname{frameGram}(\gamma)\operatorname{frameMatrix}(x)$. [Lean source · Combining form preservation with the two frame restrictions](/?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean&view=source&end=190#L187)
