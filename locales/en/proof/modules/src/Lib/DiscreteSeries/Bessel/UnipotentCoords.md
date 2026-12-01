# Real frames and matrix coordinates of the Bessel unipotent group

Put $o=\varrho$ and $n=o+1$. Use $X,W,z,D$ for the isotropic columns, the definite columns, the negative column, and the hyperbolic dual columns, respectively. The frame is $F=(X,z)$. We compute volume in Gauss coordinates on complex matrices and construct both the unipotent elements fixing the frame and lifts of upper unitriangular frame matrices. [The frame, its dual columns, and the unipotent parameters](#l22-shapeg%E2%82%81 "Starts at the first subsection for these definitions or lemmas")

### L22 Shape.G₁

Take the Hermitian space with splitting parameter one, containing $o$ hyperbolic planes, the positive definite space $X_0$, and the negative unit column $z$. The complex matrices preserving this form constitute the real group $G_1$. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=22#L20)

### L25 Shape.FrameMat

A frame has $n=o+1$ columns, so the pairing matrix of two frames lies in $M_n(\mathbb C)$. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=25#L24)

### L29 Shape.J₁

Write $J_1$ for the Gram matrix of this form in the standard basis. The pairing of each $e_a$ with its $e_a^*$ is one, the block on $X_0$ is the identity, and the self-pairing of $z$ is minus one. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=29#L27)

### L32 Shape.frameCols

Place $e_1,\ldots,e_o,z$ in this order as columns to obtain $F$. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=32#L31)

### L36 Shape.dualFrameCols

Take $e_1^*,\ldots,e_o^*$ and append the unit column in $X_0$ indexed by $k_0$. This gives a supplementary set of columns of the same size as the frame. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=36#L34)

### L40 Shape.isotropicCols

The columns of $X$ are just the standard columns $e_1,\ldots,e_o$ in the first hyperbolic block. They span a totally isotropic subspace. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=40#L38)

### L43 Shape.definiteCols

The matrix $W$ has as columns the standard basis of $X_0$, indexed by $\kappa$. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=43#L42)

### L47 Shape.dualCols

The matrix $D$ uses the columns $e_1^*,\ldots,e_o^*$ of the last block, paired hyperbolically with $X$. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=47#L45)

### L50 Shape.zCol

This one-column matrix consists of the negative unit vector $z$. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=50#L49)

### L54 Shape.UnipotentParams

A unipotent element fixing the frame has two matrix parameters. The first is $A\in M_{o,|\kappa|}(\mathbb C)$ and the second is $B\in M_o(\mathbb R)$, which encodes a skew-Hermitian block. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=54#L52)

### L60 frameVector

For a group element $y$, the column indexed by $a$ in the frame moved by $y^{-1}$ is $y^{-1}f_a$. Regard it as a vector in standard Euclidean space. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=60#L58)

### L64 realFrameGram

Put $Z(y)_{ab}=h(f_a,yf_b)$, where $h(v,w)=v^*J_1w$. This is the matrix of pairings between the fixed frame and its translate by $y$. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=64#L62)

### L68 freeEntries

Given a position condition $p$, extract the complex entries in first-block rows satisfying $p$ and the imaginary parts of the entries at $(e_a,e_a^*)$. Coordinate projection and taking the imaginary part are continuous real-linear operations. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=72#L66)

### L76 IsFreeEntry₀

For an element fixing the frame, the selected complex entries in isotropic row $a$ are all those in definite columns and the entries in dual columns $e_b^*$ with $b>a$. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=76#L74)

### L80 IsFreeEntry

For a general unipotent element, the selected complex entries in that row include the isotropic and dual columns with $b>a$ and every column of the middle block. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=81#L78)

### L87 actOnCols

For a column matrix $C$, define $I-CC^*+ChC^*$. When $C^*C=I$, the matrix $CC^*$ is orthogonal projection onto the column space. The formula sends $Cv$ to $Chv$ and fixes each $v$ with $C^*v=0$. Thus the map acts on the column space by $h$ and fixes its orthogonal complement. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=88#L85)

### L92 UpperEntries

Assign a complex number to each pair $(a,b)$ with $a<b$. These are the free coordinates of an upper unitriangular matrix. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=92#L90)

### L96 unitriMatrix

Put the given entries strictly above the diagonal, set the diagonal to one, and set the entries below the diagonal to zero. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=97#L94)

### L99 continuous_unitriMatrix

Each entry in the assembled matrix is a projection to one input coordinate or a constant. The matrix is continuous by coordinatewise continuity in the finite product. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=100#L99)

### L102 isHermInvolution_J₁

The matrix $J_1$ swaps the two hyperbolic blocks, acts by the identity on $X_0$, and multiplies $z$ by minus one. It is self-adjoint and squares to the identity, so it is a Hermitian involution. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=103#L102)

### L105 The real Gram matrix is a Hermitian unit

The preceding result gives self-adjointness, and $J_1^2=I$ makes $J_1$ invertible. Thus the matrix is a Hermitian unit. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source#L105)

### L116 lintegral_bruhat_coords

Use Gauss coordinates $Z=L\operatorname{diag}(c)U$ on complex matrices of size $n$, where $L$ is lower unitriangular and $U$ is upper unitriangular. When the first diagonal coordinate is $c_0\ne0$, let $\ell,u$ be the first column and first row of $L,U$, respectively, with their diagonal entries omitted, and let $Z'$ be the remaining Gauss product of size $n-1$. Then

$$
Z=
\begin{pmatrix}
c_0&c_0u\\
c_0\ell&Z'+c_0\ell u
\end{pmatrix}.
$$

For fixed $c_0$ the trailing block is translated, while the first row and first column each have $n-1$ complex coordinates multiplied by $c_0$. The real Jacobian factor is therefore $|c_0|^{4(n-1)}$. Representing $L$ as the conjugate transpose of an upper unitriangular matrix changes coordinates by conjugation, which preserves Lebesgue measure. The matrix hyperplane given by $c_0=0$ has measure zero. Induction on the trailing block and Tonelli's theorem for any nonnegative measurable integrand give the full factor $\prod_{a=0}^{n-1}|c_a|^{4(n-1-a)}$, with the empty product at size zero. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=138#L113)

### L149 conjTranspose_inclMatrix_mul

The columns of the coordinate inclusion matrix are the indicated standard basis vectors. Multiplying $M$ on the left by its conjugate transpose extracts the rows of $M$ indexed by $e$ without changing the column labels. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=150#L149)

### L152 inclMatrix_gram_eq_zero

For disjoint coordinate sets every standard column in one set is orthogonal to every column in the other. Their mixed Gram matrix is therefore zero. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=153#L152)

### L155 inclMatrix_gram_eq_one

If the index map is injective, the selected standard columns are distinct and orthonormal. Their Gram matrix is the identity. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=156#L155)

### L160 mul_mul_eq_of_mul_eq

If $AB=C$, associativity gives $A(BM)=(AB)M=CM$. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source#L160)

### L162 inclMatrix_gram_mul_eq_zero

For disjoint coordinate sets, reassociate the product to compute the mixed Gram matrix of the two sets of columns first. This is zero by L152 and remains zero upon right multiplication by $M$. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=163#L162)

### L165 inclMatrix_gram_mul_eq_self

Injectivity of the index map makes the Gram matrix of the columns the identity. In the product with $M$, multiplying the identity on the right by $M$ gives $M$. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=166#L165)

### L168 J₁_eq

In the standard column decomposition, the Gram matrix is

$$
J_1=XD^*+DX^*+WW^*-zz^*.
$$

The first two terms pair the hyperbolic columns. The last two terms give the positive and negative blocks. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=169#L168)

### L176 unipotentOf

Take parameters $(A,B)$ and write $C=S(B)-AA^*/2$, with $S(B)$ skew-Hermitian. The constructed matrix fixes $X,z$ and sends $W,D$ to $W+XA$ and $D-WA^*+XC$. The Gram matrix of the new $W$ is still the identity, and the pairing of the new $W,D$ equals $-A^*+A^*=0$. The Gram matrix of the new $D$ is $C+C^*+AA^*=0$, and its pairing with $X$ is still the identity. All block pairings for $J_1$ are thus preserved, giving $U(A,B)\in G_1$. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=178#L174)

### L182 embedH

For $h\in U(\kappa)$, act by $h$ on the definite block $X_0$ and fix the other standard columns. This block action preserves the Hermitian form. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=182#L180)

### L184 norm_embedH_mul

The embedded matrix is unitary in the standard Euclidean inner product because it is unitary on the definite block and fixes its Euclidean orthogonal complement. Left multiplication by it preserves the operator norm. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=185#L184)

### L189 liftUnitri

Write the upper unitriangular frame matrix as $\begin{pmatrix}a&v\\0&1\end{pmatrix}$. The lift fixes $W$ and sends $X,z,D$, respectively, to

$$
Xa,\qquad z+Xv,\qquad
\bigl(D+zv^*+\tfrac12Xvv^*\bigr)a^{-*},
$$

where $a^{-*}=(a^{-1})^*$. Since $a$ is upper unitriangular, $\det a=1$ and the classical adjugate used in the formula equals $a^{-1}$. The pairing between the new $X,D$ is $a^*a^{-*}=I$. In the new $z,D$ pairing, $-v^*$ cancels $v^*$. In the Gram matrix of the new $D$, the two contributions $\tfrac12 vv^*$ cancel $-vv^*$ from the negative column, so the new dual block remains totally isotropic. The self-pairing of the new $z$ remains $-1$. The column decomposition gives preservation of the remaining pairings. Thus the lift lies in $G_1$. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=195#L187)

### L202 coe_embedH

The operator $WW^*$ is Euclidean orthogonal projection onto the definite block. The matrix $I-WW^*+WhW^*$ acts there by $h$ and fixes the other columns. It is therefore the matrix of the inclusion. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source#L202)

### L204 unipotentOf_mem_besselU0

The new entries of $U(A,B)$ only send columns of higher level to rows of lower level, so the matrix is upper unitriangular by level. The matrix $U(A,B)$ also fixes the frame $X,z$, placing it in the subgroup $\mathcal U^0$. [The subgroup fixing the frame](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean#l159-framematrix_unitriangular "Starts at the first subsection for these definitions or lemmas") · [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source#L204)

### L208 frameMatrix_liftUnitri

The lift multiplies $X$ on the right by $a$ and takes $z$ to $z+Xv$. Restricting to frame rows and columns therefore gives $\begin{pmatrix}a&v\\0&1\end{pmatrix}$, the original frame matrix. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=208#L206)

### L212 liftUnitri_mem_besselU

The matrix $a$ is upper unitriangular on the first isotropic block. In the original indices the dual block $a^{-*}$ is lower unitriangular. The order of the dual levels reverses the original index order, so it too is upper unitriangular by level. The other off-diagonal blocks send $z$ to the first block or send the dual block to lower levels. All these positions are allowed, so the lift belongs to $\mathcal U$. [Upper-triangular level condition for $\mathcal U$](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean#l70-mem_besselu) · [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=213#L210)

### L217 exists_mul_unipotentOf_dualCols_eq

Suppose the target column matrix $B_0$ is totally isotropic and paired dually with the isotropic columns of $sF$, with zero pairing against $sz$. Left multiply the target by $s^{-1}$ to work in the standard frame. The pairing conditions make the dual block the identity and the $z$ component zero. Thus the matrix has the form $D+WR+XT$. Its isotropy gives

$$
T+T^*+R^*R=0.
$$

Take $A=-R^*$ and choose real coordinates $B$ with $S(B)=(T-T^*)/2$. Then $T=S(B)-AA^*/2$, so the target in the standard frame is exactly $U(A,B)D$. Left multiply by $s$ to recover the required columns. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=221#L215)

### L223 exists_embedH_eq_of_fix_frameCols

If $sF=F$, the standard dual columns $D$ satisfy the required pairings with $sF$. Apply the preceding result to choose $U(A,B)$ so that $sU(A,B)$ fixes $D$. The product also fixes $X,z$. Preservation of $J_1$ makes it preserve the orthogonal complement $X_0$ of their span and act there by a compact unitary element $h$. Thus $sU(A,B)=\iota(h)$. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=226#L223)

### L228 mem_besselU0_iff_unipotentOf

Each $U(A,B)$ is known to belong to $\mathcal U^0$. Conversely, if $u\in\mathcal U^0$, then $u^{-1}$ also fixes the frame. The preceding result gives $u^{-1}U(A,B)=\iota(h)$. The left side belongs to $\mathcal U$, whose middle-level block is the identity. Hence $h=1$ and $u=U(A,B)$. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=231#L228)

### L235 Shape.besselHaar₀

Take Lebesgue measure on the product of complex and real parameter spaces and push it forward to $\mathcal U^0$ by $(A,B)\mapsto U(A,B)$. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=235#L233)

### L239 Shape.besselHaar

Take Lebesgue measure for the upper-triangular frame coordinates $x$ and the preceding pushforward measure for $u_0\in\mathcal U^0$. Push this product forward by $(x,u_0)\mapsto u_0\widetilde x$ to get the measure on $\mathcal U$. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=240#L237)

### L244 besselQuotMeasure

Use the chosen measure on $\mathcal U$ to construct a cutoff for integration along its orbits. Weighting Haar measure on $G_1$ by this cutoff yields a measure for computing $\mathcal U\backslash G_1$ integrals of left $\mathcal U$-invariant functions. [Cutoffs and orbit integration](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l75-measurepreserving_orbitmeasure) · [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=244#L242)
