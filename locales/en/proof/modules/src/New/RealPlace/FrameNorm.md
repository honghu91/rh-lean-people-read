# Bounding the norm of a unitary matrix by its real-place frame

Fix the normalized unitary group $G_1$. Let $J=J_1$ be the Gram matrix, $\mathcal U_0$ the frame-fixing unipotent subgroup, and $\mathcal H$ the unitary group acting on the positive definite middle block. Write $F_a(y)=y^{-1}f_a$ for the moved vectors of the frame $F=(e_0,\ldots,e_{o-1},z)$. Vector and operator norms are taken in the standard Euclidean norm. [Normalized frame and Gram matrix](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean#l22-shapeg%E2%82%81 "Starts at the first subsection for these definitions or lemmas")

For Gram–Schmidt on the frame, first lift the triangular matrix to the full space. Then use the frame-fixing unipotent subgroup to prescribe the dual columns. [Lifting an upper unitriangular matrix on the frame](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean#l189-liftunitri) · [Constructing prescribed dual columns from pairing conditions](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean#l217-exists_mul_unipotentof_dualcols_eq)

### L12 continuous_frameVector

Inversion $y\mapsto y^{-1}$ is continuous on the unitary group, and applying the inverse matrix to the fixed vector $f_a$ is continuous. Thus $F_a(y)$ is continuous. [Lean source · Continuity of the inverse matrix acting on a fixed column](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=13#L12)

### L15 frameVector_mul

Both $\mathcal U_0$ and $\mathcal H$ fix each frame vector, and so does the subgroup they generate. For $s$ in that subgroup, $s^{-1}f_a=f_a$ and consequently $F_a(sy)=y^{-1}s^{-1}f_a=F_a(y)$. [Lean source · The frame-fixing property passes to the generated subgroup](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=17#L15)

### L19 frameVector_eq_sum

For $s\in\mathcal U$, write $M(s)$ for its matrix on the frame. Apply $(sy)^{-1}$ to the expansion $sf_a=\sum_b M(s)_{ba}f_b$ to obtain

$$
F_a(y)=\sum_b M(s)_{ba}F_b(sy).
$$

[Lean source · Expanding the columns of the unipotent element on the frame](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=23#L19)

### L25 norm_frameVector_le

The vector $f_a$ has Euclidean norm one, so $\|F_a(y)\|\le\|y^{-1}\|$. Also $y^{-1}=Jy^*J$, and $J$ is Euclidean-unitary. Taking operator norms gives $\|y^{-1}\|=\|y\|$. [Lean source · Applying the operator norm bound to a single column](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=26#L25)

### L28 norm_sum_le_mul_norm_sum_frameVector

Let $w=\sum_a c_aF_{e(a)}(y)$. Then $(sy)w=\sum_a c_a s f_{e(a)}$. Coordinate $i$ of this vector is $\sum_a c_a s_{i,f_{e(a)}}$, where the column index is the basis index of the frame vector. Its absolute value is bounded by the vector norm, which in turn is at most $\|sy\|\|w\|$. [Lean source · Identifying the scalar sum as a coordinate of the matrix action](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=31#L28)

### L33 besselSize_le

The Bessel size is $B(y)=\inf_{s\in\mathcal S}(\|sy\|+1)$. The terms have a common lower bound of $1$. Each choice of $s\in\mathcal S$ therefore gives $B(y)\le\|sy\|+1$. [Lean source · Bounding the infimum by any term](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=34#L33)

### L38 exists_norm_le_of_besselSize_le

If $B(y)\le T$, there is some $s\in\mathcal S$ with $\|sy\|+1<T+1$, since $B(y)<T+1$. Decompose $s^{-1}=u^{-1}h$ with $u\in\mathcal U$ and $h\in\mathcal H$, so $u=hs$. The matrices of $\mathcal H$ are Euclidean-unitary. Multiplication on the left by such a matrix preserves the operator norm, giving $\|uy\|=\|sy\|<T$. [Lean source · Approximating the infimum and removing the positive definite unitary factor](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=42#L36)

### L44 besselSize_besselS_mul

For $s\in\mathcal S$, right multiplication $u\mapsto us$ is a bijection of $\mathcal S$. Reindex the infimum defining $B(sy)$ by this bijection to obtain $B(sy)=B(y)$. [Lean source · Reindexing the Bessel subgroup by right multiplication](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=45#L44)

### L47 besselSize_le_norm_mul

For every $s\in\mathcal S$, use $sy'=sx(x^{-1}y')$ and $\|x^{-1}y'\|\ge1$ to obtain

$$
B(y')\le\|sy'\|+1\le\|x^{-1}y'\|(\|sx\|+1).
$$

Take the infimum over $s$ to get $B(y')\le\|x^{-1}y'\|B(x)$. [Lean source · Submultiplicativity and the infimum](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=50#L47)

### L52 continuous_besselSize

Exchanging $x,y'$ in the preceding bound also gives $B(x)/\|y'^{-1}x\|\le B(y')$. As $y'\to x$, the operator norms of the two group factors both tend to $\|I\|=1$. Both bounds tend to $B(x)$, so $B$ is continuous. [Lean source · Applying the two bounds in opposite directions](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=55#L52)

### L57 norm_inclMatrix_le_one

The column-inclusion matrix of an injection $e$ places each coordinate in a distinct position and fills the remaining positions with zero. It preserves the Euclidean norm, so its operator norm is at most one. With an empty domain its operator norm is zero. [Lean source · Using the orthonormal columns of the inclusion matrix](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=59#L57)

### L61 norm_J₁

Since $J$ is Hermitian and $J^2=I$, it is Euclidean-unitary and has operator norm one. [Lean source · A Hermitian involution is unitary](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=61#L61)

### L64 norm_le_of_mem_frameBox

Let $M\ge1$ and suppose that $A=x^{-1}$ sends each $e_a,e_a^\vee,z$ to a vector of norm at most $M$, where $e_a^\vee$ denotes the dual basis vector of the hyperbolic pair. Unitarity for the form gives $AJA^*=J$, so

$$
AA^*=J+A(I-J)A^*,\qquad
I-J=\sum_{a<o}(e_a-e_a^\vee)(e_a-e_a^\vee)^*+2zz^* .
$$

The positive definite middle block contributes zero to $I-J$. The rank-one matrix $vv^*$ has operator norm $\|v\|^2$, and $\|A(e_a-e_a^\vee)\|\le2M$ and $\|Az\|\le M$. The triangle inequality gives $\|A\|^2=\|AA^*\|\le 1+(4o+2)M^2$. Together with $\|x\|=\|A\|$ and $M\ge1$, this gives $\|x\|+1\le 8(o+1)M$. [Lean source · Bounding the entire matrix using the frame and its hyperbolic dual columns](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=75#L63)

### L77 norm_inner_J₁_le

Cauchy–Schwarz and $\|J\|=1$ give $|\langle v,Jw\rangle|\le\|v\|\|w\|$. [Lean source · Euclidean bound on a Hermitian pairing](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=78#L77)

### L80 realFrameGram_eq_inner

We have $Z(x)_{ab}=f_a^*Jx f_b$. The matrix $y'^{-1}$ preserves $J$, so applying it to both vectors in this pairing gives

$$
Z(x)_{ab}=\langle F_a(y'),J F_b(x^{-1}y')\rangle.
$$

[Lean source · Moving both vectors to an arbitrary base point](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=82#L80)

### L84 realFrameGram_mul_invariant

For $s$ in the subgroup generated by $\mathcal U_0$ and $\mathcal H$, we have $sF=F$. On the right this gives $Z(xs)=F^*Jx(sF)=Z(x)$. On the left, $F^*Js=(s^{-1}F)^*J=F^*J$, so $Z(sx)=Z(x)$. [Lean source · Left and right translations both preserve the frame pairing](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=86#L84)

### L88 realFrameGram_eq_frameMatrix_mul

For $s\in\mathcal U$, we have $sF=FM(s)$. Therefore

$$
M(s)^*Z(sx)=(sF)^*J(sx)F=F^*JxF=Z(x).
$$

[Lean source · Absorbing left unipotent translation into the frame matrix](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=90#L88)

### L92 norm_realFrameGram_le_mul

Express $Z(x)_{ab}$ as the $J$-pairing of two moved frame vectors and apply the norm bound for the pairing to obtain

$$
|Z(x)_{ab}|\le\|F_a(y')\|\,\|F_b(x^{-1}y')\|.
$$

[Lean source · Combining the pairing identity with Cauchy–Schwarz](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=93#L92)

### L97 besselSize_le_of_dual

Let $M\ge1$ and suppose $V_0,\ldots,V_{2o}$ have lengths at most $M$, with the first $o+1$ equal to the columns of $x^{-1}F$. For $a+b\le2o$ assume that $\langle V_a,JV_b\rangle$ is $-1$ when $a+b=2o$ and zero when $a+b<2o$. Apply Euclidean Gram–Schmidt to the first $o+1$ linearly independent columns to obtain orthogonal columns $g_a$. The original column $V_b$ is $g_b$ plus a linear combination of the earlier $g_a$, so the transition matrix is upper triangular with diagonal one. Lift this matrix to an element $u$ of $\mathcal U$. The formula for changing frame vectors and the triangular coefficients give $(ux)^{-1}f_a=g_a$ one column at a time. [Lifting an upper unitriangular frame matrix to an isometry](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean#l208-framematrix_liftunitri "Starts at the first subsection for these definitions or lemmas") · [Lean source · Realizing Gram–Schmidt on the frame by a unipotent element](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=106#L97)

Orthogonal projection gives $\|g_a\|\le\|V_a\|\le M$. Since $g_a$ is obtained by subtracting a combination of earlier columns from $V_a$, the pairing assumptions give $\langle g_a,JV_{2o-a}\rangle=-1$. Thus $1\le \|g_a\|M$. Set $v_a=g_a/\|g_a\|^2$, so $\|v_a\|\le M$. For $a<o$ take $B_a=Jv_a$. These columns satisfy $\langle g_b,JB_a\rangle=\delta_{ba}$ and are pairwise orthogonal for $J$ because the span of $g_0,\ldots,g_{o-1}$ is totally isotropic. [Lean source · Lower bounds for the orthogonal columns and construction of short dual columns](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=118#L107)

For $s=(ux)^{-1}$, the lemma for prescribing dual columns $B_a$ gives $u_0\in\mathcal U_0$ with $(su_0)e_a^*=B_a$. This right multiplication preserves $sF$, so the frame columns of $(su_0)$ and their hyperbolic duals all have length at most $M$. The frame-box norm bound gives $\|u_0^{-1}ux\|+1\le8(o+1)M$. Since $u_0^{-1}u\in\mathcal S$, this also bounds $B(x)$. [Prescribing the dual columns using a frame-fixing unipotent element](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean#l217-exists_mul_unipotentof_dualcols_eq) · [Lean source · Applying the column norm bounds to the Bessel size](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=127#L116)

[Lean source](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=127#L97)
