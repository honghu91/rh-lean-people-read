# Real coordinates on skew-Hermitian matrices

Write $S=\operatorname{skewOfReal}$ and $c=\operatorname{skewCoords}$. For a real matrix $y$, the diagonal is given by $S(y)_{aa}=iy_{aa}$, and for $a\ne b$ we have

$$
S(y)_{ab}=\frac{y_{ab}-y_{ba}}{\sqrt2}
+i\frac{y_{ab}+y_{ba}}{\sqrt2}.
$$

In the other direction set $c(X)_{ab}=(\Re X_{ab}+\Im X_{ab})/\sqrt2$ off the diagonal and $c(X)_{aa}=\Re X_{aa}+\Im X_{aa}$ on the diagonal. [The two real-linear coordinate maps](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean#l27-skewofreal "Starts at the first subsection for these definitions or lemmas")

### L14 det_mulLeft_mulRight_real

For an $m\times n$ complex matrix $X$, stacking its columns represents $X\mapsto PXQ$ by the Kronecker matrix $Q^{\mathsf T}\otimes P$. Its complex determinant is $(\det P)^n(\det Q)^m$. On restricting scalars from complex to real, the determinant is the squared absolute value of the complex determinant. This gives $|\det P|^{2n}|\det Q|^{2m}$. [Lean source · The Kronecker determinant and restriction of scalars to the reals](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FSkewCoordinates.lean&view=source&end=18#L12)

### L20 exists_U_coe_eq

Let $J$ be a Hermitian involution. If $X^*JX=J$, then $J^{-1}X^*J$ is a left inverse of $X$. A finite square matrix with a left inverse is invertible, so $X$ belongs to the unitary group preserving $J$, and its underlying matrix is exactly $X$. [A Hermitian involution is invertible](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean#l36-isherminvolutionisunit) · [Lean source · Constructing a unitary element from the form-preserving identity](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FSkewCoordinates.lean&view=source#L20)

### L22 isClosedEmbedding_U

For a Hermitian involution $J$, the equation $X^*JX=J$ is closed in the full matrix space and implies invertibility. The inverse on this set is given by the continuous formula $J^{-1}X^*J$, so the underlying matrix determines the original unitary group topology. Thus the map from $U(J)$ to the matrix space is a closed embedding. [Lean source · Closed embedding of the unitary group of the invertible form $J$](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FSkewCoordinates.lean&view=source#L22)

### L24 continuous_U_iff_matrix

Since the unitary group topology is induced by the embedding of the underlying matrices, a map into $U(J)$ is continuous exactly when its matrix coordinate map is continuous. [Lean source · Continuity through a topological embedding](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FSkewCoordinates.lean&view=source&end=25#L24)

### L31 skewCoords_skewOfReal

For the diagonal entry $iy_{aa}$, taking the imaginary part recovers $y_{aa}$. Off the diagonal the sum of the real and imaginary parts is $\sqrt2\,y_{ab}$. Dividing by $\sqrt2$ recovers $y_{ab}$, so $c(S(y))=y$. [Lean source · Computing the composite on diagonal and off-diagonal entries](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FSkewCoordinates.lean&view=source&end=32#L31)

### L34 conjTranspose_skewOfReal

The diagonal is purely imaginary, so conjugation negates it. For $a\ne b$, swapping $a,b$ negates the real part and preserves the imaginary part. Conjugating then gives $-S(y)_{ab}$. Therefore $S(y)^*=-S(y)$. [Lean source · Entrywise verification of the conjugate transpose](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FSkewCoordinates.lean&view=source&end=35#L34)

### L37 skewOfReal_skewCoords

Suppose $X^*=-X$. A diagonal entry is purely imaginary, so taking its imaginary part and multiplying by $i$ recovers it. If $X_{ab}=u+iv$, then $X_{ba}=-u+iv$. The two real coordinates are $(u+v)/\sqrt2$ and $(-u+v)/\sqrt2$ respectively. Substituting them into $S$ recovers $X_{ab}$, so $S(c(X))=X$. [Lean source · Recovering all the entries from skew-Hermitian symmetry](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FSkewCoordinates.lean&view=source&end=38#L37)
