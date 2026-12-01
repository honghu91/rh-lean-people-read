# Hermitian involutions and norms of unitary group matrices

The matrix norm here is the Euclidean operator norm. Matrices preserving a Hermitian involution have an explicit inverse formula, which gives control of the matrix, its inverse, and its determinant. [Definition of a Hermitian involution](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean#l12-isherminvolution) · [Operator norm of the inverse](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean#l46-unorm_inv) · [Absolute value of the determinant](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean#l41-unorm_det)

### L12 IsHermInvolution

Require $J^*=J$ and $J^2=I$. The first equality makes the form Hermitian. The second says its matrix is invertible and is its own inverse. [Lean source · self-adjointness and square equal to the identity](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean&view=source&end=13#L11)

### L17 The diagonal sign matrix is a Hermitian involution

The sign matrix is real and diagonal, with diagonal entries $1$ or $-1$. Its conjugate transpose is itself, and squaring makes each diagonal entry one. [Lean source · checking the two identities on the diagonal](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean&view=source&end=18#L17)

### L20 The identity matrix is a Hermitian involution

The identities $I^*=I$ and $I^2=I$ show that the identity matrix satisfies the condition. [Lean source · the Hermitian-involution instance for the identity](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean&view=source#L20)

### L22 IsHermInvolution.det_ne_zero

Since $J^2=I$, the matrix $J$ has left inverse $J$, so $\det J\ne0$. Equivalently, taking determinants gives $(\det J)^2=1$. [Lean source · obtaining a nonzero determinant from a left inverse](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean&view=source&end=23#L22)

### L27 skewOfReal

Send a real matrix $y$ to the skew-Hermitian matrix $S(y)$. The diagonal entries are $iy_{aa}$. For distinct indices the formulas are

$$
S(y)_{ab}=\frac{y_{ab}-y_{ba}}{\sqrt2}+i\frac{y_{ab}+y_{ba}}{\sqrt2},
\qquad
S(y)_{ba}=-\overline{S(y)_{ab}}.
$$

Each entry depends real-linearly on the input, giving a real-linear map from real matrices to complex matrices. [Lean source · constructing the skew-Hermitian matrix from real coordinates](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean&view=source&end=29#L25)

### L33 skewCoords

Use $\Re X_{aa}+\Im X_{aa}$ on the diagonal and $(\Re X_{ab}+\Im X_{ab})/\sqrt2$ off the diagonal. On the skew-Hermitian subspace this real-linear map recovers the $y$ used to construct $S(y)$. [Lean source · defining the inverse real coordinate map](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean&view=source&end=34#L31) · [The two real coordinate maps are inverses](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FSkewCoordinates.lean#l37-skewofreal_skewcoords)

### L36 IsHermInvolution.isUnit

Multiplying $J$ by itself gives the identity, so $J$ is a unit in the matrix ring, with inverse $J$. [Lean source · using $J$ as its inverse](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean&view=source#L36)

### L38 IsHermInvolution.mem_unitary

We have $J^*J=J^2=I$ and likewise $JJ^*=I$. Thus $J$ is unitary for the standard Euclidean inner product. [Lean source · Euclidean unitarity from self-adjointness and involutivity](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean&view=source&end=39#L38)

### L41 U.norm_det

For $g\in U(J)$ take determinants in $g^*Jg=J$. Since $\det J\ne0$, cancellation gives $\overline{\det g}\det g=1$, so $|\det g|=1$. [The determinant of the involution is nonzero](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean#l22-isherminvolutiondet_ne_zero) · [Lean source · the determinant is on the unit circle](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean&view=source&end=42#L41)

### L46 U.norm_inv

The defining equation $g^*Jg=J$ and $J^{-1}=J$ give $g^{-1}=Jg^*J$. Left or right multiplication by the Euclidean unitary matrix $J$ preserves the operator norm. Taking conjugate transpose preserves it as well, so $\|g^{-1}\|=\|g\|$. [The involution is itself Euclidean unitary](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean#l38-isherminvolutionmem_unitary) · [Lean source · the inverse formula and the two unitary multiplications](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean&view=source&end=48#L46)

### L50 U.one_le_norm

In positive dimension the identity matrix has operator norm one. Submultiplicativity and $g^{-1}g=I$ give $1\le\|g^{-1}\|\|g\|=\|g\|^2$. Taking the nonnegative square root gives $\|g\|\ge1$. [Lean source · bounding the product of the inverse and the matrix](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean&view=source&end=51#L50)
